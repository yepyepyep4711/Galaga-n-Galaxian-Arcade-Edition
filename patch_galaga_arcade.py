#!/usr/bin/env python3
"""Galaga & Galaxian "Arcade": native Game Boy Color colours, on top of the hi-score save patch (patch_galaga.py).

Usage:  python patch_galaga_arcade.py "Galaga & Galaxian (E) [S][!].gb" [--nocollision] [--sym]
Output: "<name> (arcade build N).gb" in the folder of the original, which is not modified. Needs patch_galaga.py in the same folder.
  --nocollision  testing aid: the player cannot be hit and starts with 128 spare ships; the file name ends in "nocollision".
  --sym          also writes "<name> (arcade build N).sym", the labels for BGB / no$gba.

The original's code paths run unchanged on a Game Boy and a Super Game Boy: every addition is gated by the Color flag (RAM $D7F7).
Places in the original that are changed:
  $0143         header: Color-enhanced
  $0294         VBlank handler, palette copy -> VBlankHook
  $0253         main loop, wait for the VBlank -> PostHook
  $0291         VBlank handler, call to the tile queue -> QStub
  $034A $0353 $0380   "LCD on", "LCD off", "clear map" -> Hook34A, Hook353, Hook380
  $0432 $0449   STAT handler: no LYC match -> BlankStat; raster mode 2 -> PanStat
  $0B43 $0BBC   the menu's line-56 palette writes -> LineShim
  boot hook     -> BootColour
Where the new code lives: bank 0 in the padding after the save code and in the unused areas $0018-$003F, $0051-$0057, $0068-$00FF; bank 1 from $509D.
RAM used: $D7F0-$D7FD, $D800-$D8FF, $D900-$D97F, $DA00-$DAFF, $DB00-$DBFF (checked unused on the ROM at build time).
"""
import contextlib
import io
import sys
import zlib
from pathlib import Path

import patch_galaga as pg

# ----------------------------------------------------------------------------------------------
# a small SM83 assembler (only the instructions the new code needs)

REGS = {"b": 0, "c": 1, "d": 2, "e": 3, "h": 4, "l": 5, "(hl)": 6, "a": 7}
CCS = {"nz": 0, "z": 1, "nc": 2, "c": 3}
ALU = {"add": 0x80, "adc": 0x88, "sub": 0x90, "sbc": 0x98, "and": 0xA0, "xor": 0xA8, "or": 0xB0, "cp": 0xB8}
CBOPS = {"rlc": 0x00, "rrc": 0x08, "rl": 0x10, "rr": 0x18, "sla": 0x20, "sra": 0x28, "swap": 0x30, "srl": 0x38}
RP = {"bc": 0, "de": 1, "hl": 2, "sp": 3}
RP2 = {"bc": 0, "de": 1, "hl": 2, "af": 3}
SIMPLE = {"nop": 0x00, "cpl": 0x2F, "scf": 0x37, "ccf": 0x3F, "di": 0xF3, "ei": 0xFB, "halt": 0x76, "reti": 0xD9}
LD_A_IND = {"(bc)": 0x0A, "(de)": 0x1A, "(hl+)": 0x2A, "(hl-)": 0x3A, "(c)": 0xF2}
LD_IND_A = {"(bc)": 0x02, "(de)": 0x12, "(hl+)": 0x22, "(hl-)": 0x32, "(c)": 0xE2}


def _val(tok, labels, final):
    tok = tok.strip()
    if tok.startswith("$"):
        return int(tok[1:], 16)
    if tok.startswith("0x"):
        return int(tok, 16)
    if tok.startswith("hi(") and tok.endswith(")"):
        return _val(tok[3:-1], labels, final) >> 8 & 255
    if tok.startswith("lo(") and tok.endswith(")"):
        return _val(tok[3:-1], labels, final) & 255
    if tok.isdigit():
        return int(tok)
    if tok in labels:
        return labels[tok]
    if final:
        raise KeyError(f"unknown label {tok!r}")
    return 0


def _ind(tok):
    return tok.startswith("(") and tok.endswith(")")


def _enc(mn, ops, pc, labels, final):
    v = lambda t: _val(t, labels, final)
    w = lambda n: bytes([n & 255, (n >> 8) & 255])
    if mn in SIMPLE:
        return bytes([SIMPLE[mn]])
    if mn == "db":
        return bytes(v(o) & 255 for o in ops)
    if mn == "dw":
        return b"".join(w(v(o)) for o in ops)
    if mn == "ld":
        d, s = ops
        if d == "a" and s in LD_A_IND:
            return bytes([LD_A_IND[s]])
        if s == "a" and d in LD_IND_A:
            return bytes([LD_IND_A[d]])
        if d in REGS and s in REGS:
            assert not (d == "(hl)" and s == "(hl)")
            return bytes([0x40 | REGS[d] << 3 | REGS[s]])
        if d == "a" and _ind(s):
            return bytes([0xFA]) + w(v(s[1:-1]))
        if s == "a" and _ind(d):
            return bytes([0xEA]) + w(v(d[1:-1]))
        if d in REGS and not _ind(s):
            return bytes([0x06 | REGS[d] << 3, v(s) & 255])
        if d in RP and not _ind(s):
            return bytes([0x01 | RP[d] << 4]) + w(v(s))
        if d == "sp" and s == "hl":
            return bytes([0xF9])
    if mn == "ldh":
        d, s = ops
        if d == "a" and _ind(s):
            return bytes([0xF0, v(s[1:-1]) & 255])
        if s == "a" and _ind(d):
            return bytes([0xE0, v(d[1:-1]) & 255])
    if mn == "push":
        return bytes([0xC5 | RP2[ops[0]] << 4])
    if mn == "pop":
        return bytes([0xC1 | RP2[ops[0]] << 4])
    if mn == "add" and ops[0] == "hl":
        return bytes([0x09 | RP[ops[1]] << 4])
    if mn in ALU:
        o = ops[1] if len(ops) == 2 and ops[0] == "a" else ops[0]
        if o in REGS:
            return bytes([ALU[mn] | REGS[o]])
        return bytes([ALU[mn] | 0x46, v(o) & 255])
    if mn in ("inc", "dec"):
        o = ops[0]
        if o in REGS:
            return bytes([(0x04 if mn == "inc" else 0x05) | REGS[o] << 3])
        return bytes([(0x03 if mn == "inc" else 0x0B) | RP[o] << 4])
    if mn in CBOPS:
        return bytes([0xCB, CBOPS[mn] | REGS[ops[0]]])
    if mn in ("bit", "res", "set"):
        base = {"bit": 0x40, "res": 0x80, "set": 0xC0}[mn]
        return bytes([0xCB, base | v(ops[0]) << 3 | REGS[ops[1]]])
    if mn == "jr":
        op, tgt = (0x18, ops[0]) if len(ops) == 1 else (0x20 | CCS[ops[0]] << 3, ops[1])
        off = v(tgt) - (pc + 2)
        if final:
            assert -128 <= off <= 127, f"jr to {tgt} out of range ({off})"
        return bytes([op, off & 255])
    if mn in ("jp", "call"):
        if mn == "jp" and ops == ["hl"]:
            return bytes([0xE9])
        if len(ops) == 1:
            return bytes([0xC3 if mn == "jp" else 0xCD]) + w(v(ops[0]))
        return bytes([(0xC2 if mn == "jp" else 0xC4) | CCS[ops[0]] << 3]) + w(v(ops[1]))
    if mn == "ret":
        return bytes([0xC9]) if not ops else bytes([0xC0 | CCS[ops[0]] << 3])
    raise ValueError(f"cannot assemble: {mn} {','.join(ops)}")


def asm(org, src, ext=None):
    """Assemble `src` at address `org`. Returns (bytes, labels). `ext`: addresses of outside labels."""
    base = {k.lower(): v for k, v in (ext or {}).items()}
    prog = []
    for raw in src.splitlines():
        line = raw.split(";")[0].strip().lower()
        while ":" in line:
            name, line = line.split(":", 1)
            assert ("label", name.strip()) not in prog, f"label {name.strip()} defined twice"
            prog.append(("label", name.strip()))
            line = line.strip()
        if line:
            mn, _, rest = line.partition(" ")
            prog.append((mn, [o.strip() for o in rest.split(",")] if rest.strip() else []))
    labels = dict(base)
    for final in (False, True):
        out, pc = bytearray(), org
        for mn, ops in prog:
            if mn == "label":
                labels[ops] = pc
                continue
            b = _enc(mn, ops, pc, labels, final)
            out += b
            pc += len(b)
    own = {k: v for k, v in labels.items() if k not in base}
    return bytes(out), own


# ----------------------------------------------------------------------------------------------
# constants

HOOK_VBLANK = 0x0294
QUEUE_CALL, QUEUE_CALL_ORIG = 0x0291, bytes.fromhex("CDCB02")  # the VBlank handler's "call $02CB" (the tile queue at $C100 -> VRAM)
LCD_ON, LCD_ON_ORIG = 0x034A, bytes.fromhex("FA40FF")      # ld a,($FF40)
MAP_CLEAR, MAP_CLEAR_ORIG = 0x0380, bytes.fromhex("21FF9B")  # ld hl,$9BFF
# the menu's two "wait for line 56, then BGP = $D703 xor $30" sequences
LINE56_SITES = (0x0B43, 0x0BBC)
LINE56_ORIG = bytes.fromhex("F044" "FE38" "38FA" "FA03D7" "EE30" "E047")
VBLANK_ORIG = bytes.fromhex("FA03D7" "E047")            # ld a,($D703) ; ldh ($47),a
# the STAT handler's raster mode 2 ("background off above line $D700"): ldh a,($40) ; or 1 ; ldh ($40),a ; jr $0473
STAT_PAN, STAT_PAN_ORIG = 0x0449, bytes.fromhex("F040" "F601" "E040" "1822")
STAT_EXIT = 0x0473
PAN_AREA = (0x0068, 0x0100)                              # unused bytes after the interrupt vectors (152 bytes of $00)
# The game's sprite emitter copies each list entry as it is; it is not patched (the patcher asserts it).
SPR_ATTR, SPR_ATTR_ORIG = 0x0967, bytes.fromhex("2A" "E09B")
SPR_CTX = 0x0964, bytes.fromhex("2A" "E09A" "2A" "E09B" "444D" "2198FF" "2A" "12" "13")  # the emitter's code around the attribute load
CGB_FLAG = 0x143
RAM = (0xD7F0, 0xD7FD)
RAM_EXTRA = ((0xD800, 0xD8A6), (0xD8A8, 0xD8BF), (0xD8C1, 0xD8FF), (0xDA00, 0xDAFF), (0xD900, 0xD97F), (0xDB00, 0xDBFF))  # RAM the patch uses (asserted unused in the ROM)
PA_LY = 126  # ParseAhead starts only until this line: a parse takes up to 14.8 lines and must end before the VBlank (line 144)
BUILD = 128
LCD_OFF, LCD_OFF_ORIG = 0x0353, bytes.fromhex("FAFFFF")  # ld a,($FFFF): first instruction of "LCD off"
STAT_NOLYC, STAT_NOLYC_ORIG = 0x0432, bytes.fromhex("CA7F04")   # in the STAT handler: bit 2,a ; jp z,$047F (no LYC match)
CALLB1_AREA = (0x001D, 0x0040)                           # unused bytes between the restart vectors and the interrupt vectors (35 bytes of $00)
# Copy budget of one VBlank in units of 4.5 machine cycles: ParseCore adds the cost of each queue entry (tiles 2 each, CUT_ENTRY, CUT_JOB per colour job, CUT_FIXED to start) and cuts the queue before the entry that would exceed CUT_BUDGET.
CUT_FIXED, CUT_ENTRY, CUT_JOB, CUT_BUDGET = 55, 6, 24, 141

POST_HOOK, POST_HOOK_ORIG = 0x0253, bytes.fromhex("AFE096")      # in the main loop, just before the wait for the VBlank: "xor a ; ldh ($96),a" (then "halt")
POST_AREA = (0x0051, 0x0058)                              # 7 unused bytes after the timer vector ($0050: reti)
B1_ORG, B1_END = 0x509D, 0x8000                          # free run at the end of bank 1 (12131 bytes of $FF)

# Off-white: the arcade's white (222, 222, 222).
OFFW = 0x6F7B
# Galaga's colours are the arcade's palette PROM (8 bits per channel >> 3, BGR555); every Galaga colour is one of these.
ARC_RED, ARC_YEL, ARC_CYAN = 0x001F, 0x03FF, 0x6FE0
ARC_BLUE, ARC_DBLUE, ARC_GREEN = 0x6DA0, 0x6C00, 0x03E0
ARC_ORANGE, ARC_AMBER, ARC_PINK, ARC_PURPLE, ARC_TEAL = 0x011B, 0x02FF, 0x6C1F, 0x6C12, 0x4A40
# The four greys of the original Game Boy (white, light, dark, black).
GREYS = (OFFW, 0x5AD6, 0x318C, 0x0000)
# Menu palettes (BGR555): black background, the Super Game Boy's greens and gold.
SGB1 = (0x0000, 0x08A0, 0x1100, 0x02FF)       # logo lower band: background, dim, highlighted, yellow
SGB2 = (0x0000, 0x0140, 0x0200, 0x02FF)       # logo upper band
CYN = (0x0000, 0x6F00, 0x6F00, 0x6F01)  # Galaxian: the arcade's cyan (colour 3 is one red step off, invisible)
TEXT = (0x0000, ARC_RED, 0x0000, OFFW)         # "namco", copyright: red and off-white
INV = (0x0000, 0x318C, 0x5AD6, OFFW)          # BASE palette of every screen: inverted greys on the menu's dark background
TITLE = (0x0000, ARC_RED, 0x12E4, OFFW)        # palette 0 of the game's title screens (after the menu): background, red, green (the SGB's), off-white
# Galaxian start screen: the letters of the logo carry the gradient (shade 0), the panel behind is flat (shade 2), the outline is gold (shade 3). Palettes 3 (rows 2-4) and 4 (rows 5-6).
GALAXIAN_PANEL = 0x0000  # the logo panel
LOGOU = (0x0200, 0x0140, GALAXIAN_PANEL, 0x02FF)                         # upper band: bright green letters
LOGOL = (0x1100, 0x08A0, GALAXIAN_PANEL, 0x02FF)                         # lower band: dark teal letters
GRD = (0x0000, 0x001C, 0x001C, 0x001C)  # Galaxian: the arcade's red (1UP / HIGH SCORE numbers, WE ARE THE GALAXIANS, START)
RED = (0x0000, ARC_RED, ARC_RED, ARC_RED)                          # the START text: every shade but the background is red
TURQ = (0x0000, ARC_CYAN, ARC_CYAN, ARC_CYAN)  # PAUSE / STAGE / PLAYER n
WHT = (0x0000, OFFW, OFFW, OFFW)  # every shade off-white (results rows 10 and 12, HI-SCORE after column 10, the title's text rows)
YEL = (0x0000, ARC_YEL, ARC_YEL, ARC_YEL)                          # HI-SCORE, START, READY, SHOTS FIRED...: the arcade's yellow
LAV = (0x0000, 0x6F18, 0x6F18, 0x6F18)  # Galaxian: the arcade's pale lavender (HI-SCORE row, SCORE TABLE)
MAG = (0x0000, 0x6C18, 0x6C18, 0x6C18)  # Galaxian: the arcade's magenta (namco)
# Score table ships, by shade: flagship 1 top, 2 wings, 3 body; red alien 1 body, 2 wings, 3 eyes; purple 3 body, 2 wings, 1 eyes; teal 2 body, 1 wings, 3 eyes.
BLU, BLF, PUR, TEA, ORA, EYE, YLA = 0x6D60, 0x6C00, 0x6C10, 0x4A00, 0x00F8, 0x001C, 0x039C  # BLU the red alien's wings, BLF the other wings, PUR purple body, TEA teal body, ORA flagship top, EYE the aliens' red, YLA the aliens' yellow
SHIP = (0x0000, EYE, CYN[1], LAV[1] + 1)  # red nose, cyan centre, wings in the text's lavender (one red step off, invisible)
SHA = (0x0000, ORA, BLF, YLA)
SHB = (0x0000, EYE, BLU, YLA)
SHC = (0x0000, EYE, BLF, PUR)
SHD = (0x0000, BLF, TEA, EYE)
EXPL = (0x0000, 0x2318, EYE, MAG[1])  # colour code 7 of the arcade: pale yellow, red, magenta (alien and ship explosions, score pop-ups)
DARK = (0, 0, 0, 0)                                             # fades: the logo is dark until the steady map $E4
assert SHIP[2] == CYN[1] and SHIP[1] == GRD[1], "the ship's centre colour is the CONVOY CHARGER cyan, its nose the red of the text"
assert GRD[1] == EYE, "Galaxian: the red of the text is the aliens' red (the arcade has one red)"
assert all(b[3] & 255 != SHIP[3] & 255 for b in (MAG, LAV, CYN, RED, GRD, LOGOU, LOGOL)), "read-back (colour 3 of BG palette 5: SHIP; MAG, the title's and the score table's, must differ)"
assert all(b[3] & 255 not in (0xBF, 0xD6, 0x1F) for b in (LAV, LOGOU, LOGOL, MAG, CYN, GRD)), "the read-back bytes must differ from what palettes 2, 3, 4 and OBJ 3 held before (RED is Galaga's text palette, not read back by Galaxian, and its colour 3 is now $001F)"
BLTY = (0x0000, 0x03FF, 0x03FF, 0x03FF)  # OBJ 0: the player's shot, pure yellow (a fixed colour of the board)
BLTW = (0x0000, 0x7FFF, CYN[1], CYN[1])  # OBJ 2: the text (cyan, shade 3) and the aliens' bombs (pure white, colour 1)
PALETTES = {"BLTY": BLTY, "BLTW": BLTW, "INV": INV, "GREY": GREYS, "SGB1_": SGB1, "SGB2_": SGB2, "SHIP": SHIP, "TEXT": TEXT, "TITLE": TITLE, "LOGOU": LOGOU, "LOGOL": LOGOL, "DARK": DARK, "RED": RED, "GRD": GRD, "TURQ": TURQ, "YEL": YEL, "WHT": WHT, 
            "LAV": LAV, "CYN": CYN, "MAG": MAG, "SHA": SHA, "SHB": SHB, "SHC": SHC, "SHD": SHD, "EXPL": EXPL}

# Galaxian's sprite rule: tile >> 2 -> OBJ palette (0 = the game's attribute stays), one row per kind of sprite; the patcher applies it to every entry of the game's sprite lists.
# Missiles and text need the list: the shot and the bombs share tile $58; PLAYER 1 / 2 and GAME OVER share letters with READY. The shot is the list $4472 (one entry); every other entry of tiles $58-$5B is a bomb.
MISSILE, TEXTC = 8, 9                               # the table's codes for "ask the list": a missile, a text letter (palettes are 1-7)
assert (MISSILE, TEXTC) == (8, 9), "galaxian_attr asks the list for the table's codes 8 (a missile) and 9 (text)"
# Text lists (bank 2): the letters are cyan (OBJ 2) except PLAYER 1, PLAYER 2 and GAME OVER, which are red (OBJ 6, colour 3). TEXT_SPAN covers the red lists; the READY lists inside it stay cyan.
TEXT_PAL_RED = 6
TEXT_SPAN, TEXT_CYAN = (0x456A, 0x4623), ((0x4586, 0x4597), (0x45D4, 0x45E5))
PLAYER_T, READY_T, OVER_T = (0xD0, 0xCC, 0xC1, 0xD9, 0xC5, 0xD2), (0xD2, 0xC5, 0xC1, 0xC4, 0xD9), (0xC7, 0xC1, 0xCD, 0xC5, 0xCF, 0xD6, 0xC5, 0xD2)
TEXT_LISTS = ((0x456A, PLAYER_T + (0xB1,)), (0x459B, PLAYER_T + (0xB1,)), (0x45B8, PLAYER_T + (0xB2,)), (0x45E9, PLAYER_T + (0xB2,)), (0x4606, OVER_T),       # red: (the attribute byte of the first entry, the tiles of the entries)
              (0x4555, READY_T), (0x4586, READY_T), (0x45D4, READY_T))                                                                                       # cyan
SHOT_END, SHOT_PAL, BOMB_PAL = 0x4477, 0, 2  # the shot's entry ends at SHOT_END; shot = OBJ 0, bombs = OBJ 2 with a tile copy in VRAM bank 1 (attribute bit 3)
MISSILE_LISTS = ((0x4472, bytes.fromhex("0108045800010704")), (0x447C, bytes.fromhex("0207045800070558")))
SPRITE_KINDS = (                                   # (what, first tile, last tile, OBJ palette)
    ("red alien (SHB), 5 rotation frames",        0x00, 0x13, 4),
    ("purple alien (SHC), 5 frames",              0x14, 0x27, 5),
    ("teal alien (SHD), 5 frames",                0x28, 0x3B, 6),
    ("flagship (SHA), 5 frames",                  0x3C, 0x4F, 3),
    ("the ship, in flight or not (SHIP)",         0x50, 0x57, 7),
    ("missiles: galaxian_attr asks the list",           0x58, 0x5B, MISSILE),  # the shot: SHOT_PAL; the bombs: BOMB_PAL
    ("the ship's explosion (EXPL)",               0x60, 0x9F, 1),
    ("text: digits, letters (CYN; red in the lists of TEXT_CYAN's complement)", 0xB0, 0xDB, TEXTC),
    ("an alien's explosion (EXPL)",               0xE0, 0xEF, 1),
    ("score pop-ups 800 300 200 150 (EXPL: the arcade's colour code 7; the tiles use shade 3 only = magenta)", 0xF0, 0xFF, 1),
)
def sprite_table():
    t = [0] * 64
    for what, a, b, pal_ in SPRITE_KINDS:
        assert a % 4 == 0 and (b + 1) % 4 == 0 and 0 < pal_ <= TEXTC, what
        for k in range(a >> 2, (b >> 2) + 1):
            assert t[k] == 0, ("the kinds overlap", what)
            t[k] = pal_
    return t
SPR_TABLE = sprite_table()
# Galaxian's OBJ palettes: (number, table label, colours), loaded by BlankGalaxian while the screen is blank.
# Galaga's sprite colours follow the tile's raw shades (1 light grey, 2 dark grey, 3 black), not what OBP0 / OBP1 make of them.
BEE = (0x0000, ARC_YEL, ARC_BLUE, ARC_RED)
BUT = (0x0000, ARC_RED, ARC_BLUE, OFFW)
BOSS = (0x0000, ARC_ORANGE, ARC_TEAL, ARC_YEL)
BOSH = (0x0000, ARC_PINK, ARC_BLUE, ARC_PURPLE)
BOSHG = (0x0000, ARC_BLUE, ARC_TEAL, ARC_PURPLE)  # the formation's hit Boss: the game's art uses shades 1 and 3; shade 2 only on the healthy half of the tiles shared by two Bosses ($06 $0E $16 $1E $26 $2E $36 $3E): teal there
SCOR = (0x0000, ARC_RED, ARC_CYAN, ARC_AMBER)
POP = (0x0000, ARC_CYAN, OFFW, ARC_RED)  # OBJ 7 without a beam: cyan / off-white / red (the player's explosion, phases 1-3)
# The creature tiles $60-$7F are one of six sets (Scorpion, Stingray, Galboss; Dragonfly, Satellite and Enterprise share BUT); OBJ 6 holds the colours of the loaded set (ObjSetGalaga).
# Stage badges: BG palettes 4, 6 and 7 carry text in shade 3 only, so their shades 1 and 2 are free. Badge 50 (tile $79) uses palette 4 as it is; badges 30, 20 and 10 (tiles $7A-$7C) are copies in VRAM bank 1 with their shades moved (BADGE_MAP).
BDGA = (0x0000, ARC_RED, ARC_DBLUE, OFFW)
BDGB = (0x0000, ARC_YEL, ARC_PURPLE, ARC_RED)
BDGC = (0x0000, ARC_YEL, ARC_DBLUE, ARC_CYAN)
BADGE_ROM, BADGE_SRC = 0x130BE, bytes.fromhex("d7efa5ff00ff00ff42ff667e3c181818" "3e775d7f5d7749772a7f1c3e001c0008" "087f6b7f7f7f7f7f2a7f2a3e081c0008")      # tiles $7A $7B $7C in bank 4 (the game copies them to VRAM $97A0)
BADGE_MAP = (((0, 0), (1, 0), (2, 2), (3, 1)), ((0, 0), (1, 2), (2, 2), (3, 1)), ((0, 0), (1, 2), (2, 2), (3, 1)))      # per tile: (old shade, new shade): 30: black eye and feet; 20: shade 1 = purple; 10: as 20 (it has no shade 1)
def badge_tiles(rom):
    """The three badge tiles with their shades moved (BADGE_MAP), for VRAM bank 1; the patcher refuses a ROM whose tiles are not where they are expected."""
    if bytes(rom[BADGE_ROM:BADGE_ROM + 48]) != BADGE_SRC:
        sys.exit(f"Refusing to patch: the badge tiles are not where they are expected (ROM ${BADGE_ROM:05X}).")
    out = bytearray()
    for t in range(3):
        m = dict(BADGE_MAP[t])
        for y in range(8):
            lo, hi = BADGE_SRC[t * 16 + 2 * y], BADGE_SRC[t * 16 + 2 * y + 1]
            nlo = nhi = 0
            for x in range(8):
                sh = m[((lo >> (7 - x)) & 1) | (((hi >> (7 - x)) & 1) << 1)]
                nlo |= (sh & 1) << (7 - x); nhi |= (sh >> 1) << (7 - x)
            out += bytes((nlo, nhi))
    return bytes(out)
BADGE_BYTES = b""
STNG = (0x0000, ARC_PINK, ARC_GREEN, ARC_RED)
GALB = (0x0000, ARC_ORANGE, ARC_DBLUE, ARC_YEL)
# OBJ 0, the sprites without a rule: the explosion (the alien burst, tiles $82-$8E, and the player's blob): shade 1 yellow, 2 red, 3 white.
EXPLO = (0x0000, ARC_YEL, ARC_RED, OFFW)
# Attribute bit 4 (OBP1 on a Game Boy) inverts shades 1 and 3, and on a Color selects the odd palette of a pair: 2 / 3 (butterfly, fighter, aliens' missiles), 4 / 5 (Boss healthy / hit), 7 (the beam's second phase). BUTI is the inverse of BUT; the beam's colours 1 and 3 are exchanged by ObjPalGalaga (BEAM / BEMI). check_galaga_lists tests the rule against the ROM.
BUTI = (0x0000, OFFW, ARC_CYAN, ARC_RED)  # colour 2 is no sprite's here: it holds the cyan of the explosion's phase 4 and of the pop-ups 1500 and 1600
BEAM = (0x0000, ARC_CYAN, ARC_BLUE, ARC_BLUE)
BEMI = (0x0000, ARC_BLUE, ARC_CYAN, ARC_CYAN)
PALETTES.update({"EXPLO": EXPLO, "BEE": BEE, "BUT": BUT, "BUTI": BUTI, "BOSS": BOSS, "BOSH": BOSH, "BOSHG": BOSHG, "SCOR": SCOR, "POP": POP, "STNG": STNG, "GALB": GALB, "BEAM": BEAM, "BEMI": BEMI, "BDGA": BDGA, "BDGB": BDGB, "BDGC": BDGC})
GALAGA_OBJ_SET = ((0, "BaseExplo", EXPLO), (1, "BaseBee", BEE), (2, "BaseBut", BUT), (3, "BaseButI", BUTI), (4, "BaseBoss", BOSS), (5, "BaseBosh", BOSH), (6, "BaseScor", SCOR), (7, "BaseBeam", BEAM))  # (OBJ palette, table label, colours)
# The formation aliens are background tiles. In a game BG palettes 1 bee, 2 hit Boss, 3 Boss and 5 butterfly carry their colours, 4, 6 and 7 the badges and text; BgPalG loads them (one write per frame, each read back at one colour). The START screen reloads its own (TickList).
# The hit Boss keeps the game's two-shade art (shade 1 blue body, shade 3 purple parts); it and the tiles shared by two Bosses use BG palette 2 = BOSHG.
# Read-back colour per BG slot (GALAGA_BG_SET): it differs between the START screen's palette and Galaga's, so a changed palette is rewritten.
GALAGA_BG_SET = ((1, "BaseBee", BEE, 3), (2, "BaseBoshg", BOSHG, 3), (3, "BaseBoss", BOSS, 1), (5, "BaseBut", BUT, 2), (4, "BaseBdga", BDGA, 1), (6, "BaseBdgb", BDGB, 1), (7, "BaseBdgc", BDGC, 1))  # (BG palette, table, colours, the colour that is read back)
assert YEL[1] & 255 != BOSS[1] & 255 and WHT[3] & 255 != BOSHG[3] & 255 and TEXT[2] & 255 != BUT[2] & 255, "the read-back of a BG palette must tell the START screen's palette from Galaga's"
assert RED[1] & 255 != BDGB[1] & 255 and WHT[1] & 255 != BDGA[1] & 255 and TURQ[1] & 255 != BDGC[1] & 255, "the read-back of palettes 4, 6, 7 must tell the START screen's from the badges'"
assert all(c[k] & 255 != 0 for _, _, c, k in GALAGA_BG_SET), "a palette that was never written reads 0: the read-back byte must not be 0"
BEAM_OBJ = 0xC26B  # the id byte of the beam's object slot: n / n + 8 every 4 frames (the beam's shimmer)
OBJ_LOADED = 0xD900  # 1 = Galaga's OBJ palettes are loaded (ObjPalGalaga); 0 at boot and when a Galaxian game starts
# (kind, first tile, last tile, OBJ palette), one entry per tile pair (tile >> 1); the kinds follow the sprite ids (bank 4, list table at $4020).
GALAGA_KINDS = (
    ("boss (the hit one: attribute bit 4 -> palette 5)", 0x00, 0x13, 4),
    ("bee",                      0x20, 0x33, 1), ("bee, black version",       0xA8, 0xAB, 1), ("bee, black version",       0xB8, 0xBB, 1),
    ("butterfly",                0x40, 0x53, 2), ("butterfly, black version", 0xAC, 0xAF, 2), ("butterfly, black version", 0xBC, 0xBF, 2),
    ("beam",                     0x54, 0x5F, 7), ("beam",                      0xF4, 0xFF, 7),
    ("scorpion",                 0x60, 0x7F, 6),
    ("missile",                  0x38, 0x3B, 2), ("missile",                   0x9A, 0x9F, 2),
    ("score pop-ups: shade 1 = 400 (red), 2 = 1000-1600 (cyan), 3 = 800-3000 (amber): OBJ 7 holds the scorpion palette while there is no beam", 0x14, 0x1F, 7), ("score pop-ups", 0x34, 0x37, 7), ("score pop-ups", 0x3C, 0x3F, 7),
    ("fighter (one and two; the captured one: bit 4 -> palette 3)", 0xE0, 0xF3, 2),
)
# the sprite ids (list numbers) of the families, for the ROM check
GALAGA_IDS = ((range(0x00, 0x20), 4), (range(0x20, 0x30), 1), ([0xA0], 1), (range(0x30, 0x40), 2), ([0xB0], 2), (range(0x40, 0x60), 2), ([0xD0], 2),
              (range(0x60, 0x70), 6), (range(0x78, 0x7F), 7), (range(0x80, 0x90), 7), (list(range(0x90, 0xA0)) + [0x7F, 0xA1, 0xC0], 2))
# The player's explosion (the blob: lists $70-$73 = four phases, tiles $90-$99, shade 3 only) is drawn from a copy of the tiles in VRAM bank 1 (attribute bit 3): phases 1-3 on OBJ 7 (cyan / off-white / red), phase 4 on OBJ 3 with the tiles of phase 2, so its cyan and off-white swap.
BLOB_ROM = 0x1221E          # tiles $90-$99 (10 tiles, bank 4; the game copies them to VRAM $8900)
BLOB_SRC = bytes.fromhex(
    "0e0e33336e6e5f5fb7b7bbbbfdfd5e5e5e5efdfdbbbbb7b75f5f6e6e33330e0e"
    "0000000000000000080804040202010103030202060605050505050502020101"
    "000000000000000000003c3ce2e29d9d7f7fbcbcdbdbe4e4e0e0d4d4a2a2a1a1"
    "80804040202013130e0e0c0c1919121217172f2f2f2f2f2f1f1f1f1f2f2f4747"
    "0000010172728c8c7e7effffffffffff7c7cc9c9bbbbadadf7f79b9b2d2d7e7e")  # the original tiles
BLOB_LISTS = {0x70: 0x0F, 0x71: 0x0F, 0x72: 0x0F, 0x73: 0x0B}  # list id -> attribute bits: bit 3 = the bank 1 tile; palette 7 (phases 1-3) or 3 (phase 4)
BLOB_SHADE = {0: 0, 1: 3, 2: 1, 3: 2}   # painted index (1 red, 2 cyan, 3 off-white) -> shade of the tile (OBJ 7: shade 1 cyan, 2 off-white, 3 red)
# Blob art, painted by hand (0 transparent, 1 red, 2 cyan, 3 off-white; rows of 16 digits). Phase 1 is the 16 x 16 picture (the game draws its left 8 columns and their mirror image); phases 2 and 3 are the top-left quarter (drawn four times, mirrored). Objects of 8 x 16: $90 phase 1; $92 / $94 phase 2, left / right half; $96 / $98 phase 3.
BLOB_ART = [['0000222002220000', '0022003223002200', '0230111001110320', '0201111111111020', '2011011111101102', '2011101111011102', '2311110110111132', '0201111001111020', '0201111001111020', '2311110110111132', '2011101111011102', '2011011111101102', '0201111111111020', '0230111001110320', '0022003223002200', '0000222002220000'], ['0000000000000000', '0000000000000000', '0000000000000000', '0000000000000000', '0000200000000000', '0000010000223200', '0000003021300020', '0000000220022102', '0000002202222222', '0000001020223300', '0000023022033033', '0000020222300303', '0000030223300000', '0000020123030300', '0000002020300010', '0000000220330003'], ['2000000000000000', '0200000000000002', '0010000002220020', '0002002220002200', '0000222002222220', '0000220022213322', '0002200223333333', '0002002033333333', '0002022303333300', '0020223333003003', '0020223330333013', '0020233330303303', '0002233333330333', '0001233330033033', '0020223300103303', '0200023303333331']]
POP800_ROM = ((0x11A7E, 0x160), (0x11CFE, 0x3E0))  # the tiles $16 / $17 and $3E / $3F (pop-up 800, shade 3 only) in bank 4, and their VRAM addresses in bank 1
POP800_SRC = (bytes.fromhex("00000000000000000e0e0a0a0a0a0e0e0a0a0a0a0e0e00000000000000000000"), bytes.fromhex("0000000000000000eeeeaaaaaaaaaaaaaaaaaaaaeeee00000000000000000000"))
POPUP_LISTS = {0x78: 2, 0x79: 0x0C, 0x7A: 2, 0x7B: 3, 0x7C: 3, 0x7D: 4, 0x7E: 2}  # list id -> attribute bits of the pop-ups, each in the shade it uses: 400 OBJ 2, 1500 and 1600 OBJ 3, 800 OBJ 4 from a bank 1 copy (bit 3), 1000 OBJ 2, 2000 OBJ 4, 3000 OBJ 2. Tiles shared with other pop-ups stay on OBJ 7 in those lists
def _obj_bytes(rows_, c0):
    out_ = bytearray()
    for r0 in (0, 8):
        for r in range(r0, r0 + 8):
            lo = hi = 0
            for x in range(8):
                v = BLOB_SHADE[int(rows_[r][c0 + x])]; lo |= (v & 1) << (7 - x); hi |= (v >> 1) << (7 - x)
            out_ += bytes((lo, hi))
    return bytes(out_)
def blob_tiles(rom):
    """The ids $90-$99 (10 tiles = 5 objects, VRAM bank 1 at $8900) from BLOB_ART; the patcher refuses a ROM whose original blob tiles are not where they are expected."""
    if bytes(rom[BLOB_ROM:BLOB_ROM + 160]) != BLOB_SRC:
        sys.exit(f"Refusing to patch: the blob tiles are not where they are expected (ROM ${BLOB_ROM:05X}).")
    p1, p2, p3 = BLOB_ART
    return _obj_bytes(p1, 0) + _obj_bytes(p2, 0) + _obj_bytes(p2, 8) + _obj_bytes(p3, 0) + _obj_bytes(p3, 8)
# The player's missile (lists $90 one shot, $C0 double shot; tile $9A, unflipped, moving up) draws a tile of its own in VRAM bank 1 ($89A0, attribute bit 3) on OBJ 2: blue tip, off-white joint, red shaft.
# The aliens' missiles keep tile $9A in bank 0. The art is as seen on screen, 16 rows (0 transparent); the game's missile occupies rows 8-12, column 4.
PMISSILE_ROM = 0x122BE          # tiles $9A / $9B (bank 4, 32 bytes; the game copies them to VRAM $89A0)
PMISSILE_SRC = bytes.fromhex("0000000000000000000000000000000008080808080808000800000000000000")
PMISSILE_LISTS = {0x90: 0x0A, 0xC0: 0x0A}  # attribute bits: bit 3 = the bank 1 tile, palette 2
_E = "........"
PMISSILE_ART = (_E,) * 8 + ("....2...", "....2...", "....3...", "....1...", "....1...", _E, _E, _E)   # blue tip, off-white joint, red shaft
PMISSILE_BYTES = b""
LIST_BITS = {**BLOB_LISTS, **POPUP_LISTS, **PMISSILE_LISTS}   # list id -> attribute bits 0-3 (palette; bit 3 = the tile in VRAM bank 1)
assert len(LIST_BITS) == len(BLOB_LISTS) + len(POPUP_LISTS) + len(PMISSILE_LISTS), "a list has one rule"
def missile_tiles(rom):
    """The player's missile tile (32 bytes for VRAM bank 1 at $89A0) from PMISSILE_ART, row by row (the lists draw it unflipped). The patcher refuses a ROM whose original tile is not where it is expected."""
    if bytes(rom[PMISSILE_ROM:PMISSILE_ROM + 32]) != PMISSILE_SRC:
        sys.exit(f"Refusing to patch: the player's missile tile is not where it is expected (ROM ${PMISSILE_ROM:05X}).")
    art = PMISSILE_ART
    assert len(art) == 16 and all(len(r) == 8 for r in art)
    out = bytearray()
    for y in range(16):
        row = [int(c) if c != "." else 0 for c in art[y]]
        out += bytes((sum((v & 1) << (7 - x) for x, v in enumerate(row)), sum((v >> 1) << (7 - x) for x, v in enumerate(row))))
    return bytes(out)
def pop800_tiles(rom):
    """The tiles of the pop-up 800 with shade 3 turned into shade 1 (the high plane cleared), 64 bytes for VRAM bank 1."""
    for (at, _dst), src in zip(POP800_ROM, POP800_SRC):
        if bytes(rom[at:at + 32]) != src:
            sys.exit(f"Refusing to patch: the tiles of the pop-up 800 are not where they are expected (ROM ${at:05X}).")
    return bytes(b if k & 1 == 0 else 0 for src in POP800_SRC for k, b in enumerate(src))
BLOB_BYTES = b""
POP800_BYTES = b""
def galaga_table():
    t = [0] * 128
    for what, a, b, pal_ in GALAGA_KINDS:
        assert a % 2 == 0 and b % 2 == 1, what
        for k in range(a >> 1, (b >> 1) + 1):
            assert t[k] == 0, ("the kinds overlap", what)
            t[k] = pal_
    for tile in range(0x90, 0x9A, 2):
        assert t[tile >> 1] == 0, ("the blob overlaps another kind", hex(tile))
    return t
GALAGA_TABLE = galaga_table()
def galaga_lists(rom):
    """(id, ROM offset, entries) of every sprite list of Galaga (bank 4, pointer table at $4020); an entry is 4 bytes after the count byte: dy, dx, tile, attribute."""
    B = 4 * 0x4000
    for i in range(256):
        p = rom[B + 0x20 + 2 * i] | rom[B + 0x21 + 2 * i] << 8
        n = rom[B + p - 0x4000] if 0x4000 <= p < 0x8000 else 0
        if 0 < n <= 30:
            yield i, B + p - 0x4000, n
def check_galaga_lists(rom):
    """Checks the stock sprite lists (bank 4): a tile has one palette in every list, the table agrees, and attribute bit 4 occurs only where the palette is odd or on the Boss (pair 4 / 5)."""
    want = {}; bit4 = {}
    for i, at0, n in galaga_lists(rom):
        pal_ = next((q for ids, q in GALAGA_IDS if i in ids), 0)
        for k in range(n):
            tile = rom[at0 + 1 + 4 * k + 2]; attr = rom[at0 + 1 + 4 * k + 3]
            assert want.setdefault(tile, pal_) == pal_, f"tile {tile:02X} is in two kinds of sprite"
            assert attr & 0xF == 0, f"list {i:02X}: the attribute already has palette or bank bits"
            if attr & 0x10 and pal_:
                assert pal_ % 2 == 1 or pal_ in (2, 4), f"list {i:02X} (palette {pal_}) uses OBP1: the odd palette of the pair is not defined"
                bit4.setdefault(pal_, set()).add(i)
    assert len(want) >= 90 and sum(1 for v in want.values() if v) >= 30, "the sprite lists of bank 4 were not found"
    for tile, pal_ in want.items():
        assert GALAGA_TABLE[tile >> 1] == pal_, f"Galaga sprite table: tile {tile:02X} should be palette {pal_}, the table gives {GALAGA_TABLE[tile >> 1]}"
    assert bit4.get(4) == set(range(0x10, 0x20)), "the hit boss is the ids $10-$1F (attribute bit 4)"
    assert bit4.get(2) == set(range(0x50, 0x60)) | {0x7F, 0xA1}, "OBP1 on palette 2: the captured fighter (ids $50-$5F) and the missiles $7F, $A1 (their inversion = palette 3)"
    assert bit4.get(7) == set(range(0x88, 0x90)), "the beam's second phase: the ids $88-$8F"
    return len(want)
def odd_pair(attr):
    """Attribute bit 4 (OBP1 on a Game Boy) selects the odd palette of a pair on a Color: bit 0 is set with it."""
    return attr | 1 if attr & 0x10 else attr
def list_attr(tile, attr):
    """The attribute byte of a Galaga list entry: the table's palette in bits 0-2 (0 = the entry stays), odd_pair for bit 4. A Game Boy and a Super Game Boy ignore bits 0-3."""
    pal_ = GALAGA_TABLE[tile >> 1]
    if not pal_:
        return attr
    return odd_pair((attr & 0xF0) | pal_)
def patch_galaga_lists(rom):
    """Writes list_attr into every entry of Galaga's sprite lists (bank 4, the same lists check_galaga_lists reads); only attribute bytes change. Returns the number of entries changed."""
    B = 4 * 0x4000
    done = set(); changed = 0
    before = bytes(rom[B:B + 0x4000])
    for i, at0, n in galaga_lists(rom):
        for k in range(n):
            at = at0 + 1 + 4 * k + 3
            if at in done:
                continue
            done.add(at)
            new = (rom[at] & 0xF0) | LIST_BITS[i] if i in LIST_BITS else list_attr(rom[at - 1], rom[at])
            changed += new != rom[at]
            rom[at] = new
    assert all(rom[B + o] == before[o] or B + o in done for o in range(0x4000)), "the patcher changes the attribute bytes of the lists only (a tile number, dy or dx is read by a Game Boy and a Super Game Boy too)"
    return changed
# Galaxian's lists (bank 2) get their palettes like Galaga's: galaxian_attr applies SPRITE_KINDS, the text rule and the missile rule to every entry.
# A bomb draws a copy of tile $58 with shade 3 turned into shade 1, from VRAM bank 1 (attribute bit 3, Color only); the lists keep the tile numbers a Game Boy and a Super Game Boy read.
GALAXIAN_BANK, GALAXIAN_LISTS_END = 2, 0x4623  # bank 2, ids $00-$56, pointer table at $4020; the last list ends at $4623
BOMB_ROM = 0x9BA4                                      # ROM offset of the tiles $58 / $59 (bank 2, 32 bytes): shade 3 only (both planes equal)
BOMB_BYTES = b""
def bomb_tiles(rom):
    """the bombs' tiles ($58 / $59, 8 x 16) with shade 3 turned into shade 1 (the high plane cleared), for VRAM bank 1 at $8580."""
    src = bytes(rom[BOMB_ROM:BOMB_ROM + 32])
    if src != bytes.fromhex("0000000000000000000000000808080808080000000000000000000000000000"):
        sys.exit(f"Refusing to patch: the missile tiles are not where they are expected (ROM ${BOMB_ROM:05X}).")
    assert all(src[i] == src[i + 1] for i in range(0, 32, 2)), "the missile tile uses shade 3 only"
    return bytes(b if i % 2 == 0 else 0 for i, b in enumerate(src))
def galaxian_text_pal(at):
    """The palette of a text letter whose attribute byte is at CPU address `at` (bank 2): red inside TEXT_SPAN except the lists of TEXT_CYAN, else cyan (OBJ 2)."""
    if not TEXT_SPAN[0] <= at < TEXT_SPAN[1]:
        return 2
    return 2 if any(a <= at < b for a, b in TEXT_CYAN) else TEXT_PAL_RED
def galaxian_attr(at, tile, attr):
    """The attribute byte Galaxian's list entry gets (`at` = CPU address of its attribute byte)."""
    code = SPR_TABLE[tile >> 2]
    if code == 0:
        return attr
    bomb = False
    if code == MISSILE:
        pal_ = SHOT_PAL if at + 1 == SHOT_END else BOMB_PAL
        bomb = at + 1 != SHOT_END
    elif code == TEXTC:
        pal_ = galaxian_text_pal(at)
    else:
        pal_ = code
    new = odd_pair((attr & 0xF0) | pal_)
    return new | 8 if bomb else new
def patch_galaxian_lists(rom):
    """Writes galaxian_attr into every entry of Galaxian's sprite lists (bank 2); only attribute bytes change. Returns the number of entries changed."""
    B = GALAXIAN_BANK * 0x4000
    ptrs = sorted({rom[B + 0x20 + 2 * i] | rom[B + 0x21 + 2 * i] << 8 for i in range(256)})
    lists = [p for p in ptrs if 0x4000 <= p < GALAXIAN_LISTS_END]
    ends = [p + 1 + 4 * rom[B + p - 0x4000] for p in lists]
    assert ends == lists[1:] + [GALAXIAN_LISTS_END], "Galaxian's lists are packed one after the other up to $4623 (the table of bank 2 is not what the rule was written for)"
    before = bytes(rom[B:B + 0x4000]); done = set(); changed = 0
    for p in lists:
        for k in range(rom[B + p - 0x4000]):
            at = B + p - 0x4000 + 1 + 4 * k + 3
            done.add(at)
            new = galaxian_attr(0x4000 + at - B, rom[at - 1], rom[at])
            changed += new != rom[at]
            rom[at] = new
    assert all(rom[B + o] == before[o] or B + o in done for o in range(0x4000)), "the patcher changes the attribute bytes of the lists only (a tile number, dy or dx is read by a Game Boy and a Super Game Boy too)"
    return changed
GALAXIAN_BG_LOAD = ((0x88, "BaseLav"), (0xB0, "BaseGRd"), (0xB8, "BaseCyn"), (0x90, "BaseShB"), (0x98, "BaseShC"), (0xA0, "BaseShD"), (0xA8, "BaseShip"))   # (CGB BG palette index, table): 1 lavender, 6 red, 7 cyan, 2-4 the aliens, 5 the ship
OBJ_SET = ((1, "BaseExpl", EXPL), (2, "BaseCyn", CYN), (3, "BaseShA", SHA), (4, "BaseShB", SHB), (5, "BaseShC", SHC), (6, "BaseShD", SHD), (7, "BaseShip", SHIP))
def comp_text(a, port, e, label, tail="call"):
    """The code that writes one palette: A = shade map (a number or an address), C = port ($68 BG, $6A OBJ), E = $80 | palette * 8, HL = the table; `tail` is the instruction that ends with Comp."""
    return f"    ld a,{a}\n    ld c,${port:02X}\n    ld e,${e:02X}\n    ld hl,{label}\n    {tail} Comp\n"
def galaxian_bg_load_text():
    """The BG palettes a Galaxian game screen uses, from the game's BGP, written while the screen is blank."""
    return "".join(comp_text("($D703)", 0x68, e, label) for e, label in GALAXIAN_BG_LOAD)
def obj_load_text():
    # OBJ 0 holds the shot's yellow, OBJ 2 the text and the bombs; the bombs' tile copy goes to VRAM bank 1 while the screen is blank
    text = comp_text("$E4", 0x6A, 0x80, "BaseBlty") + "".join(comp_text("$E4", 0x6A, 0x80 | n * 8, "BaseBltw" if n == 2 else lab) for n, lab, _ in OBJ_SET)
    text += "    ld a,1\n    ldh ($4F),a\n    ld hl,BombTiles\n    ld de,$8580\n    ld b,32\n    call CopyN\n"  # the bombs' tiles $58 / $59 with shade 3 turned into shade 1
    return text
def galaga_bg_pal_text():
    """Galaga's BG palettes of the game (GALAGA_BG_SET): each one's colour is read back; the first wrong one is written (Comp, map $E4), one per frame."""
    out = []
    for n, lab, cols, k in GALAGA_BG_SET:
        out.append(f"    ld c,$68\n    ld a,${0x80 | n * 8 + 2 * k:02X}\n    ld (c),a\n    inc c\n    ld a,(c)\n    cp ${cols[k] & 255:02X}\n    jr z,bgq{n}\n"
                   + comp_text("$E4", 0x68, 0x80 | n * 8, lab, "jp") + f"bgq{n}:\n")
    return "".join(out)
OG_SETS = ((0x05, 0x07, "BaseScor", SCOR), (0x03, 0x07, "BaseStng", STNG), (0x0D, 0x0F, "BaseGalb", GALB),
           (0x1E, 0x0F, "BaseBut", BUT), (0x0B, 0x01, "BaseBut", BUT), (0x1B, 0x19, "BaseBut", BUT))      # the sets 0-5: tile $60's bytes 13 and 15 (VRAM $860D, $860F) tell them apart (checked against the ROM)
SETS_AT = 0x1311E                                               # ROM offset of the first of the six creature tile sets (bank 4 $711E, 8 poses of 64 bytes each = $200 bytes per set)
def check_creature_sets(rom):
    """ObjSetGalaga tells the set in VRAM from tile $60's bytes 13 and 15; the patcher refuses a ROM where the six sets do not have the bytes it expects."""
    for k, (b1, b2, _l, _c) in enumerate(OG_SETS):
        s_ = rom[SETS_AT + k * 0x200:SETS_AT + (k + 1) * 0x200]
        if (s_[13], s_[15]) != (b1, b2):
            sys.exit(f"Refusing to patch: creature set {k} is not where it is expected (ROM ${SETS_AT + k * 0x200:05X}).")
    assert len({(b1, b2) for b1, b2, _l, _c in OG_SETS}) == 6, "the six creature sets must be told apart"
def og_set_text():
    """every frame of the palette window (ObjPalGalaga, the table is filled) the set in VRAM tiles $60-$7F tells which colours OBJ 6 holds; one write when its colour 2 (high byte) is not that set's."""
    out = ["    ldh a,($4F)\n    and 1\n    jp nz,gbb\n"]
    for k, (b1, b2, lab, cols) in enumerate(OG_SETS):
        out.append(f"    ld a,($860D)\n    cp ${b1:02X}\n    jr nz,ogn{k}\n    ld a,($860F)\n    cp ${b2:02X}\n    jr nz,ogn{k}\n    ld hl,{lab}\n    ld d,${cols[2] >> 8:02X}\n    jp ogw\nogn{k}:\n")
    out.append("    jp gbb\nogw:\n    ld c,$6A\n    ld a,$B5\n    ld (c),a\n    inc c\n    ld a,(c)\n    cp d\n    jr z,gbb\n    ld a,$E4\n    ld c,$6A\n    ld e,$B0\n    jp Comp\ngbb:\n")
    return "".join(out)
def galaga_obj_pal_text():
    """Galaga's OBJ palettes 0-6 are loaded once, one per frame (step $D7F5 = n: palette n - 1 was written last frame). A frame reads that palette back (colour 3, low byte): wrong = written again, right = palette n is written (Comp, map $E4) and the step is n + 1.
    After palette 6 is right the flag OBJ_LOADED is set. ObjClrGalaga (a Galaxian game start) clears it and the step, so the next Galaga screen loads again. A step above 7 starts again at 0. Palette 7 (beam, pop-ups) follows below."""
    sets = [(n, lab, cols) for n, lab, cols in GALAGA_OBJ_SET if n != 7]
    assert [n for n, _l, _c in sets] == list(range(7))
    out = ["    ld a,(@OBJLOADED@)\n    and a\n    jp nz,gbm\n    ld a,($D7F5)\n    cp 8\n    jr c,olok\n    xor a\nolok:\n"]
    for n in range(8):
        out.append(f"    cp {n}\n    jr nz,os{n + 1}\n")
        if n:
            pn, plab, pcols = sets[n - 1]
            out.append(f"    ld c,$6A\n    ld a,${0x80 | pn * 8 + 6:02X}\n    ld (c),a\n    inc c\n    ld a,(c)\n    cp ${pcols[3] & 255:02X}\n    jr z,ow{n}\n"
                       + comp_text("$E4", 0x6A, 0x80 | pn * 8, plab, "jp") + f"ow{n}:\n")
        if n < 7:
            _n, lab, _c = sets[n]
            out.append(f"    ld a,{n + 1}\n    ld ($D7F5),a\n" + comp_text("$E4", 0x6A, 0x80 | n * 8, lab, "jp") + f"os{n + 1}:\n")
        else:
            out.append("    call ObjFillGalaga\n    ret\nos8:\ngbm:\n")
    out.append(og_set_text())
    # palette 7: BEAM while bit 3 of the beam's id ($C26B, lists 80-8F) is 0, BEMI (colours 1 and 3 exchanged) when it is 1, POP without a beam; one write when colour 3 (low byte) read back is not the wanted one's, only in the palette window
    b0, b1, b2 = BEAM[3] & 255, BEMI[3] & 255, POP[3] & 255
    assert len({b0, b1, b2}) == 3, "palette 7: the colour 3 read-back (low byte) of BEAM, BEMI and POP must differ"
    out.append(f"    ld a,(${BEAM_OBJ - 3:04X})\n    and a\n    jr z,gbi\n    ld a,(${BEAM_OBJ:04X})\n    cp $80\n    jr c,gbi\n    cp $90\n    jr nc,gbi\n    ld b,a\n    ldh a,($44)\n    sub 144\n    cp 9\n    ret nc\n    ld a,b\n    and 8\n    ld hl,BaseBeam\n    ld b,${b0:02X}\n    jr z,gb1\n    ld hl,BaseBeamI\n    ld b,${b1:02X}\n    jr gb1\n"
               f"gbi:\n    ldh a,($44)\n    sub 144\n    cp 9\n    ret nc\n    ld hl,BasePop\n    ld b,${b2:02X}\ngb1:\n"
               f"    ld c,$6A\n    ld a,$BE\n    ld (c),a\n    inc c\n    ld a,(c)\n    cp b\n    ret z\n    ld a,$E4\n    ld c,$6A\n    ld e,$B8\n    jp Comp\n")
    return "".join(out)

CODE = """
; ---- data first: the palette tables must lie within one 256-byte page (Comp adds to the low byte only)
BaseInv:
    dw INV0, INV1, INV2, INV3
BaseLogoGalaga1:
    dw SGB1_0, SGB1_1, SGB1_2, SGB1_3
BaseLogoGalaga2:
    dw SGB2_0, SGB2_1, SGB2_2, SGB2_3
BaseShip:
    dw SHIP0, SHIP1, SHIP2, SHIP3
BaseText:
    dw TEXT0, TEXT1, TEXT2, TEXT3
; ---- boot: check for a Color, then do what the save patch does (Load)
BootColour:
    call ColourInit
    jp Load
; menu tile rows 0-17 (20 columns each): BG palette per row (row 0 = the TM logo and the top of the Galaga logo)

; ColourInit: clear our flags, and on a Color set the flag to 2 ("build everything at the first VBlank").
; $FF4F (VRAM bank) reads $FE/$FF on a Color and $FF elsewhere: $FF + 1 = 0 means "not a Color".
ColourInit:
    xor a
    ld ($D7F7),a
    ld ($D7F2),a
    ld ($D7F5),a                ; Galaga's OBJ palette load step (ObjPalGalaga)
    ld (@OBJLOADED@),a               ; the OBJ palettes are not loaded (RAM is not zero at power-on)
    ldh a,($4F)
    inc a
    ret z
    ld a,2
    ld ($D7F7),a
    ret

; ---- RAM:  $D7F7 Color flag (0 = not a Color, 2 = first run, 1 = normal)
;            $D7F2 menu state: 0 off, 1 the menu's colours are active, 2 armed (the $0380 hook cleared the maps in this build:
;                  only a build that was armed AND has $D707 = 1 is the menu; the game's title screens also have $D707 = 1)
;            $D7F3 value for the lower half of the screen (the game's line-56 BGP), reset to $D703 each frame
;            $D7F4/5/6 the BGP/OBP0/OBP1 values the palettes were last built for, $D7F1 the same for $D7F3
;            $D7F0 0 = the menu's fixed palettes (ships, text) are still blank
; ---- BG palettes: 0 inverted greys on a dark background (every screen, from BGP); menu only: 1 Galaga upper, 2 Galaga lower (from BGP),
;      3 Galaxian upper, 4 Galaxian lower (from $D7F3), 5 ships, 6 text (fixed);
;      palette 0 is the BASE of every screen (the attribute map is cleared to 0 at each screen build)

; ---- VBlankHook: replaces "ld a,($D703) ; ldh ($47),a" in the VBlank handler
; Two questions, asked in this order (grouped by what they ask):
;   1. Does the SCREEN need work? Yes (-> VBlankScreen, the menu, title and raster code) on the first run, in the menu, when the game's BGP changed (a fade) and on a start screen.
;   2. If not, which GAME ticks? D7F8 = 3: Galaga (GameTick, selector 4). D7F8 = 0: nothing, the colours were painted when the screen was built.
; Not a Color: nothing (the two instructions above are the original's).
VBlankHook:
    ld a,($D703)
    ldh ($47),a
    ld a,($D7F7)
    and a
    ret z
    dec a                       ; 2 = first run
    jr nz,VBlankScreen
    ld a,($D7F2)                ; menu state
    and a
    jr nz,VBlankScreen
    ld a,($D703)                ; BGP changed
    push hl
    ld hl,$D7F4
    cp (hl)
    pop hl
    jr nz,VBlankScreen
    ld a,($D7F8)                ; title flag: 0 no start screen, 3 a Galaga game, 1 2 4 5 start screens
    and a
    ret z                       ; 0: nothing to tick
    cp 3
    jr nz,VBlankScreen          ; a start screen
    push bc
    push de
    push hl
    ld a,4
    call CallB1
    pop hl
    pop de
    pop bc
    ret
VBlankScreen:
    ld a,($D7F7)
    push bc
    push de
    push hl
    cp 2
    jr nz,vb0
    ld a,1
    ld ($D7F7),a
    ld a,($D703)                ; the cache $D7F4 = BGP xor 1, so that the first VBlank builds the top (OBJ 0 / OBJ 1 have no cache any more: nothing rebuilds them)
    xor 1
    ld ($D7F4),a
vb0:
    ld a,($D703)
    ld hl,$D7F4
    cp (hl)
    jr z,vb1
    call BuildTop
    ld a,($D7F2)
    and a
    jr nz,vbx
vb1:
    ld a,($D7F2)
    cp 1
    jr nz,vbx
    ld a,($D7F3)
    ld hl,$D7F1
    cp (hl)
    jr z,vb1b
    call BuildBot
    jr vbx
vb1b:
    ld a,($D7F0)
    and a
    jr nz,vbx
    inc a
    ld ($D7F0),a
    ld a,$E4
    call BuildFixed
    jr vbx
vbx:
    ld a,($D703)
    ld ($D7F3),a
    call PanVBlank
    pop hl
    pop de
    pop bc
    ret

; PostMore (PostHook jumps here: the main loop's wait for the VBlank): bank 0 decides what the running game needs, so neither game enters the other's code.
; Not a Color: nothing. Galaga: ParseAhead (selector 8, which calls HideOff first). Galaxian: only HideOff (selector 9), and only while an OBP is $00 (the screen is blank).
PostMore:
    ld a,($D7F7)
    and a
    ret z
    ld a,($D70C)
    and a
    jr nz,pmg
    ld a,($D704)
    and a
    jr z,pmh
    ld a,($D705)
    and a
    ret nz
pmh:
    ld a,9
    jp CallB1
pmg:
    ld a,8
    jp CallB1

; QStubGalaga (QStub jumps here for Galaga only): save the queue's first byte for TextSrc and count the VBlank, then the game's own queue copy.
QStubGalaga:
    ld a,($C100)
    ld ($D7FD),a
    ld hl,$D892
    inc (hl)
    res 7,(hl)
    jp $02CB

; BuildTop (A = the BGP value): BG palette 0 (inverted greys); in the menu (flag 1) also palettes 1 and 2 (Galaga).
; Sets the cache $D7F4 = A.
BuildTop:
    ld ($D7F4),a
    ld c,$68
    ld e,$80
    call TopTable
    call Comp
    ld a,($D7F2)
    and a
    ret z
    ld a,($D7F4)
    ld e,$88
    ld hl,BaseLogoGalaga2
    call Comp
    ld a,($D7F4)
    ld e,$90
    ld hl,BaseLogoGalaga1
    jp Comp

; BuildBot (A = the lower-half value): BG palettes 3 and 4 (Galaxian). Sets the cache $D7F1 = A.
BuildBot:
    ld ($D7F1),a
    ld c,$68
    ld e,$98
    ld hl,BaseLogoGalaga2
    call Comp
    ld a,($D7F1)
    ld e,$A0
    ld hl,BaseLogoGalaga1
    jp Comp

; BuildFixed (A = shade map): BG palettes 5 (ships) and 6 (text). Map $E4 = the real colours, $00 = blank.
BuildFixed:
    ld c,$68
    push af
    ld e,$A8
    ld hl,BaseShip
    call Comp
    pop af
    ld e,$B0
    ld hl,BaseText
    jp Comp

; ---- Hook34A: in "LCD on" (replaces its first instruction, ld a,($FF40)).
; Every screen: palette 0 is built from the REAL BGP ($FF47), as the DMG shows it for the first frame (the game
; copies $D703 into $FF47 only at the next VBlank, and $FF47 is usually blank here).
; Menu build ($D707 = 1, called from $0CD6; flag $D7F2 = 1): the whole attribute map = palette 6, the rows
; of AttrRows on top, palettes 1-4 from $FF47 and 5-6 blank; the VBlank hook reveals them one job per frame.
; Any later screen build that did not go through the $0380 clear (e.g. the game's title screens) still has the
; menu's attributes and flag: they are cleared here (hx), so no menu colours leak into the next screen.
; NOTE the game's title screens call this with $D707 still 1 (caller $26A8) and WITHOUT a $0380 clear before it, so
; $D707 = 1 alone does not make the menu: $D7F2 must be 2 (armed). Every other call ends with $D7F2 = 0.
Hook34A:
    ld a,($D7F7)
    and a
    jp z,h34
    push bc
    push de
    push hl
    ld a,3                      ; TitleFlag (selector 3, FlagCore)
    call CallB1
    ld a,6
    call CallB1
    pop hl
    pop de
    pop bc
RevealTail:                     ; ends the blank (selector 1)
    ld a,1
    call CallB1
h34:
    ld a,($FF40)
    ret

; ---- Hook380: replaces the first instruction of "clear the tile map" with a jump (the routine was reached by call).
; Not a Color: do what the original does (ld hl,$9BFF, then on to its ld bc,$0400 at $0383).
; On a Color: clear the tile map AND the attribute map (VRAM bank 1), unrolled, so the LCD-off time is
; shorter than the original's single loop (about 10 cycles per byte instead of 36). The menu flag goes off.
; Also clears the second map ($9C00-$9FFF, both banks): the pan fix shows it (blank) above the line where the game
; switches the background off (see PAN below). The game itself never displays that map.
; Leaves what the original leaves: HL = $97FF, BC = 0, A = 0.
; Fill (A = value) is the same unrolled loop, also used by the menu's attribute fill.
Hook380:
    ld a,($D7F7)
    and a
    jr nz,hc
    ld hl,$9BFF
    jp $0383
hc:
    ld a,2
    ld ($D7F2),a
    dec a
    ldh ($4F),a
    call Zero4
    xor a
    ldh ($4F),a
    call ZeroHi
    ld c,a
Zero:
    xor a
Fill:
    ld hl,$9BFF
FillHL:
    ld b,128
z1:
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    ld (hl-),a
    dec b
    jr nz,z1
    ret

; ---- Comp: write one palette, translated through a shade map (BGP/OBP style).
; in: A = shade map, C = index port ($68 BG, $6A OBJ), E = $80 | palette*8, HL = 4 colours (8 bytes).
; shade s gets colour number (map >> 2s) & 3. Keeps C. Uses A, B, D, E, HL. The table must not cross a page.
; BG palettes only: map $FF (the game's "wipe to black": every shade the darkest entry) is treated as $00, so
; it stays dark. With the inverted base, entry 3 is white and the wipe would flash white.
Comp:
    ld d,a
    ld a,c
    cp $68
    jr nz,cq0
    ld a,d
    cp $FF
    jr nz,cq0
    ld d,0
cq0:
    ld a,e
    ld (c),a
    inc c
    ld e,l
    ld b,4
cm1:
    ld a,d
    and 3
    add a,a
    add a,e
    ld l,a
    ld a,(hl+)
    ld (c),a
    ld a,(hl)
    ld (c),a
    srl d
    srl d
    dec b
    jr nz,cm1
    dec c
    ret
"""

# ---- PAN: hides the future bottom of the screen during the start screens' roll-in (and any screen in raster mode 2).
# The game's raster mode 2 means "background OFF above line $D700": the VBlank handler clears LCDC bit 0 and the STAT
# handler (LYC = $D700) sets it again. A Color ignores that bit, so the lines above show whatever the map holds.
# On a Color we use LCDC bit 3 (background map select) instead: map $9C00 (kept blank by Hook380, both banks) above the
# line, map $9800 from the line on. DMG/SGB: the game never sets bit 3, so nothing changes there.
PAN = """
; ---- LineShim: replaces the menu's "wait for line 56, then BGP = $D703 xor $30" (13 bytes, 2 sites).
; Same timing as the original, plus: $D7F3 = the value for the lower half of the screen, which the
; VBlank hook turns into palettes 3 and 4 (a Color ignores BGP).
LineShim:
    ldh a,($44)
    cp $38
    jr c,LineShim
    ld a,($D703)
    xor $30
    ldh ($47),a
    ld ($D7F3),a
    ret

; PanVBlank (Color only, called from VBlankHook at the end of every VBlank): bit 3 set while the raster mode ($FFA9) is 2,
; cleared otherwise. Then, on the game's start screens (title flag $D7F8), TitleTick (bank 1, selector 2). Uses A.
PanVBlank:
    ldh a,($A9)
    cp 2
    ldh a,($40)
    res 3,a
    jr nz,pv2
    set 3,a
pv2:
    ldh ($40),a
    ld a,($D7F8)
    and a
    ret z
    cp 3
    ld a,4
    jr z,pv3
    ld a,2
pv3:
    jp CallB1

; PanStat: replaces mode 2's "ldh a,($40) ; or 1 ; ldh ($40),a ; jr $0473" in the STAT handler. Does exactly that first
; (so a DMG/SGB behaves as before, 4 cycles later), then on a Color also clears bit 3: the background map from here on.
PanStat:
    ldh a,($40)
    or 1
    ldh ($40),a
    push af
    ld a,($D7F7)
    and a
    jr z,ps1
    ldh a,($40)
    and $F7
    ldh ($40),a
ps1:
    pop af
    jp $0473

; TopTable: HL = the colours of BG palette 0: the title screens' own (red, green, white), else the inverted greys. Keeps A (the shade map).
TopTable:
    ld hl,BaseInv
    ld b,a
    ld a,($D7F8)
    dec a
    ld a,b
    ret nz
    ld hl,BaseTitle
    ret
BaseTitle:
    dw TITLE0, TITLE1, TITLE2, TITLE3

; SOFT RESET: the game's A+B+Select+Start jumps to $019C (di, LCDC = $84, call $0353 from $01A1, return address $01A4) WITHOUT clearing
; the work RAM, so our flags survive: $0353 called from $01A1 always switches the LCD off (original routine), and if the screen was
; blank at the time, the blank state is undone first (selector 0, b = 2 in Entry1).
; ---- Hook353 replaces the first instruction of "LCD off" ($0353) with a jump here.
; Not a Color, or a Color before its first VBlank (boot): the original routine ($D7FA, the blank flag, is cleared on the way).
; Otherwise: blank in bank 1 (selector 0, see BANK1) instead of switching the LCD off. Keeps BC, DE, HL (bank 1 does).
Hook353:
    ld a,($D7F7)
    dec a
    jr nz,h353c
    xor a
    jp CallB1
h353c:
    xor a
    ld ($D7FA),a
    ld a,($FFFF)
    jp $0356

; BlankStat: replaces the target of "jp z,$047F" in the game's STAT handler (taken when the LYC flag is clear; AF, BC, DE, HL are
; already pushed). While the screen is blank ($D7FA = 1) the STAT interrupt is the mode-2 one: wait here until the PPU is in
; HBlank or VBlank (STAT bits 0-1: mode 0/1), so the interrupted code only runs when VRAM is open. Otherwise: the original exit.
BlankStat:
    ld a,($D7FA)
    and a
    jr z,bsx
bs1:
    ldh a,($41)
    and 2
    jr nz,bs1
bsx:
    jp $047F

; the entry's Y ($FF98) = 0 (off screen) when the OBP the attribute ($FF9B) selects (bit 4: OBP1, else OBP0; the game's copies $D705 / $D704) is $00, which is what the DMG draws as nothing. Uses A.
; ZeroHi: clear $9C00-$9FFF of the current VRAM bank. Zero4: that, then $9800-$9BFF of the current bank.
ZeroHi:
    xor a
    ld hl,$9FFF
    jp FillHL
Zero4:
    call ZeroHi
    jp Zero
"""

# ---- bank 0 (CALLB1_AREA): the trampoline into bank 1. A = selector (0 blank, 1 reveal), kept in $D7FC.
# Saves the bank that is mapped (every bank starts with its own number at $4000, the game's own trick), maps bank 1, calls the
# bank-1 entry, maps the old bank back. The VBlank handler does the same around its call to $4008, so an interrupt in between is safe.
CALLB1 = """
CallB1:
    ld ($D7FC),a
    ld a,($4000)
    push af
    ld a,1
    ld ($2000),a
    call B1Entry
    pop af
    ld ($2000),a
    ret
"""

# QStub (Galaga only, a Galaxian game goes straight on to $02CB; in the trampoline area, 10 bytes): the VBlank handler's call to the tile queue ($0291, "call $02CB") lands here. $02CB copies the queue to VRAM
# and then sets its first byte ($C100) to 0 (the entries stay in RAM): the first byte is saved in $D7FD, so TextSrc (bank 1, after the copy) can read the same
# queue again and give the text its colours. On a DMG / SGB the byte is written too (an unused byte, checked at build time) and nothing else happens.
QSTUB = """
QStub:
    ld a,($D70C)
    and a
    jp z,$02CB
    jp QStubGalaga"""

# ---- bank 1 (from B1_ORG): blank and reveal. Stack on entry: [return to CallB1][AF = the old bank][return to the game].
# BLANK (selector 0): keeps BC, HL. The game's own LCD-off routine saves IE, clears its VBlank bit, waits for line $91 (VBlank),
# switches the LCD off, restores IE and runs the VBlank handler once. Here the LCD stays on:
#   - the same wait and the same single run of the VBlank handler (OAM DMA, buffers, palettes of the finished screen);
#   - $D7FA = 1 (BlankStat now waits for HBlank), LYC = $FF (the game's raster interrupt can't match), STAT = mode 2 interrupt
#     only, IE = the game's IE | STAT without VBlank, pending VBlank/STAT requests dropped;
#   - every Color palette black (BG and OBJ), the OBJ caches invalidated (the first VBlank after the reveal rebuilds them).
#   VBlank stays off until the reveal, like the LCD-off period in the original (no VBlank interrupt happens with the LCD off).
# The caller $0A44 (the SGB border routine at $0A3F, which turns the LCD on itself) gets the original LCD off.
BANK1 = """
Entry1:
    ld a,($D7FC)
    cp 8
    jp z,ParseAhead
    cp 9
    jp z,HideOff
    cp 3
    jp z,FlagCore
    cp 4
    jp z,GameTick
    cp 6
    jp z,MenuPart
    cp 1
    jp z,RevealCore
    jp nc,TitleTick
    push bc
    push hl
    ld b,0
    ld hl,8
    add hl,sp
    ld a,(hl)
    cp $44
    jr nz,bc3
    inc b
bc3:
    cp $A4
    jr nz,bc0
    ld b,2
    ld a,($D7F8)
    cp 4
    jr nz,bc0
    xor a
    ld ($D7F8),a
bc0:
    ld a,($D7FA)
    and a
    jr z,bc2
    ld a,b
    cp 2
    jp nz,bcx
    ld a,$40
    ldh ($41),a
    ld a,($D700)
    ldh ($45),a
    xor a
    ld ($D7FA),a
    ldh a,($0F)
    and $FC
    ldh ($0F),a
    ld a,($FF97)
    ldh ($FF),a
bc2:
    ld a,($FFFF)
    ld ($FF97),a
    res 0,a
    ld ($FFFF),a
bc1:
    ld a,($FF44)
    cp $91
    jr nz,bc1
    ld a,b
    and a
    jr z,bm
    ld a,($FF40)
    and $7F
    ld ($FF40),a
    ld a,($FF97)
    ld ($FFFF),a
    call $025E
    jr bcx
bm:
    call $025E
    ld a,1
    ld ($D7FA),a
    ld a,$FF
    ldh ($45),a
    ld a,$20
    ldh ($41),a
    ld a,($FF97)
    or 2
    and $FE
    ldh ($FF),a
    ldh a,($0F)
    and $FC
    ldh ($0F),a
    ld a,$80                    ; the BG palettes only (they follow the game's BGP and are rebuilt); the OBJ palettes are loaded once (ObjPalGalaga, BlankGalaxian) and nothing wipes them
    ldh ($68),a
    xor a
    ld c,$69
    ld b,64
bk1:
    ld (c),a
    dec b
    jr nz,bk1
bcx:
    pop hl
    pop bc
    ret

; FLAG (selector 3): $D7F8 = 1 on the game's title screens (D707 = 1, not the armed menu), 2 on the START screen of a game (D707 = 5), 4 on the Galaxian
; score table (the second page of its start screen: D707 = 7 at the LCD-on call, coming from the title = D7F8 was 1, Galaxian selected = D70C 0), else 0.
; D707 = 1 and armed ($D7F2 = 2: the map-clear routine ran) is the game-select menu (flag 0), EXCEPT coming from the score table (D7F8 = 4): a button there sends
; the game back to the title through $0380, which armed the menu flag; it is the title (flag 1) and the arming is cancelled, or Hook34A would build the menu on it.
; (A soft reset on the score table clears D7F8 first, see bc3: that one is the menu.)
; After that button the game builds the title with D707 = 4 at the LCD-on call (not 1), D7F2 = 2 (armed by $0380), D7F8 still 4:
; D707 = 4 coming from the score table (D7F8 = 4) is the title too (flag 1). Hook34A's D707 = 1 test fails for it, so nothing builds the menu on it.
; Leaving the game ($D7F8 = 3) for a screen that is neither (e.g. after the results, the next player's screen): GameTick stops with D7F8 = 0, so the
; colour rows go back to the game's own colours here (GameRows: the results-only rows 3, 6, 12 = palette 0, 8 and 10 = turquoise...), or the aliens
; drawn on rows 3 and 6 of the next screen would stay red and yellow until the START screen paints everything. Uses A, B, DE, HL (the caller saves them).
FlagCore:
    xor a
    ld ($D880),a
    ld ($D881),a
    ld ($D894),a
    ld ($D89A),a
    dec a
    ld ($D893),a
    call FormClr
    ld a,($D70C)
    and a
    jr nz,fl0
    ld a,($D707)
    cp 9
    jr z,flg
    dec a
    jr nz,fl0
    ld a,($D7F2)
    cp 2
    jr nz,fl0
    ld a,($D7F8)
    dec a
    jr nz,fl0
    ld ($D7F2),a
flg:
    ld b,5
    jr fc2
fl0:
    ld b,0
    ld a,($D707)
    cp 5
    jr nz,fc0
    ld b,2
    jr fc2
fc0:
    cp 7
    jr nz,fc1
    ld a,($D7F8)
    dec a
    jr nz,fc2
    ld a,($D70C)
    and a
    jr nz,fc2
    ld b,4
    jr fc2
fc1:
    cp 4
    jr nz,fc6
    ld a,($D7F8)
    cp 4
    jr nz,fc2
    inc b
    jr fc2
fc6:
    dec a
    jr nz,fc2
    ld a,($D7F2)
    cp 2
    jr nz,fc5
    ld a,($D7F8)
    cp 4
    jr nz,fc2
    xor a
    ld ($D7F2),a
fc5:
    inc b
fc2:
    ld a,($D7F8)
    cp 3
    jr nz,fc3
    ld a,b
    and a
    jr nz,fc3
    ld a,1
    ldh ($4F),a
    call GameRows
    call FormRowsOff
    xor a
    ldh ($4F),a
fc3:
    ld a,b
    ld ($D7F8),a
    ret

; REVEAL (selector 1), after Hook34A built the palettes: only when blank. Uses A only.
; STAT back to the game's $40 (LYC interrupt), LYC = the VBlank handler's $D700, pending VBlank/STAT requests dropped (a pending
; VBlank request would run the handler at once, mid-frame, and its VRAM writes would be lost), IE back to the saved value.
RevealCore:
    ld a,($D7FA)
    and a
    ret z
    ld a,($D7F8)
    cp 5
    jr nz,rv0
    xor a
    ld ($D7F8),a
    call BlankGalaxian
    jr rv1
rv0:
    and a
    call nz,TitleRows
rv1:
    ld a,$40
    ldh ($41),a
    ld a,($D700)
    ldh ($45),a
    xor a
    ld ($D7FA),a
    ldh a,($0F)
    and $FC
    ldh ($0F),a
    ld a,($FF97)
    ldh ($FF),a
    ret

; ---- BlankGalaxian (called by RevealCore while the screen is blank, when FlagCore marked this LCD-on call as a Galaxian GAME build: D7F8 = 5): everything the game
; screens need is painted now, so nothing has to be repaired during the first VBlanks: BG palettes 1 (lavender), 6 (red), 7 (cyan), 2-4 (the aliens'), 5 (the ships') from the game's BGP ($D703), the split
; rows 0, 10, 12, 14 (palette 1 / red), row 8 = 7 (PAUSE), rows 2-7 = the aliens' (AlienRows) and $11 = 5 (the reserve ships and the badges, one palette for both: the selection screen's ship colours, BG palette 5 = BaseShip). FlagCore marks: D70C = 0 and D707 = 9 (two players), or
; D707 = 1, armed ($D7F2 = 2) and coming from the title (D7F8 = 1): the one-player launch, which is NOT the game-select menu (only that one call, D707 = 1,
; D7F2 = 2, D7F8 = 1); the arming is cancelled so the menu's attributes and palettes (the TEXT palette in BG 6, rows 2 / 17) no longer leak into the game. Keeps BC, DE, HL.
BlankGalaxian:
    push bc
    push de
    push hl
    call ObjClrGalaga
@GALAXIANBGLOAD@@OBJLOAD@    ld a,1
    ldh ($4F),a
    ld hl,$9800
    ld a,1
    call SplitRowGalaxian
    ld hl,$9940
    ld a,1
    call SplitRowGalaxian
    ld hl,$9980
    ld a,1
    call SplitRowGalaxian
    ld hl,$99C0
    ld a,1
    call SplitRowGalaxian
    ld hl,$9900
    ld a,7
    ld b,32
    call PrFill
    call AlienRows
    ld hl,$9A20
    ld a,5
    ld b,32
    call PrFill
    xor a
    ldh ($4F),a
    pop hl
    pop de
    pop bc
    ret

; ---- TitleRows (called by RevealCore on the game's start screens, while the screen is still blank, so the writes are
; safe): the attribute map rows 2-7 ($9840-$98FF, VRAM bank 1) = palette 0 around the logo, palette 1 (upper band) and 2 (lower
; band) on its rows, as the menu does (Galaga: rows 3-4 / 5-7, Galaxian: rows 2-4 / 5-6; $D70C = 0 means Galaxian).
; The Galaxian title has no white: rows 8-17 are lavender (palette 2), the namco rows 12-13 magenta (palette 5, as on the score table).
; A title screen also clears the attribute rows 8-17 first ($9900-$9A3F): the game does not call the map-clear routine ($0380) when the Galaxian score table
; goes back to the title, so the table's cells (cyan text, the ships' palettes 1-4, namco) would stay under the title's text (black: those palettes are not
; rewritten for a title screen).
; The palettes 1/2 are black until the first VBlank: the cache $D7F9 is set to BGP xor 1, which differs from every map TitleTick can pick.
; Keeps BC, DE, HL.
TitleRows:
    push bc
    push de
    push hl
    ld a,($D703)
    xor 1
    ld ($D7F9),a
    ld ($D7FB),a
    ld a,1
    ldh ($4F),a
    ld a,($D7F8)
    cp 4
    jr nz,trs
    call PageRows
    jp tr9
trs:
    ld hl,$9800
    ld c,6
    ld a,($D7F8)
    dec a
    jr nz,tra
    ld a,($D70C)
    and a
    jr nz,tra
    ld c,2
tra:
    ld a,c
    ld b,32
    call PrFill
    ld a,($D70C)
    and a
    jr nz,trk
    ld hl,$9800
    ld a,2
    call SplitRowGalaxian
    jr trq
trk:
    ld hl,$9800
    call Row0Paint
trq:
    ld a,($D7F8)
    cp 2
    jr nz,trc
    call GameRows
    call FormDefInit
    jp tr9
trc:
    xor a
    ld c,a
    ld a,($D70C)
    and a
    jr nz,trg
    ld c,2
trg:
    ld a,c
    ld hl,$9900
    ld b,0
    call PrFill
    ld b,64
    call PrFill
    ld a,($D70C)
    and a
    jr nz,trn
    ld hl,$9980
    ld a,5
    ld b,64
    call PrFill
trn:
    ld hl,$9840
    ld a,($D70C)
    and a
    jr nz,tr0
    call TitleRowsGalaxian
    jr tr9
tr0:
    ld de,RowsGalaga
    ld c,3
tr2:
    ld a,(de)
    inc de
    ld b,a
    ld a,(de)
    inc de
    call PrFill
    dec c
    jr nz,tr2
tr9:
    ld a,($D7F8)
    dec a
    jr nz,tr8
    ld a,($D70C)
    and a
    call nz,TitleWhite
tr8:
    xor a
    ldh ($4F),a
    pop hl
    pop de
    pop bc
    ret
; TitleWhite (Galaga's title, VRAM bank 1 selected): the text rows 9, 11, 15 and 16 ($09, $0B, $0F, $10) are off-white (palette 4, every shade), as the arcade's.
; Row 17 ($11, the reserve ships and the badges) keeps palette 0 on Galaga's title (the title's own, whose white is the off-white now). Uses A, B, HL.
TitleWhite:
    ld a,4
    ld hl,$9920
    ld b,32
    call PrFill
    ld hl,$9960
    ld b,32
    call PrFill
    ld hl,$99E0
    ld b,32
    call PrFill
    ld hl,$9A00
    ld b,32
    jp PrFill
; PageRows (Galaxian's score table, VRAM bank 1 selected, screen still blank; the map is clear = palette 0 = lavender here): rows 2-4 red (6), rows 7-15
; cyan (7), then the four ships over them: 2x2 cells at columns 3-4, rows 8-9, 10-11, 12-13, 14-15 = palettes 1-4; rows 16-17 (namco) magenta (5).
; Rows 0 and 6 stay palette 0, which is lavender on this page (TickList writes it). Uses A, B, DE, HL.
PageRows:
    ld hl,$9800
    xor a
    call SplitRowGalaxian
    ld hl,$9840
    ld a,6
    ld b,96
    call PrFill
    ld hl,$98E0
    ld a,7
    ld b,32
    call PrFill
    ld b,0
    call PrFill
    ld hl,$9903
    ld a,1
pr1:
    ld (hl+),a
    ld (hl),a
    ld de,31
    add hl,de
    ld (hl+),a
    ld (hl),a
    add hl,de
    inc a
    cp 5
    jr nz,pr1
    ld hl,$9A00
    ld a,5
    ld b,64
PrFill:
    ld (hl+),a
    dec b
    jr nz,PrFill
    ret
; GameRows (the START screen of a game, VRAM bank 1 selected, screen still blank): every row of RowTable, full width (32 cells).
; PaintRow: A = the palette, HL = the row's first cell; 32 cells, unrolled (fast). Keeps DE.
GameRows:
    ld a,($D70C)
    and a
    jr nz,gr0
    call AlienRows
gr0:
    xor a
    ld ($D885),a
    ld ($D888),a
    ld ($D88B),a
    ld a,7
    ld ($D88A),a
    ld a,7
    ld ($D88C),a
    ld a,$FF
    ld ($D893),a
    ld de,RowTable
gr1:
    ld a,(de)
    inc de
    ld l,a
    ld a,(de)
    inc de
    ld h,a
    or l
    ret z
    ld a,(de)
    inc de
    cp $FF
    jr nz,gr3
    ld a,7
    jr gr2
gr3:
    cp $FE
    jr nz,gr4
    ld a,7
    jr gr2
gr4:
    bit 7,a
    jr z,gr2
    cp $FD
    jr z,gr5
    cp $FB
    jr nz,gr6
gr5:
    ld a,($D70C)
    and a
    ld a,6
    jr nz,gr2
gr6:
    xor a
gr2:
    call PaintRow0
    jr gr1
PaintRow:
@PAINT@    ret
; PaintRow0 (A = the palette, HL = the row's address; the same contract as PaintRow): Galaga's row 0 (HI-SCORE + its score) is two colours, the label red up to
; column 10 ($0A), the score off-white (palette 4) from column 11 ($0B); Galaxian (D70C = 0) keeps its row as it is for now.
PaintRow0:
    push af
    ld a,h
    cp $98
    jr nz,pq1
    ld a,l
    and a
    jr z,pq2
    cp $60
    jr z,pq3
    cp $C0
    jr nz,pq
pq3:
    ld a,($D70C)
    and a
    jr nz,pq
    pop af
    ld a,l
    cp $60
    ld a,3
    jp z,PaintRow
    inc a
    jp PaintRow
pq1:
    cp $99
    jr nz,pq
    ld a,l
    cp $40
    jr z,pq2
    cp $80
    jr z,pq2
    cp $C0
    jr nz,pq
pq2:
    ld a,($D70C)
    and a
    jr nz,pq4
    pop af
    ld a,1
    jr SplitRowGalaxian
pq4:
    pop af
    cp 6
    jp nz,PaintRow
    ld a,h
    cp $99
    jr nz,Row0Paint
    ld a,l
    cp $40
    jr nz,Row1Paint
Row0Paint:
    ld a,6
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld a,4
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ret
; Row1Paint (Galaga's 1UP / 2UP lines, rows 12 and 14): the "1UP" / "2UP" label ends at column 7: columns 0-7 red, from column 8 off-white (the score).
Row1Paint:
    ld a,6
    ld b,8
    call PrFill
    ld a,4
    ld b,24
    jp PrFill
pq:
    pop af
    jp PaintRow
; SplitRowGalaxian (Galaxian's HI-SCORE-style rows, VRAM bank 1 selected; A = the label's palette, HL = the row): columns 0-10 (up to $0A) in palette A, columns 11-31 red (6).
; Galaxian game: rows 0, 10, 12, 14 with palette 1 (pale lavender); the title uses palette 2, the score table palette 0. Uses A, HL.
SplitRowGalaxian:
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld a,6
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ld (hl+),a
    ret
; The colour rows of a game (the arcade's): row 0 hi-score (red), 8 PAUSE / STAGE / PLAYER n / GAME OVER (turquoise; $FF = changes: yellow for
; NUMBER OF HITS), 10 START / READY (turquoise; HI-SCORE on the pause and game over screens: red), $11 the ships and badges (palette 5, the selection screen's ship colours: Galaga and Galaxian alike). Rows with bit 7
; set are the RESULTS screen's only (palette = the low 7 bits there, palette 0 otherwise: the aliens of the formation are background tiles
; on rows 3 and 6 and must keep their own shades): 3 "- RESULTS -" (red), 6 "SHOTS FIRED" (yellow), 12 (white in all shades: the results page draws it in a
; lighter shade, grey on the base palette). $FE = row 10: turquoise (7) in the game, red on the HI-SCORE line (pause, game over), off-white (palette 2) on the results screen.
; Rows 1UP / 2UP (12, 14) stay palette 0 = white in the game. Palettes: 2 off-white (the same colour as 4), 3 yellow, 4 off-white, 5 ships, 6 red, 7 turquoise.
; The first five rows (3, 6, 8, 10, 12: the ones that change with the screen) come first: GameTick repaints them in this order at a change.
RowTable:
    dw $9860
    db $86
    dw $98C0
    db $83
    dw $9900
    db $FF
    dw $9940
    db $FE
    dw $9980
    db $FD
    dw $99C0
    db $FB
    dw $9800
    db 6
    dw $9A20
    db 5
    dw $9920
    db $FC
    dw 0
; TitleRowsGalaxian (Galaxian, --inside): rows 2-7 of the attribute map, 32 bytes each: columns 0-1 palette 0, the panel (columns 2-17)
; palette 3 (rows 2-4) / 4 (rows 5-6) / 0 (row 7), columns 18-31 palette 0, except the TM (row 2, columns 18-19) = palette 1 (gold, black entry 0).
TitleRowsGalaxian:
    ld de,RowPalGalaxian
    ld a,6
    push af
rg1:
    ld a,(de)
    inc de
    ld b,a
    xor a
    ld (hl+),a
    ld (hl+),a
    ld c,16
rg2:
    ld a,b
    ld (hl+),a
    dec c
    jr nz,rg2
    xor a
    ld c,14
rg3:
    ld (hl+),a
    dec c
    jr nz,rg3
    pop af
    dec a
    push af
    jr nz,rg1
    pop af
    ld a,1
    ld ($9852),a
    ld ($9853),a
    ret
RowPalGalaxian:
    db 3,3,3,4,4,0
RowsGalaga:
    db 32,0,64,1,96,2

; TitleTick (selector 2, every VBlank on a start screen and the START screen of a game, from PanVBlank; BC, DE, HL are saved by the VBlank hook):
; builds the screen's list of BG palettes (TickList) from the game's BGP ($D703), so fades work, except that the game's logo blink (BGP cycling
; through $D4/$E4/$F4 in the idle state) is ignored: those values all give $E4. ONE palette per VBlank (the game's VBlank work leaves room for one
; 8-byte palette write only). $D7F9 = the BGP the list is being built for, $D7FB = the next entry. Only while the line is 144-150: a palette written
; when VBlank is nearly over is cut off (its last entry is lost). A change of BGP restarts the list. On the START screen of a game, when the list is
; complete for the steady map $E4 the job is over (D7F8 = 3: PanVBlank now calls GameTick).
; A list entry: dw table, db the palette's register offset, db kind (0 = the map is BGP, 1 = a logo band: dark until the steady map $E4).
TitleTick:
    ldh a,($44)
    sub 144
    cp 7
    ret nc
    ld a,($D703)
    ld b,a
    cp $D4
    jr z,tt0
    cp $F4
    jr nz,tt1
tt0:
    ld b,$E4
tt1:
    ld a,($D7F9)
    cp b
    jr z,tt2
    ld a,b
    ld ($D7F9),a
    xor a
    ld ($D7FB),a
tt2:
    call TickList
    ld a,($D7FB)
    cp c
    jr nc,tt9
    inc a
    ld ($D7FB),a
    dec a
    add a,a
    add a,a
    ld e,a
    ld d,0
    add hl,de
    ld a,(hl+)
    ld e,a
    ld a,(hl+)
    ld d,a
    ld a,(hl+)
    ld c,a
    ld a,(hl)
    ld h,d
    ld l,e
    ld e,c
    and a
    ld a,b
    jr z,tt5
    cp $E4
    ld a,$E4
    jr z,tt5
    ld hl,BaseDark
tt5:
    ld c,$68
    jp Comp
tt9:
    ld a,($D7F8)
    cp 2
    ret nz
    ld a,b
    cp $E4
    ret nz
    ld a,3
    ld ($D7F8),a
    ld a,$FF
    ld ($D7FB),a
    ret
; TickList: HL = the list, C = its length (the START screen has one list per game, ListStartGalaga / ListStartGalaxian: they differ only by the red, palette 6): the Galaxian score table (flag 4): lavender (palette 0), red, cyan, the four ships (1-4), magenta (5); the START screen of a game: ships (5), red (6), yellow (3), turquoise (7), white (4), light grey (2); the Galaxian title
; (--inside): logo bands 3 and 4, the TM (1), red (6, the hi-score row); the Galaga title: logo bands 1 and 2, red (6).
TickList:
    ld a,($D7F8)
    cp 2
    jr nz,tl4
    ld a,($D70C)
    and a
    ld hl,ListStartGalaxian
    ld c,6
    ret z
    ld hl,ListStartGalaga
    ret
tl4:
    cp 4
    ld hl,ListPage
    ld c,8
    ret z
    ld a,($D70C)
    and a
    ld hl,ListGalaxian
    ld c,6
    ret z
    ld hl,ListGalaga
    ld c,4
    ret
ListStartGalaga:
    dw BaseText
    db $A8,0
    dw BaseRed
    db $B0,0
    dw BaseYel
    db $98,0
    dw BaseTurq
    db $B8,0
    dw BaseWht
    db $A0,0
    dw BaseWht
    db $90,0
ListStartGalaxian:
    dw BaseText
    db $A8,0
    dw BaseGRd
    db $B0,0
    dw BaseYel
    db $98,0
    dw BaseTurq
    db $B8,0
    dw BaseWht
    db $A0,0
    dw BaseWht
    db $90,0
ListPage:
    dw BaseLav
    db $80,0
    dw BaseGRd
    db $B0,0
    dw BaseCyn
    db $B8,0
    dw BaseShA
    db $88,0
    dw BaseShB
    db $90,0
    dw BaseShC
    db $98,0
    dw BaseShD
    db $A0,0
    dw BaseMag
    db $A8,0
ListGalaga:
    dw BaseLogoGalaga2
    db $88,0
    dw BaseLogoGalaga1
    db $90,0
    dw BaseRed
    db $B0,0
    dw BaseWht
    db $A0,0
ListGalaxian:
    dw BaseLogoGalaxianU
    db $98,1
    dw BaseLogoGalaxianL
    db $A0,1
    dw BaseLogoGalaga2
    db $88,0
    dw BaseGRd
    db $B0,0
    dw BaseLav
    db $90,0
    dw BaseMag
    db $A8,0
; AlienRows (VRAM bank 1 selected): the formation's rows, the aliens being background tiles (convoy 50 = row 2, 40 = row 3, 30 = rows 4-6): row 2 = palette 2
; (the red alien SHB), row 3 = 3 (purple SHC), rows 4-6 = 4 (teal SHD), row 7 = 0. Uses A, B, HL.
AlienRows:
    ld hl,$9840
    ld a,2
    ld b,32
    call PrFill
    ld a,3
    ld b,32
    call PrFill
    ld a,4
    ld b,96
    call PrFill
    xor a
    ld b,32
    jp PrFill
; MenuPart (selector 6): what the LCD-on hook does on a Color after TitleFlag:
; the menu's attribute map and palettes (D707 = 1 and armed), or the end of the menu (D7F2 = 1), then the top palettes from BGP. Called through CallB1 from Hook34A
; (BC, DE, HL saved there); bank 0's Fill, Zero, BuildTop, BuildBot and BuildFixed are called directly.
MenuPart:
    ld a,($D707)
    cp 1
    jr nz,mx
    ld a,($D7F2)
    cp 2
    jr nz,mx
    dec a
    ld ($D7F2),a
    xor a
    ld ($D7F0),a
    ld a,1
    ldh ($4F),a
    ld a,6
    call Fill
    ld hl,$9800
    ld de,AttrRows
    ld c,18
ma1:
    ld a,(de)
    inc de
    ld b,20
    call PrFill
    ld a,l
    add a,12
    ld l,a
    jr nc,ma3
    inc h
ma3:
    dec c
    jr nz,ma1
    ld a,5
    ld ($9861),a
    ld ($9872),a
    ld ($9940),a
    ld ($9953),a
    xor a
    ldh ($4F),a
    ldh a,($47)
    call BuildBot
    xor a
    call BuildFixed
    jr mq
mx:
    ld a,($D7F2)
    cp 1
    jr nz,my
    ld a,1
    ldh ($4F),a
    call Zero
    xor a
    ldh ($4F),a
my:
    xor a
    ld ($D7F2),a
mq:
    ldh a,($47)
    call BuildTop
    ret
AttrRows:
    db 1,1,1,2,2,2,2,3,3,3,4,4,6,6,6,6,6,6
; ObjPalGalaga (Galaga game, called by GameTick right after its line gate (144-152, which is also the palette window), every VBlank): keeps OBJ palettes 2 (bee), 3 (butterfly, fighter, missile), 4 / 5 (Boss healthy / hit), 6 (scorpion), 7 (beam) loaded and Galaga's sprite table in RAM filled (OBJ_LOADED, 128 bytes
; = GalagaObjTable below). Each palette is read back (colour 3, low byte) and written when it differs (GALAGA_OBJ_SET in the patcher); only when all are right the table
; is filled (one test: its entry for tile $20, the first bee tile, is not 0), so the sprites are never coloured before their palettes exist. A Galaxian game start clears the table (BlankGalaxian). Uses A, C, E, HL, B.
ObjPalGalaga:
    ld a,($D70C)
    and a
    ret z
@GALAGABGPAL@@GALAGAOBJPAL@    ret
; ObjFillGalaga: fills the sprite table once (palettes 1-6 are right).
ObjFillGalaga:
    ld a,1
    ld (@OBJLOADED@),a
    ret
; ObjClrGalaga: Galaga's OBJ palettes count as not loaded again (a Galaxian game is starting and loads its own; the next Galaga screen loads Galaga's again). Uses A, B, HL.
ObjClrGalaga:
    xor a
    ld (@OBJLOADED@),a
    ld ($D7F5),a                ; the OBJ load of ObjPalGalaga starts again
    ret
; Galaxian's OBJ palettes are loaded by BlankGalaxian while the screen is blank at a game start; nothing writes OBJ colour RAM afterwards.
; GameTick (selector 4, every VBlank once D7F8 = 3, the game itself). Galaga: TextSrc (the colours of the game's texts and the rows, from the queue; see there). Galaxian: nothing:
; BlankGalaxian painted every colour while the screen was blank at the game start, and a Galaxian game screen never has D7F8 = 3.
GameTick:
    ld a,($D70C)
    and a
    ret z
    jp TextSrc
"""






# ---- TextSrc and ParseAhead: the colours of Galaga's texts and rows (bank 1).
TEXTSRC = """
; The game writes every text and number of a screen into the tile map through ONE queue ($C100: entries of dest high, dest low, count, tiles; the VBlank handler's $02CB copies it to VRAM).
; The colour is decided when the text is queued, not by looking at the screen afterwards:
;  - the rows have their own colours from the START screen on (GameRows paints RowTable once; the attribute cells stay until something writes them);
;  - only what differs from its row is coloured: Exc3..Exc10 (dest low byte -> palette, per row; bit 7 = split: columns 0-10 the palette, from column 11 off-white);
;    a value next to a label (an entry starting at column 14 or more of rows 6, 8, 10) is not coloured; the digits of the "... PTS" line (row 10, columns 5-13) take the palette of row 8 (BONUS turquoise, SPECIAL BONUS yellow);
;  - every other entry on rows 3, 6, 8, 9, 10 (a text in the row's own colour, blank tiles that clear the row, the formation's aliens, which are background tiles on rows 3 and 6) writes the row's own palette over its cells;
;  - the other rows (the score lines 12 / 14, row 0, the ships) are never touched;
;  - a write that would give the row the colour it has already (staged copy of the row colours) makes no job.
; ParseAhead (main loop, before the wait for the VBlank, via PostMore selector 8) reads the queue while it is still complete, decides the jobs with ParseCore and leaves them in a staging area
; (jobs at $D8D0, $D894 = their size in bytes, staged row colours $D8B5-$D8BC). QStub counts the VBlanks in $D892 (0-$7F); ParseAhead writes the number it started in to $D893 as its last act.
; TextSrc, called from GameTick (selector 4: every VBlank while a Galaga game runs, D7F8 = 3) AFTER the game's own copy, adopts the staged jobs if $D893 = $D892 - 1 ($FF = nothing staged);
; otherwise (a frame that ended late) it reads the queue itself with ParseCore from $D7FD (QStub saved the queue's first byte there; the copy zeroes it).
; The jobs go into the waiting list ring ($D800, $D880 head, $D881 tail), the staged row colours become the real ones ($D882 + row: 3, 6, 8, 9, 10), and PaintQ paints in the same VBlank:
; the text and its colour appear together. VRAM bank 1 for the whole walk; ObjPalGalaga runs after the paint, only while the line is 144-151.
TextSrc:
    call TextSrc0
    ldh a,($44)
    sub 144
    cp 8
    jr nc,ts1
    call ObjPalGalaga
ts1:
    jp StageEnd
TextSrc0:
    call PaintQ
    ld a,($D893)
    ld b,a
    ld a,($D892)
    dec a
    and $7F
    cp b
    jr z,xad
    ld a,($D894)
    and a
    call nz,FormClr
    ld a,($D7FD)
    and a
    ret z
    ld hl,$C100
    ld (hl),a
    xor a
    ld ($D7FD),a
    ld ($D8A3),a
    call ParseCore
    xor a
    ld ($C100),a
xad:
    xor a
    ld ($D898),a
    ld a,($D894)
    and a
    jp z,xae
    ld a,($D880)
    ld b,a
    ld a,($D881)
    cp b
    jr nz,xaa
    ld a,1
    ldh ($4F),a
xd1:
    ld a,($D898)
    ld hl,$D894
    cp (hl)
    jr z,xdx
    add a,$D0
    ld l,a
    ld h,$D8
    ld a,(hl+)
    ld d,a
    ld a,(hl+)
    ld e,a
    inc hl
    ld c,(hl)
    call PaintJob
    jr c,xdr
    ld a,($D898)
    add a,$D2
    ld l,a
    ld h,$D8
    ld l,(hl)
    ld h,$D8
    ld (hl),c
    ld a,($D898)
    add a,4
    ld ($D898),a
    jr xd1
xdr:
    xor a
    ldh ($4F),a
    jr xaa
xdx:
    xor a
    ldh ($4F),a
    jp xae
xaa:
    ld a,($D898)
    add a,$D0
    ld e,a
    ld d,$D8
    ld a,($D894)
    ld hl,$D898
    sub (hl)
    ld c,a
    jp z,xae
xa1:
    ld a,($D881)
    add a,4
    and $7F
    ld b,a
    ld a,($D880)
    cp b
    jr z,xaf
    ld a,($D881)
    ld l,a
    ld h,$D8
    ld a,(de)
    inc de
    ld (hl+),a
    ld a,(de)
    inc de
    ld (hl+),a
    ld a,(de)
    inc de
    ld (hl+),a
    ld a,(de)
    inc de
    ld (hl-),a
    ld l,(hl)
    ld h,$D8
    ld (hl),a
    ld a,b
    ld ($D881),a
xa2:
    ld a,c
    sub 4
    ld c,a
    jr nz,xa1
xae:
    ld a,$FF
    ld ($D893),a
    ld ($DBF2),a
    xor a
    ld ($D8A3),a
    jp PaintQ
; xaf: the waiting list is full: the job is dropped (its row cache entry is invalidated), and the rows of the formation become unknown: the game's next write of them paints them
xaf:
    inc de
    inc de
    ld a,(de)
    inc de
    ld l,a
    ld h,$D8
    ld (hl),$FF
    inc de
    call FormClr
    jr xa2
; HideOff (both games, before the wait for the VBlank: Galaga calls it from ParseAhead, Galaxian only while an OBP is $00; selector 9): a Color ignores OBP0/OBP1, so a sprite the game blanks with OBP = $00 (the captured fighter left in the list at game over) stayed
; visible. Same rule as a DMG: an entry of the OAM buffer ($C000, 40 entries) whose attribute selects (bit 4: OBP1, else OBP0) a palette that is $00 (the game's copies $D705 / $D704) gets Y = 0 (off screen).
; Nothing is scanned while both are not $00. Uses A, B, C, D, HL.
HideOff:
    ld a,($D704)
    ld b,a
    ld a,($D705)
    ld c,a
    and a
    jr z,hd0
    ld a,b
    and a
    ret nz
hd0:
    ld hl,$C003
    ld d,40
hd1:
    bit 4,(hl)
    ld a,b
    jr z,hd2
    ld a,c
hd2:
    and a
    jr nz,hd3
    dec hl
    dec hl
    dec hl
    ld (hl),a
    inc hl
    inc hl
    inc hl
hd3:
    inc hl
    inc hl
    inc hl
    inc hl
    dec d
    jr nz,hd1
    ret
; ParseAhead (selector 8; main loop, called by PostMore right before the wait for the VBlank, in a Galaga game on a Color only (PostMore decides); interrupts are on). Nothing is staged ($D893 = $FF) until the
; very last instruction: the number of the VBlank it started in ($D895) becomes the token.
ParseAhead:
    call HideOff
    ld a,($D7F8)
    cp 3
    jr z,pa0
    xor a
    ld ($D89A),a
    ret
pa0:
    ld a,$FF
    ld ($D893),a
    xor a
    ld ($D8A3),a
    ld a,($D89A)
    ld b,a
    ld a,($C100)
    and a
    jr nz,pa1
    inc b
    dec b
    ret z
pa1:
    ld a,($D892)
    ld ($D895),a
    ldh a,($40)
    add a,a
    jp nc,pa5
    ldh a,($44)
    cp @PALY@
    jp nc,pa5
    ldh a,($96)
    and a
    jp nz,pa5
    ld a,1
    ld ($D8A3),a
    inc b
    dec b
    jr z,pap
    ld hl,$C100
    call QEnd
    ld a,h
    cp $C1
    jp nz,pa5
    ld a,l
    ld ($D8A5),a
    ld hl,$D89A
    add a,(hl)
    jp c,pdf
    cp 250
    jp nc,pdf
    ld e,a
    ld d,$C1
    ld a,($D8A5)
    ld l,a
    ld h,$C1
    inc a
    ld b,a
pm1:
    ld a,(hl-)
    ld (de),a
    dec de
    dec b
    jr nz,pm1
    ld hl,$DA00
    ld de,$C100
    ld a,($D89A)
    ld b,a
    call CopyN
    xor a
    ld ($D89A),a
pap:
    ld hl,$C100
    call ParseCore
    ld a,($D899)
    and a
    jr z,pa6
    ld a,($D8A0)
    ld l,a
    ld a,($D8A1)
    ld h,a
    push hl
    call QTail
    pop de
    jr c,pab
    ld a,l
    sub e
    ld b,a
    ld ($D89A),a
    ld h,d
    ld l,e
    push hl
    ld de,$DA00
    call CopyN
    pop hl
    xor a
    ld (hl),a
    jr pa6
; pab: the cut found by the first pass cannot be held (a non-tile entry in the tail): the whole queue goes to the game in this VBlank. The parse CONTINUES from the cut ($D8A0/1) with the formation on
; and the cut off ($D8A3 = 2): the model changes and the jobs of the first pass stay, nothing is wiped (restarting with the formation off would lose them and leave the rows unpainted). A batch that does not fit ($D896) is dropped at pa6: its rows keep the colours they have until the game rewrites them.
pab:
    ld a,($D8A0)
    ld l,a
    ld a,($D8A1)
    ld h,a
    xor a
    ld ($D899),a
    ld a,2
    ld ($D8A3),a
    call xs1
    jr pa6
pa5:
    ld hl,$C100
    call ParseCore
pa6:
    ld a,($D896)
    and a
    ret nz
    ld a,($D895)
    ld ($D893),a
    ret
; pdf: the held text and the new queue do not fit together in page $C1 (the game's queue can end in stale non-tile entries that take 200 bytes). The new tile-map entries T
; (the queue up to its first non-tile entry) join the END of the hold, so nothing overtakes what is held; the rest R (non-tile entries and the terminator) moves down to $C100 and goes
; to the game as it is. T is shown by the next frames, in order.
pdf:
    ld hl,$C100
    call QT
    jp c,pa5
    ld a,l
    ld ($D8A5),a
    ld hl,$D89A
    add a,(hl)
    jp c,pa5
    cp 250
    jp nc,pa5
    ld hl,$C100
    ld a,($D8A5)
    ld l,a
    call QEnd
    ld a,h
    cp $C1
    jp nz,pa5
    ld a,($D8A5)
    ld c,a
    ld a,l
    sub c
    inc a
    ld ($D8A6),a
    ld a,($D89A)
    ld e,a
    ld d,$DA
    ld hl,$C100
    ld a,($D8A5)
    ld b,a
    call CopyN
    ld a,($D8A5)
    ld hl,$D89A
    add a,(hl)
    ld (hl),a
    ld hl,$C100
    ld a,($D8A5)
    ld l,a
    ld de,$C100
    ld a,($D8A6)
    ld b,a
    call CopyN
    jp pap
; QT: HL = the first entry of a queue; returns HL = the end of its tile-map entries ($98xx-$9Bxx): the first entry that is not one, or the terminator. Carry set = the list leaves page $C1.
QT:
    ld a,(hl)
    and a
    ret z
    cp $98
    jr c,qtd
    cp $9C
    jr nc,qtd
    inc hl
    inc hl
    ld a,(hl+)
    ld c,a
    ld b,0
    add hl,bc
    ld a,h
    cp $C1
    jr z,QT
    scf
    ret
qtd:
    and a
    ret
; QTail: like QEnd for the entries that would be held back, but they must all be writes into the tile map ($98xx-$9Bxx) and the list must stay inside page $C1; carry set = not so (the
; queue is then left whole, as the game made it).
QTail:
    ld a,(hl)
    and a
    ret z
    cp $98
    jr c,qtb
    cp $9C
    jr nc,qtb
    inc hl
    inc hl
    ld a,(hl+)
    ld c,a
    ld b,0
    add hl,bc
    ld a,h
    cp $C1
    jr z,QTail
qtb:
    scf
    ret
; QEnd: HL = the first entry of a queue; returns HL = the byte that ends it (an entry whose first byte is 0). Uses A, BC.
QEnd:
    ld a,(hl)
    and a
    ret z
    inc hl
    inc hl
    ld a,(hl+)
    ld c,a
    ld b,0
    add hl,bc
    jr QEnd
; CopyN: HL = source, DE = destination, B = number of bytes (0 = nothing). Uses A, B, HL, DE.
CopyN:
    ld a,b
    and a
    ret z
cn1:
    ld a,(hl+)
    ld (de),a
    inc de
    dec b
    jr nz,cn1
    ret
; ParseCore: HL = the first entry of the queue (a valid first byte). Stages the colour jobs: $D894 = their size in bytes (4 per job, at most 12 jobs), $D8D0 = the jobs (dest high, dest low & $E0,
; the real colour byte's low address, kind), $D896 = 1 if there were more jobs than room (not complete). Starts from a copy of the row colours ($D885-$D88C -> $D8B5-$D8BC), uses A, B, C, D, E, HL.
ParseCore:
    push hl
    ld a,@CUTFIXED@
    ld ($D8A2),a
    xor a
    ld ($D899),a
    ld hl,$D885
    ld de,$D8B5
    ld b,8
xs0:
    ld a,(hl+)
    ld (de),a
    inc de
    dec b
    jr nz,xs0
    xor a
    ld ($D894),a
    ld ($D896),a
    pop hl
xs1:
    ld a,(hl+)
    and a
    ret z
    ld d,a
    ld a,(hl+)
    ld e,a
    ld a,(hl+)
    and a
    ret z
    ld b,a
    ld a,($D8A3)
    and a
    jr z,xcn
    dec a
    jr nz,xcn
    ld a,b
    add a,a
    jr c,xct
    add a,@CUTENTRY@
    jr c,xct
    ld c,a
    ld a,($D8A2)
    cp @CUTFIXED@
    jr z,xcf
    add a,c
    jr c,xct
    cp @CUTBUDGET1@
    jr nc,xct
    ld ($D8A2),a
    jr xcn
xcf:
    add a,c
    ld ($D8A2),a
    jr xcn
xct:
    dec hl
    dec hl
    dec hl
    ld a,l
    ld ($D8A0),a
    ld a,h
    ld ($D8A1),a
    ld a,1
    ld ($D899),a
    ret
xcn:
    ld a,(hl)
    ld c,b
    ld b,0
    add hl,bc
    push hl
    ld b,c
    ld c,a
    ld a,d
    cp $98
    jp c,xsn
    cp $9A
    jp z,xbd
    jp nc,xsn
    ld a,d
    cp $98
    jr nz,xnf
    ld a,c
    cp $A0
    jr nc,xnf
    ld a,e
    and $1F
    add a,b
    cp 33
    jr nc,xnf
    ld a,e
    sub $20
    cp $C0
    jp c,xfm
xnf:
    ld a,e
    swap a
    and 15
    srl a
    bit 0,d
    jr z,xsr
    or 8
xsr:
    cp 8
    jr z,xsr8
    cp 10
    jr z,xsr10
    cp 3
    jr z,xsr3
    cp 6
    jr z,xsr6
    cp 9
    jp nz,xsn
    ld hl,Exc9
    xor a
    jr xsrk
xsr3:
    ld hl,Exc3
    ld a,5
    jr xsrk
xsr6:
    ld hl,Exc6
    ld a,$41
    jr xsrk
xsr8:
    ld hl,Exc8
    ld a,$47
    jr xsrk
xsr10:
    ld hl,Exc10
    ld a,$C7
xsrk:
    push af
    ld a,c
    cp $A1
    jr c,xs5
xs3:
    ld a,(hl+)
    cp $FF
    jr z,xs5
    cp e
    jr nz,xs4
    ld a,(hl)
    inc sp
    inc sp
    jr xsa
xs4:
    inc hl
    jr xs3
xs5:
    pop af
    ld h,a
    bit 6,a
    jr z,xs8
    ld a,e
    and $1F
    cp 14
    jr c,xs6
    jp xsn
xs6:
    bit 7,h
    jr z,xs8
    ld a,c
    sub $A0
    cp $1A
    jr nc,xs8
    ld a,e
    and $1F
    sub 5
    cp 9
    jr nc,xs8
    ld a,($D8BA)
    jr xsa
xs8:
    ld a,h
    and 7
xsa:
    ld c,a
    ld a,e
    swap a
    and 15
    srl a
    bit 0,d
    jr z,xsb
    or 8
xsb:
    add a,$82
    ld b,a
    add a,$30
    ld l,a
    ld h,$D8
    ld a,(hl)
    cp c
    jp z,xsn
    ld a,($D894)
    cp 48
    jr c,xsk
    ld a,1
    ld ($D896),a
    jp xsn
xsk:
    ld (hl),c
    bit 4,c
    jr nz,xsq
    ld a,d
    cp $98
    jr nz,xsq
    ld a,e
    swap a
    and 15
    srl a
    add a,$E0
    ld l,a
    ld h,$DB
    ld (hl),1
xsq:
    ld a,($D8A2)
    add a,@CUTJOB@
    jr nc,xsj
    ld a,$FF
xsj:
    ld ($D8A2),a
    ld a,($D894)
    ld l,a
    add a,4
    ld ($D894),a
    ld a,l
    add a,$D0
    ld l,a
    ld h,$D8
    ld a,d
    ld (hl+),a
    ld a,e
    and $E0
    ld (hl+),a
    ld a,b
    ld (hl+),a
    ld (hl),c
xsn:
    pop hl
    jp xs1
; xfm: a formation entry (cells of a row 1-6, the first tile not text), parsed ahead in the main loop ($D8A3 = 1; in the VBlank fallback it waits: the game rewrites every row every few frames and the model is
; compared, so nothing is lost): the attribute of every cell from its tile id (the compare chain below) goes into the MODEL of the row's 32 attributes ($DB00 + the dest low byte); a text job of the row sets the row's flag ($DBE0 + row):
; the model is then zeroed first (the row is "palette 0 + the aliens" again) and the job is made. Any change -> the job $10 of the row: PaintJob copies the whole model row into the map with one general HDMA.
; B = count, DE = dest, the stack top = the end of the entry. The staging area full: nothing is remembered and the entry waits ($D896) like the others.
xfm:
    ld a,($D8A3)
    and a
    jp z,xsn
    ld a,($D894)
    cp 48
    jr c,xf5
    ld a,1
    ld ($D896),a
    jp xsn
xf5:
    ld a,e
    swap a
    and 15
    srl a
    add a,$E0
    ld l,a
    ld h,$DB
    ld c,0
    ld a,(hl)
    and a
    jr z,xf6
    xor a
    ld (hl),a
    ld c,1
    ld a,e
    and $E0
    ld l,a
    push bc
    ld b,32
    call RowDef
xfz:
    ld (hl+),a
    dec b
    jr nz,xfz
    pop bc
xf6:
    pop hl
    push hl
    ld a,l
    sub b
    ld l,a
    jr nc,xf0
    dec h
xf0:
    push de
    push bc
    ld a,c
    and a
    jr z,xf8
    set 7,b
xf8:
    ld d,$DB
xf1:
    ld a,(hl+)
    and a
    jr nz,xf9
    call RowDef
    jr xf2
xf9:
    cp $60
    jr c,xg3
    xor a
    jr xf2
xg3:
    cp $50
    jr c,xg4
    ld a,1
    jr xf2
xg4:
    cp $40
    jr c,xg5
    ld a,5
    jr xf2
xg5:
    push af
    and 7
    cp 6
    jr nz,xg6
    pop af
    ld a,2
    jr xf2
xg6:
    pop af
    cp $20
    ld a,3
    jr c,xf2
    ld a,2
xf2:
    ld c,a
    ld a,(de)
    cp c
    jr z,xg9
    ld a,c
    ld (de),a
    set 7,b
xg9:
    inc e
    ld a,b
    dec a
    ld b,a
    and $7F
    jr nz,xf1
    bit 7,b
    pop bc
    pop de
    jp z,xsn
    ld a,e
    swap a
    and 15
    srl a
    add a,$B2
    ld l,a
    ld h,$D8
    ld (hl),$FF
    ld a,$10
    jp xsa
; StageEnd: runs at the very end of the VBlank handler, after PaintQ AND ObjPalGalaga (xae sets $DBF2: the batch was adopted; the staging area is emptied here, not before the paints).
StageEnd:
    ld a,($DBF2)
    and a
    ret z
    xor a
    ld ($D894),a
    ld ($DBF2),a
    ret
; xbd: an entry for the map row 17 (the reserve ships and the badges: $9A20-$9A3F) of a Galaga game: every tile of it that lies in the badge cells (columns 9-19: dest low $29-$33; the game draws the badges right to left, at most 11 of them) gets a job of the kind $20 + its attribute (BadgeAttr: the badge's
; palette and tile bank, palette 5 for every other tile); PaintJob writes that one attribute byte. B = count, DE = dest, the stack top = the end of the entry; the cache pointer of the job ($D89F) is a byte nothing reads.
; The staging area full: the rest of the entry waits ($D896) like the others.
xbd:
    ld a,($D70C)
    and a
    jp z,xsn
    pop hl
    push hl
    ld a,l
    sub b
    ld l,a
    jr nc,xb1
    dec h
xb1:
    ld a,e
    cp $29
    jr c,xb4
    cp $34
    jr nc,xb4
    ld a,($D894)
    cp 48
    jr nc,xb9
    ld a,($D8A2)
    add a,@CUTJOB@
    jr nc,xbj
    ld a,$FF
xbj:
    ld ($D8A2),a
    push bc
    push hl
    ld a,(hl)
    call BadgeAttr
    or $20
    ld c,a
    ld a,($D894)
    ld b,a
    add a,4
    ld ($D894),a
    ld a,b
    add a,$D0
    ld l,a
    ld h,$D8
    ld a,d
    ld (hl+),a
    ld a,e
    ld (hl+),a
    ld a,$9F
    ld (hl+),a
    ld (hl),c
    pop hl
    pop bc
xb4:
    inc hl
    inc e
    dec b
    jr nz,xb1
    jp xsn
xb9:
    ld a,1
    ld ($D896),a
    jp xsn
; BadgeAttr: A = a tile id of the map row 17 -> A = its attribute: the badges $79-$7C have their palette (and for $7A-$7C the tile copy in VRAM bank 1: attribute bit 3), every other tile the row's palette 5. Keeps BC, DE, HL.
BadgeAttr:
    sub $79
    cp 4
    jr c,ba1
    ld a,5
    ret
ba1:
    push hl
    ld hl,BadgeTab
    add a,l
    ld l,a
    jr nc,ba2
    inc h
ba2:
    ld a,(hl)
    pop hl
    ret
BadgeTab:
    db 4,$0F,$0E,$0F
; pjc (a job of the kind $20 + attribute, called by PaintJob with HL = DE = the cell, VRAM bank 1 selected): the cell's attribute byte.
pjc:
    ld a,c
    and $0F
    ld (hl),a
    and a
    ret
; BadgeCopy (the START screen of a Galaga game, VRAM bank 1 selected, screen blank): the three badge tiles with their shades moved go into bank 1 at the ids $7A-$7C ($97A0);  the ten blob tiles with shade 3 turned into shade 2 at the ids $90-$99 ($8900).
BadgeCopy:
    ld hl,BadgeTiles
    ld de,$97A0
    ld b,48
    call CopyN
    ld hl,BlobTiles
    ld de,$8900
    ld b,160
    call CopyN
    ld hl,Pop800Tiles
    ld de,$8160
    ld b,32
    call CopyN
    ld de,$83E0
    ld b,32
    call CopyN
    ld hl,MissileTiles
    ld de,$89A0
    ld b,32
    jp CopyN
BadgeTiles:
@BADGETILES@
BombTiles:
@BOMBTILES@
BlobTiles:
@BLOBTILES@
Pop800Tiles:
@POP800TILES@
MissileTiles:
@MISSILETILES@
; RowDef: E = a cell address (its high 3 bits are the map row) -> A = the default palette of that row of the formation: rows 1-2 the Boss's (3), rows 3-4 the butterfly's (5),
; rows 5-6 the bee's (1). Those rows hold only those tiles (and blanks). A blank cell has this palette, so an alien that arrives before its colour job is painted is right already.
; Uses only A and the flags.
RowDef:
    ld a,e
    and $E0
    cp $60
    jr nc,rd1
    ld a,3
    ret
rd1:
    cp $A0
    jr nc,rd2
    ld a,5
    ret
rd2:
    ld a,1
    ret
; FormDefInit (the START screen of a game, VRAM bank 1 selected, screen blank; Galaga only): rows 1-6 of the attribute map get the row's default palette, the model of the formation
; ($DB20-$DBDF) the same, and no row is unknown.
FormDefInit:
    ld a,($D70C)
    and a
    ret z
    call BadgeCopy
    ld hl,$9820
    ld a,3
    call PaintRow
    ld hl,$9840
    ld a,3
    call PaintRow
    ld hl,$9860
    ld a,5
    call PaintRow
    ld hl,$9880
    ld a,5
    call PaintRow
    ld hl,$98A0
    ld a,1
    call PaintRow
    ld hl,$98C0
    ld a,1
    call PaintRow
    ld hl,$DB20
    ld c,6
fi1:
    ld e,l
    call RowDef
    ld b,32
    call PrFill
    dec c
    jr nz,fi1
    ld a,5
    ld ($D885),a
    ld a,1
    ld ($D888),a
    ld hl,$DBE1
    ld b,6
    xor a
    jp PrFill
; FormRowsOff (leaving the game, VRAM bank 1 selected): rows 1, 2, 4 and 5 (rows 3 and 6 are RowTable's) go back to the game's own palette 0.
FormRowsOff:
    ld a,($D70C)
    and a
    ret z
    xor a
    ld hl,$9820
    call PaintRow
    xor a
    ld hl,$9840
    call PaintRow
    xor a
    ld hl,$9880
    call PaintRow
    xor a
    ld hl,$98A0
    jp PaintRow
; FormClr: the model of every row 1-6 is unknown (flag set): the first formation entry of a row rebuilds it and paints it
FormClr:
    ld hl,$DBE1
    ld b,6
    ld a,1
    jp PrFill
; PaintQ: paints the waiting list ($D880 = head, $D881 = tail, entries of 4 bytes at $D800: dest high, dest low, unused, kind; kind = a palette 0-7, bit 7 = split
; (columns 0-10 the palette, then off-white)). One run at a time, only while VRAM is open: LY 144-152 (a run takes under half a line, so even one started on 152 ends before the
; end of VBlank). NO run is started later: a read of LY cannot see line 153 (it reads 0 there on the hardware), and a "second run while STAT says VBlank" can start
; at the very end of line 153 and run into line 0, where the PPU blocks VRAM: the paint is lost (on an emulator the row stays unpainted or the paint lands in the wrong place). The paint that does not fit waits for the next VBlank.
PaintQ:
    ld a,($D881)
    ld b,a
    ld a,($D880)
    cp b
    ret z
    ld a,1
    ldh ($4F),a
pn1:
    ld a,($D881)
    ld b,a
    ld a,($D880)
    cp b
    jr z,pnx
    ld l,a
    ld h,$D8
    ld a,(hl+)
    ld d,a
    ld a,(hl+)
    ld e,a
    inc hl
    ld c,(hl)
    call PaintJob
    jr c,pnx
    ld a,($D880)
    add a,4
    and $7F
    ld ($D880),a
    jr pn1
pnx:
    xor a
    ldh ($4F),a
    ret
; PaintJob (VRAM bank 1 selected by the caller): D E = the row's first cell, C = the kind. Paints it when VRAM is open and returns with the carry clear; carry set = the gate
; is closed, nothing painted. Keeps C, D, E. Used by PaintQ (the waiting list) and by TextSrc (the jobs of the frame, straight from the staging area).
PaintJob:
    ldh a,($40)
    add a,a
    jr nc,pj2
    ldh a,($44)
    sub 144
    cp 9
    jr nc,pjx
pj2:
    ld h,d
    ld l,e
    ld a,c
    bit 4,c
    jr nz,pjf
    bit 5,c
    jp nz,pjc
    bit 7,c
    jr nz,pjs
    call PaintRow20
    and a
    ret
pjs:
    and 7
    ld b,11
pjs1:
    ld (hl+),a
    dec b
    jr nz,pjs1
    ld a,4
    ld b,9
pjs2:
    ld (hl+),a
    dec b
    jr nz,pjs2
    and a
    ret
pjx:
    scf
    ret
; pjf: the formation row: its 32 model attributes ($DB00 + the row start) into the map (VRAM bank 1, selected by the caller) with ONE general HDMA: 2 blocks of 16 bytes, the CPU waits 16 machine cycles.
pjf:
    ld a,$DB
    ldh ($51),a
    ld a,e
    and $E0
    ldh ($52),a
    ldh ($54),a
    ld a,d
    ldh ($53),a
    ld a,1
    ldh ($55),a
    and a
    ret
; The exceptions of the rows (dest low byte, palette; bit 7 = split), $FF ends a row's list. Row 3: "- RESULTS -" and "PERFECT !" red; row 6: SHOTS FIRED yellow,
; the Challenging Stage's NUMBER OF HITS turquoise; row 8: NUMBER OF HITS (results) and SPECIAL BONUS yellow; row 9: FIGHTER CAPTURED red; row 10: HIT-MISS RATE and
; "%" off-white (palette 2: the same off-white as the scores), the HI-SCORE line (pause, game over) red | off-white.
Exc3:
    db $65,6,$66,6,$FF
Exc6:
    db $C0,3,$C1,7,$FF
Exc8:
    db $00,3,$03,3,$FF
Exc9:
    db $22,6,$FF
Exc10:
    db $40,4,$42,$86,$53,4,$FF
"""

def bank1_text(pad):
    text = BANK1 + TEXTSRC
    text = text.replace("@GALAXIANBGLOAD@", galaxian_bg_load_text()).replace("@OBJLOAD@", obj_load_text()).replace("@GALAGABGPAL@", galaga_bg_pal_text()).replace("@GALAGAOBJPAL@", galaga_obj_pal_text()).replace("@OBJLOADED@", "$%04X" % OBJ_LOADED)
    assert len(BOMB_BYTES) == 32 and len(BADGE_BYTES) == 48 and len(BLOB_BYTES) == 160 and len(POP800_BYTES) == 64 and len(PMISSILE_BYTES) == 32, "badge_tiles(), blob_tiles() and pop800_tiles() have not been run"
    text = text.replace("@PALY@", str(PA_LY)).replace("@BOMBTILES@", "\n".join("    db " + ",".join("$%02X" % b for b in BOMB_BYTES[i:i + 16]) for i in range(0, 32, 16))).replace("@BADGETILES@", "\n".join("    db " + ",".join("$%02X" % b for b in BADGE_BYTES[i:i + 16]) for i in range(0, 48, 16))).replace("@BLOBTILES@", "\n".join("    db " + ",".join("$%02X" % b for b in BLOB_BYTES[i:i + 16]) for i in range(0, 160, 16))).replace("@POP800TILES@", "\n".join("    db " + ",".join("$%02X" % b for b in POP800_BYTES[i:i + 16]) for i in range(0, 64, 16)))
    text = text.replace("@MISSILETILES@", "\n".join("    db " + ",".join("$%02X" % b for b in PMISSILE_BYTES[i:i + 16]) for i in range(0, 32, 16)))
    text = text.replace("@CUTFIXED@", str(CUT_FIXED)).replace("@CUTENTRY@", str(CUT_ENTRY)).replace("@CUTBUDGET1@", str(CUT_BUDGET + 1)).replace("@CUTJOB@", str(CUT_JOB))
    text = text.replace("@PAINT@", "    ld (hl+),a\n" * 12 + "PaintRow20:\n" + "    ld (hl+),a\n" * 20)
    if pad:
        text += "\n    db " + ",".join(["0"] * pad)
    text += "\nBaseLogoGalaxianU:\n    dw LOGOU0, LOGOU1, LOGOU2, LOGOU3\nBaseLogoGalaxianL:\n    dw LOGOL0, LOGOL1, LOGOL2, LOGOL3\n"
    text += "\nBaseDark:\n    dw DARK0, DARK1, DARK2, DARK3\n"
    text += "\nBaseRed:\n    dw RED0, RED1, RED2, RED3\nBaseGRd:\n    dw GRD0, GRD1, GRD2, GRD3\nBaseTurq:\n    dw TURQ0, TURQ1, TURQ2, TURQ3\nBaseYel:\n    dw YEL0, YEL1, YEL2, YEL3\nBaseWht:\n    dw WHT0, WHT1, WHT2, WHT3\nBaseBdga:\n    dw BDGA0, BDGA1, BDGA2, BDGA3\nBaseBdgb:\n    dw BDGB0, BDGB1, BDGB2, BDGB3\nBaseBdgc:\n    dw BDGC0, BDGC1, BDGC2, BDGC3\n"
    text += "BaseLav:\n    dw LAV0, LAV1, LAV2, LAV3\nBaseCyn:\n    dw CYN0, CYN1, CYN2, CYN3\nBaseMag:\n    dw MAG0, MAG1, MAG2, MAG3\n"
    text += "BaseShA:\n    dw SHA0, SHA1, SHA2, SHA3\nBaseShB:\n    dw SHB0, SHB1, SHB2, SHB3\nBaseShC:\n    dw SHC0, SHC1, SHC2, SHC3\nBaseShD:\n    dw SHD0, SHD1, SHD2, SHD3\nBaseExpl:\n    dw EXPL0, EXPL1, EXPL2, EXPL3\nBaseBee:\n    dw BEE0, BEE1, BEE2, BEE3\nBaseBut:\n    dw BUT0, BUT1, BUT2, BUT3\nBaseButI:\n    dw BUTI0, BUTI1, BUTI2, BUTI3\nBaseBeamI:\n    dw BEMI0, BEMI1, BEMI2, BEMI3\nBaseBoss:\n    dw BOSS0, BOSS1, BOSS2, BOSS3\nBaseBosh:\n    dw BOSH0, BOSH1, BOSH2, BOSH3\nBaseBoshg:\n    dw BOSHG0, BOSHG1, BOSHG2, BOSHG3\nBaseScor:\n    dw SCOR0, SCOR1, SCOR2, SCOR3\nBasePop:\n    dw POP0, POP1, POP2, POP3\nBaseStng:\n    dw STNG0, STNG1, STNG2, STNG3\nBaseGalb:\n    dw GALB0, GALB1, GALB2, GALB3\nBaseExplo:\n    dw EXPLO0, EXPLO1, EXPLO2, EXPLO3\nBaseBeam:\n    dw BEAM0, BEAM1, BEAM2, BEAM3\n"
    text += "BaseBlty:\n    dw BLTY0, BLTY1, BLTY2, BLTY3\nBaseBltw:\n    dw BLTW0, BLTW1, BLTW2, BLTW3\n"
    return text


def build(org, load_addr):
    """Returns (main code at org, its labels, the PAN code at PAN_AREA[0], its labels, extra). `extra` holds the bank-0 trampoline
    and the bank-1 code: {"callb1": (addr, bytes), "bank1": (addr, bytes), "labels": {...}}."""
    def colours(text):
        for name, cols in PALETTES.items():
            for i, g in enumerate(cols):
                text = text.replace(f"{name}{i}", f"${g:04X}")
        return text
    src, pan_src = colours(CODE.replace("@OBJLOADED@", "$%04X" % OBJ_LOADED)), colours(PAN.replace("@OBJLOADED@", "$%04X" % OBJ_LOADED))
    b1_entry = B1_ORG                                              # Entry1 is the first label of BANK1
    cb_src = CALLB1
    cb_src += QSTUB
    cb, cbl = asm(CALLB1_AREA[0], cb_src, {"B1Entry": b1_entry, "QStubGalaga": 0})        # the sizes do not depend on the addresses
    assert CALLB1_AREA[0] + len(cb) <= CALLB1_AREA[1]
    ext = {"CallB1": cbl["callb1"]}
    _, pl = asm(PAN_AREA[0], pan_src, {"FillHL": 0, "Zero": 0, "BaseInv": 0, **ext})   # the sizes do not depend on the addresses
    code, labels = asm(org, src, {"Load": load_addr, **pl, **ext})
    cb, cbl = asm(CALLB1_AREA[0], cb_src, {"B1Entry": b1_entry, "QStubGalaga": labels["qstubgalaga"]})
    ph, phl = asm(POST_AREA[0], "PostHook:\n    xor a\n    ldh ($96),a\n    jp PostMore\n", {"PostMore": labels["postmore"]})        # the main loop's wait for the VBlank: PostMore decides what the game needs 
    assert POST_AREA[0] + len(ph) <= POST_AREA[1]
    pan, pl2 = asm(PAN_AREA[0], pan_src, {"FillHL": labels["fillhl"], "Zero": labels["zero"], "BaseInv": labels["baseinv"], **ext})
    assert pl.keys() == pl2.keys() and PAN_AREA[0] + len(pan) <= PAN_AREA[1]
    assert pl2["basetitle"] >> 8 == (pl2["basetitle"] + 7) >> 8, "BaseTitle crosses a 256-byte page"
    lo, hi = labels["baseinv"], labels["basetext"] + 7
    assert lo >> 8 == hi >> 8, "palette tables cross a 256-byte page (Comp needs them in one page)"
    for pad in range(0, 256):
        b1, b1l = asm(B1_ORG, colours(bank1_text(pad)), {"Comp": labels["comp"], "BaseLogoGalaga1": labels["baselogogalaga1"], "BaseLogoGalaga2": labels["baselogogalaga2"],
                                                         "BaseText": labels["basetext"], "BaseInv": labels["baseinv"], "BaseShip": labels["baseship"], "Fill": labels["fill"], "Zero": labels["zero"],
                                                         "BuildTop": labels["buildtop"], "BuildBot": labels["buildbot"], "BuildFixed": labels["buildfixed"]})
        if all(v & 255 <= 0xF8 for k, v in b1l.items() if k.startswith("base")):                  # Comp (ld l,a) reads one 8-byte table inside one page: none may cross a 256-byte boundary
            break
    b1, b1l = asm(B1_ORG, colours(bank1_text(pad)), {"Comp": labels["comp"], "BaseLogoGalaga1": labels["baselogogalaga1"], "BaseLogoGalaga2": labels["baselogogalaga2"],
                                                           "BaseText": labels["basetext"], "BaseInv": labels["baseinv"], "BaseShip": labels["baseship"], "Fill": labels["fill"], "Zero": labels["zero"],
                                                           "BuildTop": labels["buildtop"], "BuildBot": labels["buildbot"], "BuildFixed": labels["buildfixed"]})
    assert all(v & 255 <= 0xF8 for k, v in b1l.items() if k.startswith("base")), "a palette table of bank 1 crosses a 256-byte page"
    assert b1l["entry1"] == b1_entry and B1_ORG + len(b1) <= B1_END
    extra = {"callb1": (CALLB1_AREA[0], cb), "bank1": (B1_ORG, b1), "posthook": (POST_AREA[0], ph), "labels": {**b1l, **cbl, **phl}}
    return code, labels, pan, pl2, extra


# ----------------------------------------------------------------------------------------------

# Byte patterns that look like an access to our RAM but are data (checked). 0x14538 = bank 5:4538, "C3 00 D9" inside a table of 16-bit words (the neighbours are words 01C3, 00A9, 011C, 016A ...), Galaxian's bank.
RAM_DATA_HITS = {0x14538: "bank 5 data table (Galaxian), not a jp $D900",
                 # (table of 128 bytes, $D900-$D97F): six more byte patterns that look like a conditional jp / call to $D941-$D966. A jump into RAM cannot be code; each one lies inside a data table
                 # (checked by the neighbouring bytes: 0x46C0 and 0x47D0 and 0x4CAA are inside lists of "07 xx" / "01 xx D9 02" tile-queue streams of bank 1, 0x1855D a table of "xx 66" words, 0x1C547 and 0x1E12C data runs)
                 0x046C0: "data (tile stream)", 0x047D0: "data (tile stream)", 0x04CAA: "data (tile stream)", 0x1855D: "data (word table)", 0x1C547: "data", 0x1E12C: "data",
                 # (the attribute model of the formation rows, $DB00-$DBFF): six byte patterns that look like accesses to $DB10-$DBFF; the bytes around them are tables or nonsense as code
                 # (0x0E08F and 0x0E107: descending "xx FF" word lists; 0x1E1F6 and 0x1E438: tables of "xx 10 / xx 14" words; 0x15862 and 0x15FE4: bank 5 data, "e7 88 31 .. db 43 d5" / "e8 a2 7e ec 3c d2 .. db 26" make no code);
                 # and the original never writes to $D900-$DCFF in any of the saved states (checked in the emulator over 600 frames each)
                 0x0E08F: "data (word list)", 0x0E107: "data (word list)", 0x15862: "data", 0x15FE4: "data", 0x1E1F6: "data (word table)", 0x1E438: "data (word table)"}
def ram_in_use(rom):
    """Direct uses of our RAM bytes in the original code (pointer-based uses cannot be seen)."""
    ops = {0xEA, 0xFA, 0x21, 0x01, 0x11, 0x31, 0xCD, 0xC3, 0x08, 0xC2, 0xCA, 0xD2, 0xDA, 0xC4, 0xCC, 0xD4, 0xDC}
    hits = []
    for i in range(len(rom) - 2):
        a = rom[i + 1] | rom[i + 2] << 8
        if rom[i] in ops and any(lo_ <= a <= hi_ for lo_, hi_ in (RAM,) + RAM_EXTRA):
            if i not in RAM_DATA_HITS:
                hits.append(i)
    return hits


def patch(rom):
    """rom: bytearray of the original, already checked. Returns the patched bytearray."""
    hits = ram_in_use(rom)
    if hits:
        sys.exit("Refusing to patch: the original code uses RAM $%04X-$%04X (at file offsets %s)."
                 % (RAM[0], RAM[1], ", ".join("0x%05X (%02X %02X %02X = address $%04X)" % (h, rom[h], rom[h + 1], rom[h + 2], rom[h + 1] | rom[h + 2] << 8) for h in hits[:40])))
    pg.expect(rom, HOOK_VBLANK, VBLANK_ORIG, "VBlank palette copy")
    pg.expect(rom, CGB_FLAG, b"\x00", "header Color flag")
    pg.expect(rom, LCD_ON, LCD_ON_ORIG, "LCD-on routine")
    pg.expect(rom, MAP_CLEAR, MAP_CLEAR_ORIG, "map-clear routine")
    pg.expect(rom, STAT_PAN, STAT_PAN_ORIG, "STAT handler, raster mode 2")
    pg.expect(rom, PAN_AREA[0], bytes(PAN_AREA[1] - PAN_AREA[0]), "unused area after the interrupt vectors")
    for a in LINE56_SITES:
        pg.expect(rom, a, LINE56_ORIG, "menu line-56 palette write")
    pg.expect(rom, LCD_OFF, LCD_OFF_ORIG, "LCD-off routine")
    pg.expect(rom, SPR_CTX[0], SPR_CTX[1], "sprite emitter (tile and attribute loads)")
    banks = [b for b in range(1, len(rom) // 0x4000) if all(rom[b * 0x4000 + a - 0x4000:b * 0x4000 + a - 0x4000 + len(d)] == d for a, d in MISSILE_LISTS)]
    if not banks:
        sys.exit("Refusing to patch: the sprite lists of the shot ($4472) and of the bombs ($447C) are not where they are expected, in any bank (the Galaxian missile colours would be wrong).")
    if not any(all(rom[b * 0x4000 + a - 0x4000 + 4 * k - 1] == t and rom[b * 0x4000 + a - 0x4000 + 4 * k] == 0 for a, ts in TEXT_LISTS for k, t in enumerate(ts)) for b in banks):
        sys.exit("Refusing to patch: the sprite lists of PLAYER 1 / 2, GAME OVER and READY are not where they are expected (the Galaxian text colours would be wrong).")
    pg.expect(rom, STAT_NOLYC, STAT_NOLYC_ORIG, "STAT handler, LYC flag test")
    pg.expect(rom, QUEUE_CALL, QUEUE_CALL_ORIG, "the VBlank handler's call to the tile queue ($02CB)")
    pg.expect(rom, CALLB1_AREA[0], bytes(CALLB1_AREA[1] - CALLB1_AREA[0]), "unused area between the restart and interrupt vectors")
    pg.expect(rom, POST_HOOK, POST_HOOK_ORIG + b"\x76", "the main loop's wait for the VBlank")
    pg.expect(rom, POST_AREA[0], bytes(POST_AREA[1] - POST_AREA[0]), "unused bytes after the timer vector")
    pg.expect(rom, B1_ORG, b"\xFF" * (B1_END - B1_ORG), "free area at the end of bank 1")
    with contextlib.redirect_stdout(io.StringIO()): rom = pg.patch(rom)    # save + mapper fix first (its own report is not needed here)
    patch_galaga_lists(rom)
    patch_galaxian_lists(rom)
    save_code, save_labels = pg.build(pg.FREE[0])
    org = pg.FREE[0] + len(save_code)
    code, labels, pan, pan_labels, extra = build(org, save_labels["Load"])
    if org + len(code) > pg.FREE[1]:
        sys.exit("The new code does not fit.")
    pg.expect(rom, org, b"\xFF" * len(code), "padding area for the colour code")
    rom[org:org + len(code)] = code
    rom[PAN_AREA[0]:PAN_AREA[0] + len(pan)] = pan
    rom[STAT_PAN:STAT_PAN + 8] = bytes([0xC3]) + pan_labels["panstat"].to_bytes(2, "little") + bytes(5)
    call = lambda name: bytes([0xCD]) + labels[name].to_bytes(2, "little")
    rom[LCD_ON:LCD_ON + 3] = call("hook34a")
    rom[MAP_CLEAR:MAP_CLEAR + 3] = bytes([0xC3]) + labels["hook380"].to_bytes(2, "little")
    for a in LINE56_SITES:                                           # call, jr over the 8 spare bytes
        rom[a:a + 13] = bytes([0xCD]) + pan_labels["lineshim"].to_bytes(2, "little") + b"\x18\x08" + b"\x00" * 8
    rom[HOOK_VBLANK:HOOK_VBLANK + 5] = bytes([0xCD]) + labels["vblankhook"].to_bytes(2, "little") + b"\x00\x00"
    rom[LCD_OFF:LCD_OFF + 3] = bytes([0xC3]) + pan_labels["hook353"].to_bytes(2, "little")
    assert rom[SPR_ATTR:SPR_ATTR + 3] == SPR_ATTR_ORIG, "the game's sprite emitter is not patched any more"
    rom[QUEUE_CALL:QUEUE_CALL + 3] = bytes([0xCD]) + extra["labels"]["qstub"].to_bytes(2, "little")
    rom[STAT_NOLYC + 1:STAT_NOLYC + 3] = pan_labels["blankstat"].to_bytes(2, "little")
    for addr, blob in (extra["callb1"], extra["bank1"], extra["posthook"]):
        rom[addr:addr + len(blob)] = blob
    rom[POST_HOOK:POST_HOOK + 3] = bytes([0xCD]) + extra["labels"]["posthook"].to_bytes(2, "little")
    expect_boot = bytes([0xCD]) + save_labels["Load"].to_bytes(2, "little") + b"\x00\x00"
    pg.expect(rom, pg.BOOT_HOOK, expect_boot, "boot hook")
    rom[pg.BOOT_HOOK + 1:pg.BOOT_HOOK + 3] = labels["bootcolour"].to_bytes(2, "little")
    rom[CGB_FLAG] = 0x80
    pg.fix_checksums(rom)
    print(f"Free space: bank 0 colour code {pg.FREE[1] - org - len(code)}, pan area {PAN_AREA[1] - PAN_AREA[0] - len(pan)}, bank 1 {B1_END - B1_ORG - len(extra['bank1'][1])} bytes")
    global LAST_LABELS
    LAST_LABELS = {**labels, **pan_labels, **extra["labels"]}
    return rom


LAST_LABELS = {}


def sym_text(labels):
    """A BGB / no$gba symbol file (`bank:address name`): bank 1 for the labels in $4000-$7FFF of the new bank-1 code, bank 0 otherwise."""
    rows = []
    for name, a in sorted(labels.items(), key=lambda kv: kv[1]):
        if isinstance(a, int) and 0 <= a < 0x8000:
            rows.append("%02X:%04X %s" % (1 if a >= B1_ORG else 0, a, name))
    return "\n".join(rows) + "\n"


# --nocollision (a testing aid, not part of the Arcade build): bank 6 $4565 is the game's player-versus-object collision test; "and a / ret" makes it
# always report no hit. The spare ships ($CC80, set to 3 at $2BDB) start at $80 so that a captured fighter does not end the game.
NOCOL_AT, NOCOL_OLD, NOCOL_NEW = 0x18565, bytes.fromhex("FA30CEE67FC0"), bytes.fromhex("A7C9000000")
LIVES_AT, LIVES_OLD, LIVES_NEW = 0x2BDC, 0x03, 0x80


def no_collision(rom):
    if bytes(rom[NOCOL_AT:NOCOL_AT + 6]) != NOCOL_OLD or rom[LIVES_AT - 1:LIVES_AT + 2] != bytes((0x3E, LIVES_OLD, 0xEA)):
        sys.exit("Refusing --nocollision: the collision test or the start of the spare ships is not where it is expected.")
    rom[NOCOL_AT:NOCOL_AT + 6] = NOCOL_NEW + b"\x00"
    rom[LIVES_AT] = LIVES_NEW


def main(path, nocol=False, sym=False):
    src = Path(path)
    data = src.read_bytes()
    if zlib.crc32(data) != pg.BASE_CRC32:
        sys.exit(f"Refusing to patch: CRC32 is {zlib.crc32(data):08X}, expected {pg.BASE_CRC32:08X} "
                 "(Galaga & Galaxian (E) [S][!]). Use the .gb file, and an unpatched copy.")
    check_galaga_lists(data)
    check_creature_sets(data)
    global BADGE_BYTES, BLOB_BYTES, POP800_BYTES, BOMB_BYTES, PMISSILE_BYTES
    BOMB_BYTES = bomb_tiles(data)
    BADGE_BYTES = badge_tiles(data)
    BLOB_BYTES = blob_tiles(data)
    POP800_BYTES = pop800_tiles(data)
    PMISSILE_BYTES = missile_tiles(data)
    rom = patch(bytearray(data))
    if nocol:
        no_collision(rom)
        pg.fix_checksums(rom)
    dst = src.with_name(f"{src.stem} (arcade build {BUILD}{' nocollision' if nocol else ''}).gb")
    dst.write_bytes(rom)
    print(f"Written: {dst}")
    if sym:
        dst.with_suffix(".sym").write_text(sym_text(LAST_LABELS))
        print(f"Written: {dst.with_suffix('.sym')}")
    return dst


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a not in ("--nocollision", "--sym")]
    if len(args) != 1 or args[0].startswith("--"):
        sys.exit(__doc__)
    main(args[0], nocol="--nocollision" in sys.argv[1:], sym="--sym" in sys.argv[1:])
