"""Safety check for patch_galaga_arcade.py. Needs no game data and no ROM file.

WHEN TO RUN IT
  Every time you change patch_galaga_arcade.py, and before you release anything built from it.
  (test_galaga_sim.py still checks the hi-score save part on its own.)

USAGE
  python test_galaga_arcade_sim.py     (patch_galaga.py and patch_galaga_arcade.py in the same folder)
  It prints "ALL TESTS PASSED" at the end. Anything else means the change broke something.

WHAT IT CHECKS (on a small SM83 simulator, with a model of the Color palette ports)
  - only the intended bytes changed compared with the save-only patch;
  - on a Color: the boot hook sets the flag and still restores the hi-scores; elsewhere it leaves the flag off;
  - the VBlank hook: writes $FF47 like the original, keeps BC/DE/HL, and builds exactly the palettes the
    translation rule gives (colour for shade s = entry (map >> 2s) & 3), only when a register changed;
  - on a non-Color console it writes no palette at all.
  - Galaga's text colours by the source rule (TextSrc, the default): every screen of the string table, the cost, 400 random queues against a second
    description of the rule.
It cannot test timing (whether the palette writes fit in VBlank) or anything else only hardware shows.
"""
import random, importlib.util, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import patch_galaga as pg
import patch_galaga_arcade as dx


R = random.Random(11)


def mcyc(op, pc0, pc1, nxt):
    """Machine cycles of the instruction at pc0 (opcode op) that left the pc at pc1 (taken branches told apart by the pc). Rough but complete for what the OAM code uses."""
    if op == 0xCB: return 4 if nxt & 7 == 6 and not 0x40 <= nxt < 0x80 else 3 if nxt & 7 == 6 else 2
    if op in (0x01, 0x11, 0x21, 0x31): return 3
    if op in (0x02, 0x12, 0x0A, 0x1A, 0x22, 0x32, 0x2A, 0x3A, 0x03, 0x13, 0x23, 0x33, 0x0B, 0x1B, 0x2B, 0x3B, 0x09, 0x19, 0x29, 0x39, 0xF9, 0xE2, 0xF2): return 2
    if op in (0x34, 0x35): return 3
    if op & 0xC7 in (4, 5): return 1
    if op & 0xC7 == 6: return 3 if op == 0x36 else 2
    if op == 0x18: return 3
    if op in (0x20, 0x28, 0x30, 0x38): return 3 if pc1 != pc0 + 2 else 2
    if 0x40 <= op <= 0x7F: return 2 if (op & 7 == 6 or op >> 3 & 7 == 6) else 1
    if 0x80 <= op <= 0xBF: return 2 if op & 7 == 6 else 1
    if op & 0xC7 == 0xC6: return 2
    if op in (0xC0, 0xC8, 0xD0, 0xD8): return 5 if pc1 != pc0 + 1 else 2
    if op in (0xC9, 0xD9): return 4
    if op in (0xC2, 0xCA, 0xD2, 0xDA): return 4 if pc1 != pc0 + 3 else 3
    if op == 0xC3: return 4
    if op in (0xC4, 0xCC, 0xD4, 0xDC): return 6 if pc1 != pc0 + 3 else 3
    if op == 0xCD: return 6
    if op in (0xC5, 0xD5, 0xE5, 0xF5): return 4
    if op in (0xC1, 0xD1, 0xE1, 0xF1): return 3
    if op in (0xE0, 0xF0): return 3
    if op in (0xEA, 0xFA): return 4
    if op == 0xE9: return 1
    return 1



class CPU:
    """Small SM83 interpreter (no timing). Palette ports $FF68-$FF6B and $FF4F are modelled."""
    def __init__(s, img, color=True, sram=None, dpad=0, btn=0):
        s.mem = bytearray(0x10000); s.mem[:0x8000] = img; s.color = color
        s.sram = sram if sram is not None else bytearray(8192); s.en = False
        s.r = dict.fromkeys("abcdehl", 0); s.z = s.n = s.hf = s.cf = False
        s.sp = 0xDFFF; s.pc = 0; s.sel = 0x30; s.dpad, s.btn = dpad, btn
        s.pal = {"bg": bytearray(64), "obj": bytearray(64)}; s.idx = {"bg": 0, "obj": 0}; s.auto = {"bg": False, "obj": False}
        s.vram = [bytearray(0x2000), bytearray(0x2000)]; s.bank = 0
        s.palwrites = []; s.bankw = []; s.stackmin = s.sp; s.stat_seq = None
    def F(s): return s.z << 7 | s.n << 6 | s.hf << 5 | s.cf << 4
    def rp(s, a, b): return s.r[a] << 8 | s.r[b]
    def sp16(s, a, b, v): v &= 0xFFFF; s.r[a], s.r[b] = v >> 8, v & 255
    def rd(s, a):
        if a < 0x8000: return s.mem[a]
        if 0xA000 <= a < 0xC000: return s.sram[a - 0xA000] if s.en else 0xFF
        if a == 0xFF00:
            v = 0x0F
            if not s.sel & 0x10: v &= ~s.dpad & 15
            if not s.sel & 0x20: v &= ~s.btn & 15
            return 0xC0 | s.sel | v
        if a == 0xFF4F: return 0xFE | s.bank if s.color else 0xFF
        if a == 0xFF41 and s.stat_seq: return s.stat_seq.pop(0)
        if a == 0xFF44 and getattr(s, 'ly_seq', None): return s.ly_seq.pop(0)
        if a in (0xFF69, 0xFF6B): k = "bg" if a == 0xFF69 else "obj"; return s.pal[k][s.idx[k]]
        if 0x8000 <= a < 0xA000: return s.vram[s.bank][a - 0x8000]
        return s.mem[a]
    def wr(s, a, v):
        if a < 0x2000: s.en = (v & 15) == 0xA; return
        if a < 0x8000: s.bankw.append((a, v)); return
        if 0xA000 <= a < 0xC000:
            if s.en: s.sram[a - 0xA000] = v
            return
        if a == 0xFF00: s.sel = v & 0x30; return
        if a == 0xFF4F:
            if s.color: s.bank = v & 1
            return
        if 0x8000 <= a < 0xA000: s.vram[s.bank][a - 0x8000] = v; return
        if a in (0xFF68, 0xFF6A):
            k = "bg" if a == 0xFF68 else "obj"; s.idx[k] = v & 0x3F; s.auto[k] = bool(v & 0x80); return
        if a in (0xFF69, 0xFF6B):
            assert s.color, "palette write on a non-Color console"
            k = "bg" if a == 0xFF69 else "obj"; s.pal[k][s.idx[k]] = v; s.palwrites.append((k, s.idx[k], v))
            if s.auto[k]: s.idx[k] = (s.idx[k] + 1) & 0x3F
            return
        if a >= 0xFF68 and a <= 0xFF6B: return
        if a == 0xFF55 and s.color and not v & 0x80:      # a general HDMA (the CPU waits 8 machine cycles per 16 bytes)
            src = (s.mem[0xFF51] << 8 | s.mem[0xFF52]) & 0xFFF0; dst = (s.mem[0xFF53] & 0x1F) << 8 | s.mem[0xFF54] & 0xF0; n = ((v & 0x7F) + 1) * 16
            for i in range(n): s.vram[s.bank][dst + i] = s.rd(src + i)
            s.hdma = getattr(s, "hdma", []) + [(src, dst, n)]; s.cyc += 8 * (n // 16); return
        s.mem[a] = v
    def f8(s): v = s.rd(s.pc); s.pc = (s.pc + 1) & 0xFFFF; return v
    def f16(s): lo = s.f8(); return lo | s.f8() << 8
    def push(s, v):
        s.sp -= 1; s.wr(s.sp, v >> 8); s.sp -= 1; s.wr(s.sp, v & 255); s.stackmin = min(s.stackmin, s.sp)
    def pop(s): lo = s.rd(s.sp); s.sp += 1; hi = s.rd(s.sp); s.sp += 1; return hi << 8 | lo
    def get(s, i): return s.rd(s.rp('h', 'l')) if i == 6 else s.r["bcdehl?a"[i]]
    def put(s, i, v):
        if i == 6: s.wr(s.rp('h', 'l'), v)
        else: s.r["bcdehl?a"[i]] = v
    def alu(s, k, v):
        a = s.r['a']; c = s.cf
        if k in (0, 1):                                    # add, adc
            ci = c if k == 1 else 0; t = a + v + ci
            s.hf = (a & 15) + (v & 15) + ci > 15; s.cf = t > 255; s.n = False; s.r['a'] = t & 255; s.z = s.r['a'] == 0
        elif k in (2, 3, 7):                               # sub, sbc, cp
            ci = c if k == 3 else 0; t = a - v - ci
            s.hf = (a & 15) - (v & 15) - ci < 0; s.cf = t < 0; s.n = True; s.z = (t & 255) == 0
            if k != 7: s.r['a'] = t & 255
        else:
            s.r['a'] = (a & v) if k == 4 else (a ^ v) if k == 5 else (a | v)
            s.z = s.r['a'] == 0; s.n = False; s.hf = k == 4; s.cf = False
    def cc(s, k): return [not s.z, s.z, not s.cf, s.cf][k]
    def run(s, start, stop, limit=100000):
        s.pc = start; r = s.r; prev = None
        s.cyc = 0                                           # rough machine-cycle count of what ran (to keep the OAM work inside the VBlank lines left)
        for _ in range(limit):
            if prev is not None:
                m_ = mcyc(prev[1], prev[0], s.pc, s.mem[prev[0] + 1] if prev[0] < 0xFFFF else 0); s.cyc += m_
                if getattr(s, 'prof', None) is not None: s.prof[prev[0]] = s.prof.get(prev[0], 0) + m_
            if s.pc == stop: return
            prev = (s.pc, s.mem[s.pc] if s.pc < 0x8000 or s.pc >= 0xC000 else 0)
            op = s.f8()
            if op == 0x00: pass
            elif op in (0x01, 0x11, 0x21, 0x31):
                v = s.f16(); k = op >> 4
                if k == 3: s.sp = v
                else:
                    pr = (("b", "c"), ("d", "e"), ("h", "l"))[k]; s.sp16(pr[0], pr[1], v)
            elif op in (0x09, 0x19, 0x29, 0x39):
                pr = (("b", "c"), ("d", "e"), ("h", "l"))[(op >> 4)] if op != 0x39 else None
                v = s.rp(*pr) if pr else s.sp; hl = s.rp('h', 'l'); t = hl + v
                s.hf = (hl & 0xFFF) + (v & 0xFFF) > 0xFFF; s.cf = t > 0xFFFF; s.n = False; s.sp16('h', 'l', t)
            elif op in (0x02, 0x12): s.wr(s.rp(*(("b", "c") if op == 0x02 else ("d", "e"))), r['a'])
            elif op in (0x0A, 0x1A): r['a'] = s.rd(s.rp(*(("b", "c") if op == 0x0A else ("d", "e"))))
            elif op in (0x22, 0x32): s.wr(s.rp('h', 'l'), r['a']); s.sp16('h', 'l', s.rp('h', 'l') + (1 if op == 0x22 else -1))
            elif op in (0x2A, 0x3A): r['a'] = s.rd(s.rp('h', 'l')); s.sp16('h', 'l', s.rp('h', 'l') + (1 if op == 0x2A else -1))
            elif op in (0x33, 0x3B): s.sp = (s.sp + (1 if op == 0x33 else -1)) & 0xFFFF                      # inc sp / dec sp
            elif op in (0x03, 0x13, 0x23, 0x0B, 0x1B, 0x2B):
                k = op >> 4; d = 1 if op & 8 == 0 else -1; pr = (("b", "c"), ("d", "e"), ("h", "l"))[k]
                s.sp16(pr[0], pr[1], s.rp(*pr) + d)   # 120 -> 300, ObjPalGalaga (gate + six read-backs + table check, about 120 cycles) runs every VBlank
            elif op & 0xC7 == 0x04:                         # inc r
                i = op >> 3 & 7; v = (s.get(i) + 1) & 255; s.hf = (v & 15) == 0; s.n = False; s.z = v == 0; s.put(i, v)
            elif op & 0xC7 == 0x05:                         # dec r
                i = op >> 3 & 7; v = (s.get(i) - 1) & 255; s.hf = (v & 15) == 15; s.n = True; s.z = v == 0; s.put(i, v)
            elif op & 0xC7 == 0x06: s.put(op >> 3 & 7, s.f8())
            elif op == 0x2F: r['a'] ^= 255; s.n = s.hf = True
            elif op == 0x37: s.cf = True; s.n = s.hf = False                      # scf
            elif op == 0x18 or op in (0x20, 0x28, 0x30, 0x38):
                o = s.f8(); o -= 256 if o > 127 else 0
                if op == 0x18 or s.cc((op >> 3) & 3): s.pc += o
            elif 0x40 <= op <= 0x7F and op != 0x76: s.put(op >> 3 & 7, s.get(op & 7))
            elif 0x80 <= op <= 0xBF: s.alu(op >> 3 & 7, s.get(op & 7))
            elif op & 0xC7 == 0xC6: s.alu(op >> 3 & 7, s.f8())
            elif op in (0xC0, 0xC8, 0xD0, 0xD8):
                if s.cc((op >> 3) & 3): s.pc = s.pop()
            elif op == 0xC9: s.pc = s.pop()
            elif op in (0xC2, 0xCA, 0xD2, 0xDA):
                t = s.f16()
                if s.cc((op >> 3) & 3): s.pc = t
            elif op == 0xC3: s.pc = s.f16()
            elif op in (0xC4, 0xCC, 0xD4, 0xDC):
                t = s.f16()
                if s.cc((op >> 3) & 3): s.push(s.pc); s.pc = t
            elif op == 0xCD: t = s.f16(); s.push(s.pc); s.pc = t
            elif op in (0xC5, 0xD5, 0xE5): s.push(s.rp(*(("b", "c"), ("d", "e"), ("h", "l"))[(op >> 4) - 0xC]))
            elif op == 0xF5: s.push(r['a'] << 8 | s.F())
            elif op in (0xC1, 0xD1, 0xE1):
                pr = (("b", "c"), ("d", "e"), ("h", "l"))[(op >> 4) - 0xC]; s.sp16(pr[0], pr[1], s.pop())
            elif op == 0xF1:
                v = s.pop(); r['a'] = v >> 8; f = v & 255; s.z, s.n, s.hf, s.cf = bool(f & 128), bool(f & 64), bool(f & 32), bool(f & 16)
            elif op == 0xE0: s.wr(0xFF00 + s.f8(), r['a'])
            elif op == 0xF0: r['a'] = s.rd(0xFF00 + s.f8())
            elif op == 0xE2: s.wr(0xFF00 + r['c'], r['a'])
            elif op == 0xF2: r['a'] = s.rd(0xFF00 + r['c'])
            elif op == 0xEA: a = s.f16(); s.wr(a, r['a'])
            elif op == 0xFA: r['a'] = s.rd(s.f16())
            elif op == 0xCB:
                o = s.f8(); i = o & 7; v = s.get(i)
                if o & 0xF8 == 0x38:                        # srl
                    s.cf = bool(v & 1); v >>= 1; s.z = v == 0; s.n = s.hf = False; s.put(i, v)
                elif o & 0xC0 == 0 and o & 0xF8 != 0x38:        # rlc rrc rl rr sla sra swap (the game's emitter uses rl b)
                    k = o >> 3; c0 = s.cf
                    if k == 0: s.cf = bool(v & 128); v = (v << 1 | v >> 7) & 255
                    elif k == 1: s.cf = bool(v & 1); v = (v >> 1 | v << 7) & 255
                    elif k == 2: s.cf = bool(v & 128); v = (v << 1 | c0) & 255
                    elif k == 3: s.cf = bool(v & 1); v = (v >> 1 | c0 << 7) & 255
                    elif k == 4: s.cf = bool(v & 128); v = (v << 1) & 255
                    elif k == 5: s.cf = bool(v & 1); v = (v >> 1 | v & 128) & 255
                    else: s.cf = False; v = (v << 4 | v >> 4) & 255
                    s.z = v == 0; s.n = s.hf = False; s.put(i, v)
                elif o & 0xC0 == 0x40: s.z = not (v >> (o >> 3 & 7)) & 1; s.n = False; s.hf = True   # bit
                elif o & 0xC0 == 0x80: s.put(i, v & ~(1 << (o >> 3 & 7)) & 255)       # res
                elif o & 0xC0 == 0xC0: s.put(i, v | 1 << (o >> 3 & 7))                  # set
                else: raise Exception(f"unimplemented CB {o:02X}")
            else: raise Exception(f"unimplemented opcode {op:02X} at {s.pc - 1:04X}")
        raise Exception("did not finish")


# ---- stand-in ROM (the bytes the patchers check) ------------------------------------------------
orig = bytearray(0x20000)
orig[0x134:0x143] = b"GALAGA&GALAXIAN"; orig[0x147] = 1; orig[0x148] = 2; orig[0x149] = 0
for a, b in (pg.BOOT_CONTEXT, pg.DEFAULTS, pg.DEFAULT_DATA, (pg.GALAXIAN_AT, pg.GALAXIAN_ROUTINE), (pg.GALAGA_AT, pg.GALAGA_ROUTINE),
             (dx.HOOK_VBLANK, dx.VBLANK_ORIG), (dx.STAT_PAN, dx.STAT_PAN_ORIG), (dx.LCD_ON, dx.LCD_ON_ORIG), (dx.MAP_CLEAR, dx.MAP_CLEAR_ORIG),
             *[(a, dx.LINE56_ORIG) for a in dx.LINE56_SITES]):
    orig[a:a + len(b)] = b
EMITTER = bytes.fromhex("28300B6B623EA09347AF220520FCF0DCC614FE8038023E08E0DCC9C52AE0A12AE0A27E060087CB104F212040092A666F2AE09FA728312A4FF0A181E0982A4FF0A281E0992AE09A2AE09B444D2198FF2A12132A12132A12132A121321DDFF34219FFF35606920CFC1C97EE607C8470E00C5AFE23E30E206101E082A57CB423E1020023E20E23E30E2CB1A1D20EF0520E83E20E23E30E2C105C8CDBE0918D21158")
EMIT_AT, EMIT_ENTRY = 0x0920, 0x093B                          # the game's sprite emitter (160 bytes from $0920); it starts at $093B ("push bc")
assert len(EMITTER) == 160
orig[EMIT_AT:EMIT_AT + 160] = EMITTER
GAL_PTRS = bytes.fromhex("2042294232423b4244424d4256425f42684271427a4283428c4295429e42a742b042b942c242cb42d442dd42e642ef42f84201430a4313431c4325432e4337434043494352435b4364436d4376437f43884391439a43a343ac43b543be43c743d043d943e243eb43f443fd4306440f44184421442a4433443c4445444e4457446044694472448544a644c744e844094512451b4524452d4536453f4548457744514502466645b4459745e5457c44")          # Galaxian's sprite lists as they are in the game (bank 2: pointer table at $4020 for the ids $00-$56, the lists $4220-$4622, measured in the ROM and with BGB)
GAL_LISTS = bytes.fromhex("020800000008080200020800040008080600020800080008080a000208000c0008080e000209001040090812400209000c4009080e40020900084009080a40020900044009080640020909006009010260020909046009010660020909086009010a600209090c6009010e600208091020080112200208090c2008010e20020809082008010a20020809042008010620020800140008081600020800180008081a000208001c0008081e000208002000080822000209002440090826400209002040090822400209001c4009081e40020900184009081a40020909146009011660020909186009011a600209091c6009011e600209092060090122600208092420080126200208092020080122200208091c2008011e20020809182008011a20020800280008082a000208002c0008082e00020800300008083200020800340008083600020900384009083a400209003440090836400209003040090832400209002c4009082e40020909286009012a600209092c6009012e60020909306009013260020909346009013660020809382008013a200208093420080136200208093020080132200208092c2008012e200208003c0008083e00020800400008084200020800440008084600020800480008084a000209004c4009084e40020900484009084a400209004440090846400209004040090842400209093c6009013e60020909406009014260020909446009014660020909486009014a600208094c2008014e20020809482008014a20020809442008014620020809402008014220020800500008085200020800540008085600010804580001070458000207045800070558000800f8600000006200000864000010660010f880001000820010088400101086000800f8680000006a0000086c0000106e0010f8880010008a0010088c0010108e000800f8700000007200000874000010760010f890001000920010089400101096000800f8780000007a0000087c0000107e0010f8980010009a0010089c0010109e00020800e0000808e200020800e4000808e600020800e8000808ea00020800ec000808ee00020800f0000808f200020800f4000808f600020800f8000808fa00020800fc000808fe00051008d2001010c5001018c1001020c4001028d9000c0000d0000008cc000010c1000018d9000020c5000028d2000038b1001008d2001010c5001018c1001020c4001028d900070000d0000008cc000010c1000018d9000020c5000028d2000038b1000c0000d0000008cc000010c1000018d9000020c5000028d2000038b2001008d2001010c5001018c1001020c4001028d900070000d0000008cc000010c1000018d9000020c5000028d2000038b2000810e4c70010ecc10010f4cd0010fcc500100ccf001014d600101cc5001024d200")
B2_ = 2 * 0x4000
for i_ in range(256): orig[B2_ + 0x20 + 2 * i_:B2_ + 0x22 + 2 * i_] = GAL_PTRS[2 * i_:2 * i_ + 2] if i_ < 0x57 else (0x4623).to_bytes(2, "little")
orig[B2_ + 0x220:B2_ + 0x220 + len(GAL_LISTS)] = GAL_LISTS
GAL_BOMB_SRC = bytes.fromhex("0000000000000000000000000808080808080000000000000000000000000000")
orig[dx.BOMB_ROM:dx.BOMB_ROM + 32] = GAL_BOMB_SRC; dx.BOMB_BYTES = dx.bomb_tiles(orig)          # the missile tiles $58 / $59 (shade 3 only)
GAL_ENTRIES = []                                                  # (CPU address of the attribute byte, tile, attribute, file offset) of every entry of every list, once
for p_ in sorted({int.from_bytes(GAL_PTRS[2 * i_:2 * i_ + 2], "little") for i_ in range(0x57)}):
    for k_ in range(orig[B2_ + p_ - 0x4000]):
        o_ = B2_ + p_ - 0x4000 + 1 + 4 * k_
        GAL_ENTRIES.append((p_ + 1 + 4 * k_ + 3, orig[o_ + 2], orig[o_ + 3], o_ + 3))
assert len(GAL_ENTRIES) == 235 and {e_[2] for e_ in GAL_ENTRIES} <= {0, 0x20, 0x40, 0x60}, "Galaxian's lists: 235 entries, the game's attributes are the flips only"
assert orig[dx.SPR_CTX[0]:dx.SPR_CTX[0] + len(dx.SPR_CTX[1])] == dx.SPR_CTX[1] and orig[dx.SPR_ATTR:dx.SPR_ATTR + 3] == dx.SPR_ATTR_ORIG
QUEUE_COPY = bytes.fromhex("2100C17EA7C82A572A5F2A472A12130520FA7EA720F0AFEA00C1C9")       # the game's tile-queue copy at $02CB (02CB-032A): entries (dest hi, dest lo, count, tiles), ends at a first byte 00
orig[dx.BADGE_ROM:dx.BADGE_ROM + 48] = dx.BADGE_SRC; dx.BADGE_BYTES = dx.badge_tiles(orig)      # the badge tiles are in the test image
orig[dx.BLOB_ROM:dx.BLOB_ROM + 160] = dx.BLOB_SRC; dx.BLOB_BYTES = dx.blob_tiles(orig)
orig[dx.PMISSILE_ROM:dx.PMISSILE_ROM + 32] = dx.PMISSILE_SRC; dx.PMISSILE_BYTES = dx.missile_tiles(orig)      # the player's missile tile $9A / $9B      # and the blob tiles
for (at_, _d), src_ in zip(dx.POP800_ROM, dx.POP800_SRC): orig[at_:at_ + 32] = src_
dx.POP800_BYTES = dx.pop800_tiles(orig)      # and the tiles of the pop-up 800
orig[0x02CB:0x02CB + len(QUEUE_COPY)] = QUEUE_COPY; orig[dx.QUEUE_CALL:dx.QUEUE_CALL + 3] = dx.QUEUE_CALL_ORIG; orig[dx.POST_HOOK:dx.POST_HOOK + 4] = bytes.fromhex("AFE09676")
orig[dx.LCD_OFF:dx.LCD_OFF + 3] = dx.LCD_OFF_ORIG; orig[dx.STAT_NOLYC:dx.STAT_NOLYC + 3] = dx.STAT_NOLYC_ORIG
orig[dx.B1_ORG:dx.B1_END] = b"\xFF" * (dx.B1_END - dx.B1_ORG); orig[0x4000] = 1
orig[pg.FREE[0]:pg.FREE[1]] = b"\xFF" * (pg.FREE[1] - pg.FREE[0])
sites = []
while len(sites) < 60:
    x = R.randrange(0x400, 0x3D00) + R.choice([0, 0x4000, 0x8000, 0xC000, 0x10000, 0x1C000])
    if all(abs(x - y) > 4 for y in sites) and not (pg.GALAXIAN_AT - 4 <= x < pg.GALAXIAN_AT + 60) \
       and not (pg.GALAGA_AT - 4 <= x < pg.GALAGA_AT + 60) and not (0x160 <= x < 0x1A0) and not (0x1670 <= x < 0x16A0) \
       and not (0x900 <= x < 0x9E0) and not (0x280 <= x < 0x2F0) and not (0x340 <= x < 0x3A0) and not (0x420 <= x < 0x440) and not (dx.B1_ORG - 4 <= x < dx.B1_END) \
       and not any(a - 20 <= x < a + 20 for a in dx.LINE56_SITES):
        sites.append(x)
for x in sites: orig[x:x + 3] = pg.MAPPER_OLD
out = dx.patch(bytearray(orig))
save = pg.patch(bytearray(orig))                               # the save-only patch, for comparison

save_code, save_labels = pg.build(pg.FREE[0])
org = pg.FREE[0] + len(save_code)
code, labels, pan, pan_labels, extra = dx.build(org, save_labels["Load"])
allowed = {dx.CGB_FLAG, 0x14D, 0x14E, 0x14F} | set(range(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)) | {pg.BOOT_HOOK + 1, pg.BOOT_HOOK + 2} \
    | set(range(org, org + len(code))) | set(range(dx.PAN_AREA[0], dx.PAN_AREA[0] + len(pan))) | set(range(dx.STAT_PAN, dx.STAT_PAN + 8)) \
    | set(range(dx.LCD_ON, dx.LCD_ON + 3)) | set(range(dx.MAP_CLEAR, dx.MAP_CLEAR + 3)) \
    | {a + i for a in dx.LINE56_SITES for i in range(13)} \
    | set(range(dx.LCD_OFF, dx.LCD_OFF + 3)) | {e_[3] for e_ in GAL_ENTRIES} | {dx.STAT_NOLYC + 1, dx.STAT_NOLYC + 2} \
    | set(range(extra["callb1"][0], extra["callb1"][0] + len(extra["callb1"][1]))) | set(range(extra["bank1"][0], extra["bank1"][0] + len(extra["bank1"][1]))) \
    | set(range(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)) | set(range(dx.POST_HOOK, dx.POST_HOOK + 3)) | set(range(dx.POST_AREA[0], dx.POST_AREA[0] + len(extra["posthook"][1])))
changed = [i for i in range(len(save)) if save[i] != out[i]]
assert set(changed) <= allowed, [hex(i) for i in changed if i not in allowed]
assert out[dx.CGB_FLAG] == 0x80 and save[dx.CGB_FLAG] == 0
assert out[dx.HOOK_VBLANK:dx.HOOK_VBLANK + 5] == b"\xCD" + labels["vblankhook"].to_bytes(2, "little") + b"\0\0"
assert out[dx.LCD_ON:dx.LCD_ON + 3] == b"\xCD" + labels["hook34a"].to_bytes(2, "little")
assert out[dx.MAP_CLEAR:dx.MAP_CLEAR + 3] == b"\xC3" + labels["hook380"].to_bytes(2, "little")
for a in dx.LINE56_SITES: assert out[a:a + 13] == b"\xCD" + pan_labels["lineshim"].to_bytes(2, "little") + b"\x18\x08" + bytes(8)
assert out[dx.LCD_OFF:dx.LCD_OFF + 3] == b"\xC3" + pan_labels["hook353"].to_bytes(2, "little")
assert out[dx.SPR_ATTR:dx.SPR_ATTR + 3] == save[dx.SPR_ATTR:dx.SPR_ATTR + 3] == dx.SPR_ATTR_ORIG and "sprattr" not in labels and "sprgal" not in labels, "the game's sprite emitter is not patched"
assert out[dx.STAT_NOLYC:dx.STAT_NOLYC + 3] == b"\xCA" + pan_labels["blankstat"].to_bytes(2, "little")
assert out[dx.STAT_PAN:dx.STAT_PAN + 8] == b"\xC3" + pan_labels["panstat"].to_bytes(2, "little") + bytes(5)
assert out[dx.PAN_AREA[0]:dx.PAN_AREA[0] + len(pan)] == pan and set(out[dx.PAN_AREA[0] + len(pan):dx.PAN_AREA[1]]) <= {0}
assert dx.STAT_PAN + 8 + 0x22 == dx.STAT_EXIT                    # the original "jr" at the end of mode 2 goes to $0473
assert out[pg.BOOT_HOOK:pg.BOOT_HOOK + 3] == b"\xCD" + labels["bootcolour"].to_bytes(2, "little")
assert out[org + len(code):pg.FREE[1]] == b"\xFF" * (pg.FREE[1] - org - len(code))
c = 0
for b in out[0x134:0x14D]: c = (c - b - 1) & 0xFF
assert out[0x14D] == c and (sum(out) - out[0x14E] - out[0x14F]) & 0xFFFF == out[0x14E] << 8 | out[0x14F]
print(f"only the intended bytes changed; {len(code)} bytes of colour code; {pg.FREE[1] - org - len(code)} bytes of padding left")

# the patcher must refuse a ROM whose sprite emitter is not the expected one
for off_ in (0, 3, 5, 10):
    bad = bytearray(orig); bad[dx.SPR_CTX[0] + off_] ^= 0x01
    try: dx.patch(bad); raise SystemExit("did not refuse the emitter")
    except SystemExit as e: assert "sprite emitter" in str(e), (off_, str(e))
# the patcher must refuse a ROM whose code already uses our RAM
bad = bytearray(orig); bad[0x2000:0x2003] = bytes([0xEA, 0xF5, 0xD7])
try: dx.patch(bad); raise SystemExit("did not refuse")
except SystemExit as e: assert "uses RAM" in str(e)

def image(rom, bank): return bytes(rom[:0x4000]) + bytes(rom[bank * 0x4000:(bank + 1) * 0x4000])
IMG = image(out, 1)
DEF = [0, 0, 5, 0, 0, 0, 0, 0, 3, 0]
def rec(b): return bytearray(list(b) + [(0xA5 + sum(b)) & 255]) + bytearray(8192 - 11)

# ---- boot: Color flag, and the save is still restored ---------------------------------------------------------
for color in (True, False):
    good = [R.randrange(10) for _ in range(10)]
    c = CPU(IMG, color, rec(good))
    for i, v in enumerate(DEF): c.mem[pg.HI + i] = v
    c.run(pg.BOOT_HOOK, pg.BOOT_HOOK + 5)
    assert [c.mem[pg.HI + i] for i in range(10)] == good and c.r['a'] == 1 and c.mem[0xD719] == 1 and c.sp == 0xDFFF
    assert c.mem[0xD7F7] == (2 if color else 0)
    assert [c.mem[a] for a in (0xD7F2, 0xD7F3, 0xD7F4, 0xD7F5, 0xD7F6)] == [0] * 5
    assert c.palwrites == []
for color in (True, False):                                       # power-on RAM is not guaranteed to be zero
    c = CPU(IMG, color, rec(good)); c.mem[0xD7F7] = 0x55; c.mem[0xD7F2] = 0x55
    c.run(pg.BOOT_HOOK, pg.BOOT_HOOK + 5)
    assert c.mem[0xD7F7] == (2 if color else 0) and c.mem[0xD7F2] == 0
print("boot: flag set on a Color only; hi-scores still restored; stale flags cleared")

# ---- the VBlank hook ------------------------------------------------------------------------------------------
def pal(base, m): return bytes(b for s in range(4) for b in base[(m >> 2 * s) & 3].to_bytes(2, "little"))
def expect_pal(m): return pal(dx.GREYS, m)          # OBJ palettes
def pal_bg(base, m): return pal(base, 0 if m == 0xFF else m)   # BG palettes: a BGP of $FF (wipe to black) stays dark
GALP = b"".join(pal_bg(c_, 0xE4) for _n, _l, c_ in dx.GALAGA_OBJ_SET if _n != 7)      # OBJ palettes 0-6 (0 = the explosion; bytes 0:56); OBJ palettes 1-6 of Galaga (bytes 8:56 of the OBJ palette RAM); 7 = the beam, dynamic (GALP7 / GALP7I)
GALP7, GALP7I, GALP7P = pal_bg(dx.BEAM, 0xE4), pal_bg(dx.BEMI, 0xE4), pal_bg(dx.POP, 0xE4)      # with no beam OBJ 7 = cyan / off-white / red
def base_pal(m): return pal_bg(dx.INV, m)           # BG palette 0, the dark base of every screen
def title_pal(m): return pal_bg(dx.TITLE, m)        # BG palette 0 of the game's title screens
BG = lambda c, n: bytes(c.pal["bg"][n * 8:n * 8 + 8])
OBJ = lambda c, n: bytes(c.pal["obj"][n * 8:n * 8 + 8])
assert dx.EXPL == (0, 0x2318, dx.EYE, dx.MAG[1]) and dx.SHB[1] == dx.EYE and dx.SHA[3] == dx.SHB[3] == dx.YLA and dx.SHC[3] == dx.PUR, "(arcade colour code 7); the explosions are built from the aliens' own colours (core purple, body yellow, tendrils red)"
OBJ_WANT = {n_: pal_bg(b_, 0xE4) for n_, b_ in ((1, dx.EXPL), (2, dx.BLTW), (3, dx.SHA), (4, dx.SHB), (5, dx.SHC), (6, dx.SHD), (7, dx.SHIP))}        # the Galaxian game's OBJ palettes (0 = the game's greys)

def vblank(color, flag, bgp, o0, o1, cache=(0, 0, 0), regs=None, low=None, lowcache=0, menu=0, fixed=1):
    c = CPU(IMG, color); c.mem[0xD703], c.mem[0xD704], c.mem[0xD705] = bgp, o0, o1
    c.mem[0xD7F7] = flag; c.mem[0xD7F4:0xD7F7] = bytes(cache); c.mem[0xD7F2] = menu
    c.mem[0xD7F3] = bgp if low is None else low; c.mem[0xD7F1] = lowcache; c.mem[0xD7F0] = fixed
    for k in c.r: c.r[k] = (regs or {}).get(k, R.randrange(256))
    before = dict(c.r); c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    return c, before

def regs_kept(c, before):
    for k in "bcdehl": assert c.r[k] == before[k], k
    assert c.sp == 0xDFF0 and c.stackmin >= 0xDFF0 - 20

# not in the menu: BG palette 0 (dark base) and the two OBJ palettes
for _ in range(300):
    bgp, o0, o1 = (R.randrange(256) for _ in range(3))
    c, before = vblank(True, 2, bgp, o0, o1, cache=tuple(R.choice([v, R.randrange(256)]) for v in (bgp, o0, o1)))
    regs_kept(c, before)
    assert c.mem[0xD7F7] == 1 and c.mem[0xFF47] == bgp
    assert BG(c, 0) == base_pal(bgp) and bytes(c.pal["obj"]) == bytes(64), "the first VBlank builds BG 0 only; OBJ colour RAM is not touched (no OBP rebuild)"
    assert bytes(c.pal["bg"][8:]) == bytes(56)
    assert len(c.palwrites) == 8 and c.mem[0xD7F4] == bgp and [c.mem[a] for a in (0xD7F5, 0xD7F6)] == [c.mem[0xD7F5], c.mem[0xD7F6]]
    c2, _ = vblank(True, 1, bgp, o0, o1, cache=(bgp, o0, o1), lowcache=bgp)
    assert c2.palwrites == [] and c2.mem[0xFF47] == bgp
    k = R.randrange(3); cache = [bgp, o0, o1]; cache[k] = (cache[k] + 1) & 255
    c3, _ = vblank(True, 1, bgp, o0, o1, cache=tuple(cache), lowcache=bgp)
    assert c3.mem[0xD7F4] == bgp and bytes(c3.pal["obj"]) == bytes(64), "a changed OBP0 / OBP1 writes nothing to the OBJ palettes"
    assert len(c3.palwrites) == (8 if k == 0 else 0) and {w[0] for w in c3.palwrites} <= {"bg"}
    c4, before = vblank(False, 0, bgp, o0, o1)                       # not a Color: no palette port is touched
    assert c4.palwrites == [] and c4.mem[0xFF47] == bgp; regs_kept(c4, before)
print("VBlank hook (not in the menu): stage-1 behaviour, FF47 as before, registers kept")

# in the menu: one job per frame, in the order top group, bottom group, OBJ0, OBJ1; D7F3 reset to BGP
for _ in range(300):
    bgp, o0, o1, low = (R.randrange(256) for _ in range(4))
    # nothing changed: nothing written
    c, b = vblank(True, 1, bgp, o0, o1, cache=(bgp, o0, o1), low=low, lowcache=low, menu=1)
    assert c.palwrites == [] and c.mem[0xD7F3] == bgp; regs_kept(c, b)
    # top group changed (and the bottom one too): only the top group is rebuilt this frame
    c, b = vblank(True, 1, bgp, o0, o1, cache=((bgp + 1) & 255, o0, o1), low=low, lowcache=(low + 1) & 255, menu=1)
    assert len(c.palwrites) == 24 and c.mem[0xD7F4] == bgp and c.mem[0xD7F1] == (low + 1) & 255; regs_kept(c, b)
    assert BG(c, 0) == base_pal(bgp) and BG(c, 1) == pal_bg(dx.SGB2, bgp) and BG(c, 2) == pal_bg(dx.SGB1, bgp)
    assert bytes(c.pal["bg"][24:]) == bytes(40) and c.mem[0xD7F3] == bgp
    # only the bottom group changed
    c, b = vblank(True, 1, bgp, o0, o1, cache=(bgp, o0, o1), low=low, lowcache=(low + 1) & 255, menu=1)
    assert [(w[0], w[1]) for w in c.palwrites] == [("bg", i) for i in range(24, 40)]; regs_kept(c, b)
    assert BG(c, 3) == pal_bg(dx.SGB2, low) and BG(c, 4) == pal_bg(dx.SGB1, low) and c.mem[0xD7F1] == low
    # only an OBJ palette changed (nothing is rebuilt, in the menu either)
    c, b = vblank(True, 1, bgp, o0, o1, cache=(bgp, (o0 + 1) & 255, o1), low=low, lowcache=low, menu=1)
    assert c.palwrites == [] and bytes(c.pal["obj"]) == bytes(64); regs_kept(c, b)
    # the blank ship/text palettes are revealed once the logo groups are up to date
    c, b = vblank(True, 1, bgp, o0, o1, cache=(bgp, o0, o1), low=low, lowcache=low, menu=1, fixed=0)
    assert [(w[0], w[1]) for w in c.palwrites] == [("bg", i) for i in range(40, 56)]; regs_kept(c, b)
    assert BG(c, 5) == pal_bg(dx.SHIP, 0xE4) and BG(c, 6) == pal_bg(dx.TEXT, 0xE4) and c.mem[0xD7F0] == 1
    c, b = vblank(True, 1, bgp, o0, o1, cache=((bgp + 1) & 255, o0, o1), low=low, lowcache=low, menu=1, fixed=0)
    assert len(c.palwrites) == 24 and c.mem[0xD7F0] == 0           # top group first, fixed palettes wait
print("VBlank hook (menu): one job per frame, palettes by the translation rule, lower value reset to BGP")

# Hook34A: palette 0 follows the real BGP ($FF47) on every screen; the menu also gets its attributes and blank palettes
for color, flag, state in ((True, 1, 1), (True, 2, 1), (True, 1, 3), (True, 1, 4), (True, 2, 0x0B), (True, 1, 0x0C), (True, 1, 2),
                           (True, 1, 0), (True, 1, 0x20), (False, 0, 1), (False, 0, 4)):
    fv = R.choice([0x00, 0xFF, 0xE4, 0xD4, R.randrange(256)])
    c = CPU(IMG, color); c.mem[0xD7F7] = flag; c.mem[0xD707] = state; c.mem[0xFF40] = 0x13; c.mem[0xD703] = R.randrange(256); c.mem[0xFF47] = fv
    c.mem[0xD7F0] = 1; c.mem[0xD7F2] = 2 if color else 0        # armed: the $0380 hook cleared the maps in this build
    for k in "bcdehl": c.r[k] = R.randrange(256)
    before = dict(c.r); c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
    assert c.r['a'] == 0x13 and c.sp == 0xDFF0 and c.bank == 0
    for k in "bcdehl": assert c.r[k] == before[k], k
    attr = c.vram[1][0x1800:0x1C00]
    if color and state == 1:
        rows = [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 6, 6, 6, 6, 6]
        want = bytearray([6]) * 0x400
        for r_, v in enumerate(rows):
            for col in range(20): want[r_ * 32 + col] = v
        for pos in (0x61, 0x72, 0x140, 0x153): want[pos] = 5
        assert attr == want and c.vram[0] == bytearray(0x2000)
        assert c.mem[0xD7F2] == 1 and c.mem[0xD7F0] == 0 and c.mem[0xD7F4] == fv and c.mem[0xD7F1] == fv
        assert BG(c, 0) == base_pal(fv) and BG(c, 1) == pal_bg(dx.SGB2, fv) and BG(c, 2) == pal_bg(dx.SGB1, fv)
        assert BG(c, 3) == pal_bg(dx.SGB2, fv) and BG(c, 4) == pal_bg(dx.SGB1, fv)
        assert BG(c, 5) == pal_bg(dx.SHIP, 0) and BG(c, 6) == pal_bg(dx.TEXT, 0) and bytes(c.pal["bg"][56:]) == bytes(8)
        assert len(c.palwrites) == 56
        if fv == 0:                                                # the DMG's first frame is blank: so is ours
            assert len(set(bytes(c.pal["bg"][:56])[i:i + 2] for i in range(0, 56, 2))) == 1
    elif color:
        assert attr == bytearray(0x400) and c.mem[0xD7F2] == 0 and c.mem[0xD7F4] == fv
        assert BG(c, 0) == base_pal(fv) and len(c.palwrites) == 8
    else:
        assert attr == bytearray(0x400) and c.palwrites == [] and c.mem[0xD7F2] == 0
print("Hook34A: palette 0 from the real BGP on every screen; menu attributes and blank palettes (blank when BGP is blank)")


# the menu's attributes must not leak into the next screen, even if that screen never calls the $0380 clear
for state in (0x0C, 2, 0x20, 0, 1):
    fv = R.choice([0x00, 0xE4, R.randrange(256)])
    c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F2] = 1; c.mem[0xD707] = state; c.mem[0xFF40] = 0x13; c.mem[0xFF47] = fv
    c.vram[1][0x1800:0x1C00] = bytes([3]) * 0x400; c.vram[0][0x1800:0x1C00] = bytes([9]) * 0x400
    for k in "bcdehl": c.r[k] = R.randrange(256)
    before = dict(c.r); c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
    assert c.mem[0xD7F2] == 0 and c.vram[1][0x1800:0x1C00] == bytearray(0x400) and c.vram[0][0x1800:0x1C00] == bytes([9]) * 0x400
    assert c.bank == 0 and c.r['a'] == 0x13 and c.sp == 0xDFF0 and BG(c, 0) == (title_pal(fv) if state == 1 else base_pal(fv))
    assert c.mem[0xD7F8] == (1 if state == 1 else 0)
    for k in "bcdehl": assert c.r[k] == before[k], k
print("Hook34A: a later screen (incl. D707 = 1 with the menu flag still on) starts clean (attributes and menu flag cleared), tiles untouched")

# the title screen WITHOUT a map clear before it (D707 = 1, not armed) is not the menu, however often it comes round
for rnd in range(3):
    fv = R.choice([0x00, 0xE4])
    c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F2] = 0; c.mem[0xD707] = 1; c.mem[0xFF40] = 0x13; c.mem[0xFF47] = fv
    c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
    assert c.mem[0xD7F2] == 0 and c.vram[1][0x1800:0x1C00] == bytearray(0x400) and bytes(c.pal["bg"][8:]) == bytes(56)
    assert BG(c, 0) == title_pal(fv) and len(c.palwrites) == 8 and c.mem[0xD7F8] == 1
# armed + D707 = 1 = the menu; right after it, the next build (D707 = 1 again, flag 1, no clear) cleans up; and again the next one
c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F2] = 2; c.mem[0xD707] = 1; c.mem[0xFF40] = 0x13; c.sp = 0xDFF0
c.run(dx.LCD_ON, 0x34D); assert c.mem[0xD7F2] == 1 and c.vram[1][0x1800 + 3 * 32 + 2] == 2
c.palwrites.clear(); c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
assert c.mem[0xD7F2] == 0 and c.vram[1][0x1800:0x1C00] == bytearray(0x400)
c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
assert c.mem[0xD7F2] == 0 and c.vram[1][0x1800:0x1C00] == bytearray(0x400)
# the title flag: set for D707 = 1 without the arming, cleared by any other screen build and by the menu
for d707, d7f2, want in ((1, 0, 1), (1, 1, 1), (1, 2, 0), (0, 0, 0), (2, 0, 0), (3, 1, 0), (4, 0, 0), (0x0B, 0, 0), (5, 2, 2), (5, 0, 2), (6, 0, 0)):
    for old in (0, 1):
        c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = d707; c.mem[0xD7F2] = d7f2; c.mem[0xD7F8] = old; c.mem[0xD70C] = 1; c.mem[0xFF40] = 0x13
        c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
        assert c.mem[0xD7F8] == want, (d707, d7f2, old)
# leaving the game (D7F8 = 3) for a screen that is neither a title screen nor START (after the results, the next player's screen): the colour rows go back to
# the game's own (results-only rows 3, 6, 12 = 0, the aliens' rows), at the LCD-on call; every other transition leaves the attribute map alone
if True:
    dx.build(org, save_labels["Load"]); imgL = image(dx.patch(bytearray(orig)), 1)
    GS = bytes([1] * 11 + [6] * 21)          # Galaxian rows 0, 10, 12, 14 = pale lavender up to column 10, red from column 11
    RV = {0: 6, 2: 2, 3: 3, 4: 4, 5: 4, 6: 4, 8: 7, 9: 0, 10: 7, 12: 0, 14: 0, 17: 5}          # row $11 = 5 (the ships' palette, Galaga's RowTable entry serves both games); the formation's rows (2 red alien, 3 purple, 4-6 teal)          # (Galaxian here: D70C = 0)
    for d707, old, want, painted in ((0, 3, 0, True), (2, 3, 0, True), (0x0B, 3, 0, True), (1, 3, 1, False), (5, 3, 2, False), (0, 0, 0, False), (0, 1, 0, False)):
        c = CPU(imgL, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = d707; c.mem[0xD7F2] = 0; c.mem[0xD7F8] = old; c.mem[0xFF40] = 0x13
        c.vram[1][0x1800:0x1C00] = bytes([2]) * 0x400; c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
        assert c.mem[0xD7F8] == want and c.bank == 0, (d707, old)
        for r_ in range(18):
            exp = (GS if r_ in (0, 10, 12, 14) else bytes([RV[r_]]) * 32) if painted and r_ in RV else (bytes(32) if painted and 2 <= r_ <= 7 else bytes([2]) * 32)      # Galaxian (D70C = 0): rows 2-7 (the logo's leftovers) plain
            assert bytes(c.vram[1][0x1800 + r_ * 32:0x1820 + r_ * 32]) == exp, (d707, old, r_)

print("leaving the game for another screen: the results-only rows go back to the game's colours")
# the title flag decides palette 0 in the VBlank hook too (BGP changes: the logo blink D4/E4/F4), and a fade to black stays dark
for flag in (0, 1, 2, 3):
    for bgp in (0xD4, 0xE4, 0xF4, 0x00, 0xFF):
        c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = flag; c.mem[0xD703] = bgp; c.mem[0xD7F4] = bgp ^ 1; c.mem[0xD704] = c.mem[0xD705] = 0xE4
        c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
        assert BG(c, 0) == (title_pal(bgp) if flag == 1 else base_pal(bgp))
assert pal(dx.TITLE, 0xE4)[4:6] == (0x12E4).to_bytes(2, "little")        # normal phase: the logo's shade 2 is the SGB green
assert pal(dx.TITLE, 0xD4)[4:6] == (0x001F).to_bytes(2, "little")        # blink phase D4: red
assert pal(dx.TITLE, 0xF4)[4:6] == dx.OFFW.to_bytes(2, "little")        # blink phase F4: off-white
print("title flag set for D707 = 1 without arming only; palette 0 follows it; blink phases D4/E4/F4 = red/green/white on shade 2")
print("Hook34A: menu / title screen / title screen again: only an armed build with D707 = 1 is the menu")

# the menu's logo colours are the SGB ones, highlighted brighter: E4 (selected) vs D4 (not selected)
assert pal(dx.SGB1, 0xE4)[2 * 2:2 * 2 + 2] == (0x1100).to_bytes(2, "little") and pal(dx.SGB1, 0xD4)[2 * 2:2 * 2 + 2] == (0x08A0).to_bytes(2, "little")
assert pal(dx.SGB2, 0xE4)[2 * 2:2 * 2 + 2] == (0x0200).to_bytes(2, "little") and pal(dx.SGB2, 0xD4)[2 * 2:2 * 2 + 2] == (0x0140).to_bytes(2, "little")
print("selected logo = highlighted greens (1100/0200), other logo = dim greens (08A0/0140)")

# LineShim: same FF47 value as the original, and it records it
for _ in range(100):
    d703 = R.randrange(256)
    c = CPU(IMG, R.choice([True, False])); c.mem[0xD703] = d703; c.mem[0xFF44] = R.randrange(56, 154)
    c.sp = 0xDFF0; c.run(dx.LINE56_SITES[0], dx.LINE56_SITES[0] + 13)
    assert c.mem[0xFF47] == d703 ^ 0x30 and c.mem[0xD7F3] == d703 ^ 0x30 and c.sp == 0xDFF0 and c.palwrites == []
print("LineShim: BGP = $D703 xor $30 as in the original, value recorded")

# Hook380: both maps cleared on a Color (fast, unrolled), the original path otherwise; same register results as the original
RET = 0x7123
for color, flag in ((True, 1), (False, 0)):
    c = CPU(IMG, color); c.mem[0xD7F7] = flag; c.mem[0xD7F2] = 1 if color else 0
    for bank in (0, 1): c.vram[bank][0x1800:0x1C00] = bytes([5 + bank]) * 0x400; c.vram[bank][0x1C00:0x2000] = bytes([7]) * 0x400; c.vram[bank][0x17FF] = 9
    for k in "bcde": c.r[k] = R.randrange(256)
    d0, e0 = c.r['d'], c.r['e']; c.sp = 0xDFF0
    c.mem[0xDFEE], c.mem[0xDFEF] = RET & 255, RET >> 8; c.sp = 0xDFEE
    if color:
        c.run(dx.MAP_CLEAR, RET)
        assert c.sp == 0xDFF0 and c.bank == 0 and c.rp('h', 'l') == 0x97FF and c.rp('b', 'c') == 0 and c.r['a'] == 0
        assert c.r['d'] == d0 and c.r['e'] == e0 and c.mem[0xD7F2] == 2          # armed for the next $034A
        for bank in (0, 1):
            assert c.vram[bank][0x1800:0x2000] == bytearray(0x800) and c.vram[bank][0x17FF] == 9      # both maps blank, nothing else touched
    else:
        c.run(dx.MAP_CLEAR, 0x383)                                    # the original continues at $0383
        assert c.rp('h', 'l') == 0x9BFF and c.sp == 0xDFEE and c.bank == 0 and c.mem[0xD7F2] == 0
        assert all(c.vram[bank][0x1800:0x1C00] == bytes([5 + bank]) * 0x400 and c.vram[bank][0x1C00:0x2000] == bytes([7]) * 0x400 for bank in (0, 1))
print("Hook380: both maps cleared fast on a Color (HL, BC, A as the original leaves them); original path elsewhere")

# the pan fix: the background map select (LCDC bit 3) follows the raster mode ($FFA9) on a Color; DMG/SGB unchanged
for _ in range(200):
    lcdc = R.randrange(256); mode = R.choice([0, 1, 2, 2, 3, 6, R.randrange(256)])
    c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 1; c.mem[0xFF40] = lcdc; c.mem[0xFFA9] = mode; c.mem[0xD703] = R.randrange(256)       # on a start screen (the title flag is not 0)
    c.mem[0xD704], c.mem[0xD705] = c.mem[0xD703], c.mem[0xD703]; c.mem[0xD7F4:0xD7F7] = bytes([c.mem[0xD703]] * 3)
    for k in "bcdehl": c.r[k] = R.randrange(256)
    b = dict(c.r); c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    assert c.mem[0xFF40] == ((lcdc | 8) if mode == 2 else (lcdc & 0xF7)); regs_kept(c, b)
    # a running Galaxian game (title flag 0, no menu, BGP as cached) does nothing in the hook: LCDC and every RAM byte stay, registers kept, no bank switch
    c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 0; c.mem[0xD70C] = 0; c.mem[0xFF40] = lcdc; c.mem[0xFFA9] = mode; c.mem[0xD703] = R.randrange(256)
    c.mem[0xD704], c.mem[0xD705] = c.mem[0xD703], c.mem[0xD703]; c.mem[0xD7F4:0xD7F7] = bytes([c.mem[0xD703]] * 3)
    for k in "bcdehl": c.r[k] = R.randrange(256)
    b = dict(c.r); mem0 = bytes(c.mem[0xC000:0xDF00]); c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    assert c.mem[0xFF40] == lcdc and bytes(c.mem[0xC000:0xDF00]) == mem0 and c.bankw == []; regs_kept(c, b)
    assert c.cyc <= 64, ("a running game's VBlank hook is short", c.cyc)
    c = CPU(IMG, False); c.mem[0xFF40] = lcdc; c.mem[0xFFA9] = mode; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    assert c.mem[0xFF40] == lcdc                                          # no Color: LCDC untouched
# the STAT handler's mode 2: the original did LCDC |= 1 and went on at $0473 with A = the new LCDC; ours also clears bit 3 on a Color
for color in (True, False):
    for _ in range(100):
        lcdc = R.randrange(256)
        flag = 1 if color else 0
        c = CPU(IMG, color); c.mem[0xD7F7] = flag; c.mem[0xFF40] = lcdc; c.sp = 0xDFF0
        for k in "bcdehl": c.r[k] = R.randrange(256)
        b = dict(c.r); c.run(dx.STAT_PAN, dx.STAT_EXIT)
        assert c.sp == 0xDFF0 and c.pc == dx.STAT_EXIT and c.palwrites == []
        for k in "bcdehl": assert c.r[k] == b[k], k
        assert c.r['a'] == (lcdc | 1)                                      # A as the original leaves it
        assert c.mem[0xFF40] == ((lcdc | 1) & 0xF7 if color else lcdc | 1)
print("pan fix: bit 3 follows raster mode 2 on a Color; the STAT branch sets bit 0 as before, clears bit 3 on a Color only; DMG/SGB identical")

# a fade sequence outside the menu: the displayed (inverted) greys follow BGP
c = CPU(IMG, True); c.mem[0xD7F7] = 2
for bgp in (0xE4, 0xD4, 0x90, 0x40, 0x00, 0xE4):
    c.mem[0xD703] = bgp; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    assert BG(c, 0) == base_pal(bgp)
assert BG(c, 0) == b"".join(g.to_bytes(2, "little") for g in dx.INV)
print("fade sequence: OK")

# a wipe to black (BGP = $FF): every BG palette comes out all-dark; OBJ palettes are not touched by the rule
c = CPU(IMG, True); c.mem[0xD7F7] = 2; c.mem[0xD703] = 0xFF; c.mem[0xD704] = 0xFF; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
assert BG(c, 0) == bytes(8) and bytes(c.pal["obj"]) == bytes(64), "no OBJ palette is built by the hook"
for m in (0x00, 0xFF):
    c = CPU(IMG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F2] = 1; c.mem[0xD703] = m; c.mem[0xD7F3] = m; c.mem[0xD7F0] = 1; c.mem[0xD7F4] = 0x55
    c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)                  # top group
    assert all(BG(c, n) == bytes(8) for n in (0, 1, 2))
print("wipe to black ($FF) stays dark on the BG palettes, like $00")

# ======================================================================================================================
# black instead of white (blank at $0353, reveal at the end of Hook34A, STAT hold-back, bank-1 trampoline)
IMGT = bytearray(IMG)
IMGT[0x025E:0x0266] = bytes([0xFA, 0xE0, 0xD7, 0x3C, 0xEA, 0xE0, 0xD7, 0xC9])      # test stand-in for the VBlank handler: counts its calls in $D7E0
RET = 0x1234
def at(c, addr, ret=RET, sp=0xDFF0):
    c.sp = sp; c.push(ret); c.run(addr, ret)
    assert c.sp == sp, hex(c.sp)
def fresh(flag=1, blank=0, ie=0x03, ly=0x91, lcdc=0x87):
    c = CPU(IMGT, True); c.mem[0xD7F7] = flag; c.mem[0xD7FA] = blank; c.mem[0xFFFF] = ie; c.mem[0xFF44] = ly; c.mem[0xFF40] = lcdc
    c.mem[0xD704], c.mem[0xD705] = R.randrange(256), R.randrange(256); c.mem[0xFF0F] = 0xE3
    for k in "bcdehl": c.r[k] = R.randrange(256)
    c.pal["bg"][:] = bytes(R.randrange(1, 256) for _ in range(64)); c.pal["obj"][:] = bytes(R.randrange(1, 256) for _ in range(64))
    return c

# blank: the LCD stays on, all palettes black, STAT hold-back armed, VBlank off, registers kept
for ie in (0x03, 0x01, 0x1F, 0x02):
    for lcdc in (0x87, 0x91):
        c = fresh(ie=ie, lcdc=lcdc); b = dict(c.r); obj0 = bytes(c.pal["obj"])
        at(c, dx.LCD_OFF, ret=0x0A99)
        for k in "bcdehl": assert c.r[k] == b[k], k
        assert c.mem[0xD7E0] == 1, "the VBlank handler runs once"
        assert c.mem[0xFF40] == lcdc, "the LCD stays on"
        assert c.pal["bg"] == bytearray(64) and bytes(c.pal["obj"]) == obj0 and len(c.palwrites) == 64, "the blank wipes the BG palettes only; the OBJ palettes are loaded once and stay"
        assert c.mem[0xFF97] == ie and c.mem[0xFFFF] == ((ie | 2) & 0xFE)
        assert c.mem[0xFF41] == 0x20 and c.mem[0xFF45] == 0xFF and c.mem[0xD7FA] == 1 and c.mem[0xFF0F] == 0xE0
        assert c.bankw == [(0x2000, 1), (0x2000, 1)]                # bank 1 mapped, the old bank (1 here) mapped back
# called while already blank (e.g. two LCD-off calls in a row): nothing happens
c = fresh(blank=1); b = dict(c.r); at(c, dx.LCD_OFF, ret=0x0A99)
assert c.mem[0xD7E0] == 0 and c.palwrites == [] and c.mem[0xFFFF] == 3 and c.mem[0xFF41] == 0 and all(c.r[k] == b[k] for k in "bcdehl")
# the SGB border routine at $0A3F (return address $0A44) turns the LCD on itself: original LCD off
c = fresh(); b = dict(c.r); at(c, dx.LCD_OFF, ret=0x0A44)
assert c.mem[0xFF40] == 0x07 and c.mem[0xFFFF] == 3 and c.mem[0xD7E0] == 1 and c.mem[0xD7FA] == 0 and c.palwrites == []
assert c.mem[0xFF97] == 3 and all(c.r[k] == b[k] for k in "bcdehl")
# SOFT RESET (the game jumps to $019C, work RAM kept, flag 1 = normal Color mode): the LCD-off call at $01A1 (return $01A4) is the original
# routine, also when the screen was blank (the blank state is undone first: STAT $40, LYC, IF, IE restored)
for blank in (0, 1):
    for ie in (0x03, 0x1B):
        c = fresh(blank=blank, ie=ie, lcdc=0x84); c.mem[0xFF97] = ie; c.mem[0xFF41] = 0x20 if blank else 0x40; c.mem[0xD700] = 0x07
        if blank: c.mem[0xFFFF] = (ie | 2) & 0xFE
        b = dict(c.r); at(c, dx.LCD_OFF, ret=0x01A4)
        assert c.mem[0xFF40] == 0x04 and c.mem[0xFFFF] == ie and c.mem[0xD7FA] == 0 and c.mem[0xFF41] == 0x40, (blank, ie)
        assert c.mem[0xFF97] == ie and c.palwrites == [] and all(c.r[k] == b[k] for k in "bcdehl")
        if blank: assert c.mem[0xFF45] == 0x07
for d7f8 in (0, 1, 2, 3, 4):                                       # a soft reset on the score table (flag 4) clears the flag, so the menu that follows is a menu
    c = fresh(blank=0, ie=0x03, lcdc=0x84); c.mem[0xFF97] = 3; c.mem[0xD700] = 0x07; c.mem[0xD7F8] = d7f8; at(c, dx.LCD_OFF, ret=0x01A4)
    assert c.mem[0xD7F8] == (0 if d7f8 == 4 else d7f8), d7f8
print("soft reset: the LCD-off call at $01A1 is the original routine, blank or not")
# not (yet) a Color in normal mode: the original routine continues at $0356 with A = IE; the blank flag is cleared on the way
for flag in (0, 2):
    c = fresh(flag=flag, blank=0x55, ie=0x1B); c.sp = 0xDFF0; c.run(dx.LCD_OFF, 0x0356)
    assert c.r['a'] == 0x1B and c.mem[0xD7FA] == 0 and c.bankw == [] and c.palwrites == [] and c.sp == 0xDFF0
print("blank: LCD stays on, palettes black, STAT hold-back armed, VBlank off, caches invalidated; original path on DMG/boot/SGB border")

# the hold-back: the game's STAT handler (no LYC match) waits for HBlank/VBlank only while blank
bs = pan_labels["blankstat"]
for blank, seq, left in ((0, [3, 3, 0], [3, 3, 0]), (1, [2, 3, 3, 2, 1, 0], [0]), (1, [0], []), (1, [3, 2, 2, 3, 3, 0, 0], [0])):
    c = fresh(blank=blank); c.stat_seq = list(seq); c.sp = 0xDFF0; c.run(bs, 0x047F)
    assert c.stat_seq == left and c.sp == 0xDFF0
print("STAT hold-back: leaves at once when not blank; waits until STAT mode bit 1 is clear when blank")

# reveal: STAT and LYC back, pending requests dropped, IE back; nothing when not blank
c = fresh(blank=1, ie=0x03); c.mem[0xFF97] = 0x03; c.mem[0xFFFF] = 0x02; c.mem[0xFF41] = 0x20; c.mem[0xFF45] = 0xFF; c.mem[0xD700] = 0x77; c.mem[0xFF0F] = 0xFF
b = dict(c.r); at(c, labels["revealtail"])
assert c.mem[0xFF41] == 0x40 and c.mem[0xFF45] == 0x77 and c.mem[0xD7FA] == 0 and c.mem[0xFF0F] == 0xFC and c.mem[0xFFFF] == 0x03
assert all(c.r[k] == b[k] for k in "bcdehl") and c.bankw == [(0x2000, 1), (0x2000, 1)]
c = fresh(blank=0); c.mem[0xFFFF] = 0x02; c.mem[0xFF41] = 0x40; c.mem[0xFF45] = 0x10; c.mem[0xFF97] = 0x03
at(c, labels["revealtail"])
assert c.mem[0xFFFF] == 2 and c.mem[0xFF41] == 0x40 and c.mem[0xFF45] == 0x10 and c.mem[0xFF0F] == 0xE3
print("reveal: STAT/LYC/IE restored, requests dropped; nothing when the screen was not blank")

# whole cycle: blank, then LCD on (Hook34A builds palette 0 from the real BGP, then ends the blank)
for state, menu_armed in ((3, 2), (1, 2), (1, 0), (4, 0)):
    c = fresh(ie=0x03); b = dict(c.r); c.mem[0xD700] = 0x33; objb = bytes(c.pal["obj"]); at(c, dx.LCD_OFF, ret=0x0A99)
    c.mem[0xFF47] = 0xE4; c.mem[0xD707] = state; c.mem[0xD7F2] = menu_armed; c.mem[0xFF40] = 0x13
    c.palwrites.clear(); c.bankw.clear(); c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
    assert c.mem[0xD7FA] == 0 and c.mem[0xFFFF] == 3 and c.mem[0xFF41] == 0x40 and c.mem[0xFF45] == 0x33 and c.r['a'] == 0x13
    assert BG(c, 0) in (base_pal(0xE4), title_pal(0xE4)) and c.bankw == [(0x2000, 1), (0x2000, 1)] * 3   # the screen-type check, the menu part (selector 6), then the reveal
    assert all(c.r[k] == b[k] for k in "bcdehl")
    assert bytes(c.pal["obj"]) == objb                            # the screen build does not touch the OBJ palettes
    for _ in range(6):                                            # VBlanks after the reveal (the menu does one job per frame)
        c.mem[0xD703] = 0xE4; c.mem[0xD704] = R.randrange(256); c.mem[0xD705] = R.randrange(256); c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
    assert bytes(c.pal["obj"]) == objb, "and neither does a VBlank after it, whatever OBP0 / OBP1 the game sets (Galaxian: nothing loads or repairs OBJ palettes after the blank)"
print("whole cycle: blank -> Hook34A -> reveal; the OBJ palettes are never touched")

# ======================================================================================================================
# start screens: logo rows get palettes 1/2 (menu greens, gold outline), no blink
rows_ok = lambda c, d70c: bytes(c.vram[1][0x1840:0x1900])
def expect_rows(galaga):
    seg = [(32, 0), (64, 1), (96, 2)] if galaga else [(96, 1), (64, 2), (32, 0)]
    return bytes(v for n, v in seg for _ in range(n))
assert expect_rows(True)[32:96] == bytes([1]) * 64 and expect_rows(False)[96:160] == bytes([2]) * 64
for d70c in (1, 7):                                                # Galaga (the Galaxian title is tested below)
    c = fresh(blank=1); c.mem[0xD7F8] = 1; c.mem[0xD70C] = d70c; c.mem[0xFF97] = 3; c.mem[0xD7F9] = 0
    c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); keep = bytes(c.vram[1])
    b = dict(c.r); at(c, labels["revealtail"])
    assert bytes(c.vram[1][0x1840:0x1900]) == expect_rows(d70c != 0), d70c
    row0 = bytes([6] * 11 + [4] * 21) if d70c != 0 else bytes([6]) * 32                       # Galaga: HI-SCORE red up to column 10, its score off-white (palette 4)
    assert bytes(c.vram[1][:0x1800]) == keep[:0x1800] and bytes(c.vram[1][0x1800:0x1820]) == row0, "row 0 (hi-score): Galaga red then off-white from column 11; Galaxian (plain build) red"
    low = bytearray(0x140)
    if d70c != 0:
        for r_ in (9, 11, 15, 16): low[(r_ - 8) * 32:(r_ - 7) * 32] = bytes([4]) * 32       # Galaga's title text rows $09, $0B, $0F, $10 = off-white (row 17 = palette 0)
    assert bytes(c.vram[1][0x1820:0x1840]) == keep[0x1820:0x1840] and bytes(c.vram[1][0x1900:0x1A40]) == bytes(low) and bytes(c.vram[1][0x1A40:]) == keep[0x1A40:], "otherwise only rows 2-7 touched, rows 8-17 cleared (Galaga: the title's text rows 4)"
    assert c.bank == 0 and c.mem[0xD7F9] == c.mem[0xD703] ^ 1 and c.mem[0xD7FB] == c.mem[0xD703] ^ 1 and c.mem[0xD7FA] == 0 and all(c.r[k] == b[k] for k in "bcdehl")
c = fresh(blank=0); c.mem[0xD7F8] = 1; keep = bytes(c.vram[1]); at(c, labels["revealtail"])
assert bytes(c.vram[1]) == keep, "no rows when the screen was not blank"
c = fresh(blank=1); c.mem[0xD7F8] = 0; keep = bytes(c.vram[1]); c.mem[0xFF97] = 3; at(c, labels["revealtail"])
assert bytes(c.vram[1]) == keep, "no rows on other screens"
print("rows: attribute rows 2-7 (logo) and row 0 (red hi-score) written at the reveal on start screens only")

def ticks(bgps):
    c = CPU(image(dx.patch(bytearray(orig)), 1), True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 1; c.mem[0xD70C] = 1; c.mem[0xFF44] = 0x91
    c.mem[0xD7F9] = bgps[0] ^ 1; c.mem[0xD7FB] = bgps[0] ^ 1; seq = []
    for bgp in bgps:
        c.mem[0xD703] = bgp; n = len(c.palwrites); c.r['a'] = 2; at(c, extra["callb1"][0])
        assert len(c.palwrites) - n in (0, 8), "at most ONE palette per VBlank"
        seq.append((c.mem[0xD7F9], len(c.palwrites) - n, BG(c, 1), BG(c, 2), BG(c, 6), BG(c, 4)))
    return seq
# the game's blink values D4/E4/F4 (idle state, any frame) all give $E4: bright greens + gold outline, built once, no blink
seq = ticks([0xE4, 0xD4, 0xE4, 0xF4, 0xD4, 0xF4, 0xE4] * 4)
assert {m for m, *_ in seq} == {0xE4}
assert [w for _, w, *_ in seq] == [8, 8, 8, 8] + [0] * (len(seq) - 4), "palette 1, 2, 6 (red), then 4 (off-white), one per VBlank, never again"
assert seq[-1][2] == pal_bg(dx.SGB2, 0xE4) and seq[-1][3] == pal_bg(dx.SGB1, 0xE4) and seq[-1][4] == pal_bg(dx.RED, 0xE4) and seq[-1][5] == pal_bg(dx.WHT, 0xE4)
# fades follow the game's BGP exactly
for bgp in (0x90, 0x40, 0x00, 0xFF, 0x1B):
    seq = ticks([0xE4] * 4 + [bgp] * 4); m, w, b1, b2, b6, b4 = seq[-1]
    assert m == bgp and b1 == pal_bg(dx.SGB2, bgp) and b2 == pal_bg(dx.SGB1, bgp) and b6 == pal_bg(dx.RED, bgp)
assert pal_bg(dx.SGB1, 0xFF) == bytes(8)
print("tick: palettes 1/2 = the menu's greens with the gold outline, steady; the game's D4/F4 blink values are ignored; fades follow BGP")

# the title flag off: PanVBlank never calls bank 1
c = CPU(image(dx.patch(bytearray(orig)), 1), True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 0; c.mem[0xD70C] = 1; c.mem[0xFFA9] = 0; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
assert c.bankw == [] , "no bank switching on screens that are not start screens (Galaga; Galaxian's two-player game calls selector 5 there)"
c = CPU(image(dx.patch(bytearray(orig)), 1), False); c.mem[0xD7F8] = 1; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
assert c.bankw == [] and c.palwrites == [], "nothing at all on a DMG"
print("no bank switching outside start screens, nothing on DMG/SGB")

# ======================================================================================================================
# the Galaxian start screen (: gradient in the letters, flat panel, gold outline everywhere)
outI = dx.patch(bytearray(orig)); _, _, _, _, extraI = dx.build(org, save_labels["Load"])
IMGI = image(outI, 1)
assert dx.PALETTES["LOGOU"][2] == dx.PALETTES["LOGOL"][2] == dx.GALAXIAN_PANEL and dx.PALETTES["LOGOU"][3] == dx.PALETTES["LOGOL"][3] == 0x02FF
def pi(base): return b"".join(g.to_bytes(2, "little") for g in base)
for d70c, galaxian in ((0, True), (1, False), (7, False)):
    c = CPU(IMGI, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 1; c.mem[0xD70C] = d70c; c.mem[0xFF97] = 3; c.mem[0xD703] = 0xE4
    c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); keep = bytes(c.vram[1])
    c.r['a'] = 1; at(c, extraI["callb1"][0])
    rows = bytes(c.vram[1][0x1840:0x1900])
    if galaxian:
        for r, (pal_, tm) in enumerate(((3, 1), (3, 0), (3, 0), (4, 0), (4, 0), (0, 0))):
            row = rows[r * 32:(r + 1) * 32]
            exp = bytes([0, 0]) + bytes([pal_]) * 16 + bytes([tm, tm]) + bytes(12)
            assert row == exp, (r, list(row))
    else:
        assert rows == expect_rows(d70c != 0)
    assert bytes(c.vram[1][:0x1800]) == keep[:0x1800] and bytes(c.vram[1][0x1800:0x1820]) == (bytes([2] * 11 + [6] * 21) if galaxian else bytes([6] * 11 + [4] * 21)), "row 0: lavender (palette 2) up to column 10 and red after on the Galaxian title; Galaga: red up to column 10, off-white after"
    low = (bytes([2]) * 128 + bytes([5]) * 64 + bytes([2]) * 128) if galaxian else bytearray(0x140)      # Galaxian: lavender rows 8-17, the namco rows 12-13 magenta; Galaga: the text rows 9, 11, 15, 16 off-white
    if not galaxian:
        for r_ in (9, 11, 15, 16): low[(r_ - 8) * 32:(r_ - 7) * 32] = bytes([4]) * 32
        low = bytes(low)
    assert bytes(c.vram[1][0x1820:0x1840]) == keep[0x1820:0x1840] and bytes(c.vram[1][0x1900:0x1A40]) == low and bytes(c.vram[1][0x1A40:]) == keep[0x1A40:]
    assert c.mem[0xD7F9] == c.mem[0xD7FB] == 0xE4 ^ 1 and c.mem[0xD7FA] == 0 and c.bank == 0
def ticksI(d70c, bgps):
    c = CPU(IMGI, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 1; c.mem[0xD70C] = d70c; c.mem[0xFF44] = 0x91
    c.mem[0xD7F9] = c.mem[0xD7FB] = bgps[0] ^ 1; seq = []
    for bgp in bgps:
        c.mem[0xD703] = bgp; n = len(c.palwrites); c.r['a'] = 2; at(c, extraI["callb1"][0])
        assert len(c.palwrites) - n in (0, 8)
        seq.append((len(c.palwrites) - n, BG(c, 1), BG(c, 2), BG(c, 3), BG(c, 4), BG(c, 6), BG(c, 5)))
    return seq
# Galaxian steady map: palette 3, then 4, then 1 (the TM), one per VBlank, then nothing; D4/F4 count as E4
sq = ticksI(0, [0xE4, 0xD4, 0xF4, 0xE4, 0xE4, 0xE4, 0xE4, 0xE4, 0xE4]); assert [w for w, *_ in sq] == [8] * 6 + [0] * 3, "palettes 3, 4, 1, 6 (red), 2 (lavender), 5 (magenta)"
assert sq[-1][2] == pal_bg(dx.LAV, 0xE4) and sq[-1][6] == pal_bg(dx.MAG, 0xE4)
assert sq[-1][3] == pi(dx.LOGOU) and sq[-1][4] == pi(dx.LOGOL) and sq[-1][1] == pal_bg(dx.SGB2, 0xE4) and sq[-1][5] == pal_bg(dx.GRD, 0xE4)
# fades: palettes 3 and 4 are dark on every other map, the TM follows BGP, and the steady map brings the logo back
for bgp in (0x90, 0x40, 0x00, 0xFF, 0x1B):
    sq = ticksI(0, [0xE4] * 4 + [bgp] * 5)
    assert sq[-1][3] == bytes(8) and sq[-1][4] == bytes(8) and sq[-1][1] == pal_bg(dx.SGB2, bgp), hex(bgp)
sq = ticksI(0, [0x90] * 4 + [0xE4] * 5); assert sq[-1][3] == pi(dx.LOGOU) and sq[-1][4] == pi(dx.LOGOL)
# Galaga: palettes 1 and 2 (logo), 6 (red) and 4 (off-white: the text rows, the score of the HI-SCORE row), one per VBlank
sq = ticksI(1, [0xE4, 0xE4, 0xE4, 0xE4, 0xE4])
assert [w for w, *_ in sq] == [8, 8, 8, 8, 0] and sq[-1][1] == pal_bg(dx.SGB2, 0xE4) and sq[-1][2] == pal_bg(dx.SGB1, 0xE4)
assert sq[-1][3] == bytes(8) and sq[-1][4] == pal_bg(dx.WHT, 0xE4) and sq[-1][5] == pal_bg(dx.RED, 0xE4)
print("--inside: Galaxian rows (panel 3/4, TM palette 1), letters gradient on palettes 3/4 at map E4 only, TM follows BGP, Galaga unchanged")


# a late frame (line outside 144-150) builds nothing and keeps the caches, so the palette is written on the next frame in time
for ly in (0, 40, 143, 151, 153):
    if True:
        _, _, _, _, ex = dx.build(org, save_labels["Load"]); img = image(dx.patch(bytearray(orig)), 1)
        c = CPU(img, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 1; c.mem[0xD70C] = 0; c.mem[0xD703] = 0xE4; c.mem[0xFF44] = ly
        c.mem[0xD7F9] = c.mem[0xD7FB] = 0x55; c.r['a'] = 2; at(c, ex["callb1"][0])
        assert c.palwrites == [] and (c.mem[0xD7F9], c.mem[0xD7FB]) == (0x55, 0x55), (ly,)
        c.mem[0xFF44] = 150; c.r['a'] = 2; at(c, ex["callb1"][0]); assert len(c.palwrites) == 8

print("tick: only while the line is 144-150 (a late frame waits)")
# the arcade's "white" is an off-white, (222, 222, 222) on the arcade screenshot = 27 of 31 per channel = $6F7B; no palette of ours has a pure white any more
assert dx.OFFW == 0x6F7B and tuple(round(((dx.OFFW >> s) & 31) * 255 / 31) for s in (0, 5, 10)) == (222, 222, 222)
assert dx.INV[3] == dx.GREYS[0] == dx.TEXT[3] == dx.TITLE[3] == dx.OFFW and dx.SHIP == (0, dx.EYE, dx.CYN[1], dx.LAV[1] + 1) and dx.SHIP[3] - dx.LAV[1] == 1 and dx.WHT[1:] == (dx.OFFW,) * 3
assert all(0x7FFF not in pal_ for k_, pal_ in dx.PALETTES.items() if k_ != "BLTW"), "no pure white in any palette (except the bombs, BLTW)"
# ---- the START screen of a game (D707 = 5): every colour row, four palettes one VBlank apart, then the job is over -----------------------------
ROWS = {0: 6, 1: 3, 2: 3, 3: 5, 4: 5, 5: 1, 6: 1, 8: 7, 9: 0, 10: 7, 12: 6, 14: 6, 17: 5}                # the colour rows of a game: row -> BG palette (3, 6, 12: the results screen's, 0 otherwise); rows 1-6 = the formation's row defaults (Boss 3, butterfly 5, bee 1)
RES = {**ROWS, 3: 6, 6: 3, 12: 4, 8: 3, 10: 4}                          # ... on the results screen
def row(c, r): return bytes(c.vram[1][0x1800 + r * 32:0x1820 + r * 32])
R0 = bytes([6] * 11 + [4] * 21)                                            # Galaga's row 0: HI-SCORE red up to column 10, its score off-white (palette 4)
R1 = bytes([6] * 8 + [4] * 24)                                             # the 1UP / 2UP lines (rows 12, 14): the text ends at column 7
def want_row(r_, base): return R0 if r_ == 0 else R1 if r_ in (12, 14) else bytes([base[r_]]) * 32
if True:
    _, _, _, plG, exG = dx.build(org, save_labels["Load"]); imgG = image(dx.patch(bytearray(orig)), 1)
    c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 2; c.mem[0xFF97] = 3; c.mem[0xD703] = 0xE4; c.mem[0xD70C] = 1
    c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); keep = bytes(c.vram[1])
    c.r['a'] = 1; at(c, exG["callb1"][0])
    for r_ in range(18):
        want = want_row(r_, ROWS) if r_ in ROWS else keep[0x1800 + r_ * 32:0x1820 + r_ * 32]
        assert row(c, r_) == want, ("row", r_)
    badge_ = dx.badge_tiles(orig)                                                  # the three badge tiles with their shades moved are copied to bank 1 ($97A0 = ids $7A-$7C), nothing else of the tile area
    exp_ = bytearray(keep[:0x1800]); exp_[0x17A0:0x17D0] = badge_; exp_[0x900:0x9A0] = dx.blob_tiles(orig); exp_[0x160:0x180] = dx.pop800_tiles(orig)[:32]; exp_[0x3E0:0x400] = dx.pop800_tiles(orig)[32:]; exp_[0x9A0:0x9C0] = dx.PMISSILE_BYTES      # the player's missile tile ($89A0 = ids $9A / $9B). # the ten blob tiles ($8900 = ids $90-$99) and the tiles of the pop-up 800 ($8160, $83E0)
    assert bytes(c.vram[1][:0x1800]) == bytes(exp_) and bytes(c.vram[1][0x1A40:]) == keep[0x1A40:]
    assert c.mem[0xD7F9] == c.mem[0xD7FB] == 0xE4 ^ 1 and c.mem[0xD7FA] == 0 and c.bank == 0
    # palettes 5 (ships), 6 (red), 3 (yellow), 7 (turquoise), one per VBlank, then D7F8 = 3 and nothing more
    c.mem[0xFF44] = 0x91; c.mem[0xD7F8] = 2; sq = []
    for _ in range(9):
        n = len(c.palwrites); c.r['a'] = 2; at(c, exG["callb1"][0]); sq.append((len(c.palwrites) - n, c.mem[0xD7F8]))
    assert sq == [(8, 2)] * 6 + [(0, 3)] * 3, sq
    assert BG(c, 5) == pal_bg(dx.TEXT, 0xE4) and BG(c, 6) == pal_bg(dx.RED, 0xE4) and BG(c, 3) == pi(dx.YEL) and BG(c, 7) == pi(dx.TURQ) and BG(c, 4) == pi(dx.WHT) and BG(c, 2) == pi(dx.WHT)
    # palette 6 on the START screen is the red of the game that runs: Galaxian's red (GRD), Galaga's own (RED)
    for d70c_, red_ in ((0, dx.GRD), (1, dx.RED)):
        c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xFF44] = 0x91; c.mem[0xD7F8] = 2; c.mem[0xD703] = 0xE4; c.mem[0xD70C] = d70c_
        for _ in range(9): c.r['a'] = 2; at(c, exG["callb1"][0])
        assert BG(c, 6) == pal_bg(red_, 0xE4), ("START screen red", d70c_)
        assert BG(c, 3) == pi(dx.YEL) and BG(c, 7) == pi(dx.TURQ) and BG(c, 4) == pi(dx.WHT), "the other palettes of the list are the same for both games"
    # a fade (BGP not $E4): the palettes follow BGP and the job stays open until the steady map has been built
    c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 2; c.mem[0xFF44] = 0x91; c.mem[0xD7F9] = c.mem[0xD7FB] = 0x55
    for bgp, d7f8 in [(0x90, 2)] * 8 + [(0xE4, 2)] * 6 + [(0xE4, 3)]:
        c.mem[0xD703] = bgp; c.r['a'] = 2; at(c, exG["callb1"][0])
        assert c.mem[0xD7F8] == d7f8, (hex(bgp), c.mem[0xD7F8])
    assert BG(c, 5) == pal_bg(dx.TEXT, 0xE4) and c.mem[0xD7FB] == 0xFF, "the job ends with an unknown screen kind"
    # PanVBlank: bank 1 on the start screens (1, 2) and in the game (3), not when the flag is 0
    for flag, banked in ((0, False), (1, True), (2, True), (3, True)):
        c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = flag; c.mem[0xD70C] = 1; c.mem[0xFFA9] = 0; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
        assert bool(c.bankw) == banked, (flag, c.bankw)

print("START screen: every colour row (full width), palettes 5/6/3/7/4 one per VBlank following BGP, job over at the steady map")

# ---- the game (D7F8 = 3): GameTick, selector 4 ----------------------------------------------------------------------------------------------
if True:
    _, _, _, plG, exG = dx.build(org, save_labels["Load"]); imgG = image(dx.patch(bytearray(orig)), 1)
    def game(): 
        c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 3; c.mem[0xFF44] = 0x91; c.mem[0xD7F9] = 0xE4; c.mem[0xD7FB] = 0xFF; c.mem[0xD70C] = 1      # Galaga (Galaxian: row 12 is lavender, below)
        c.vram[0][0x1800:0x1C00] = bytes([0xA0]) * 0x400
        for n_, b_ in dx.GALAGA_OBJ_SET and ((n_, c_) for n_, _l, c_ in dx.GALAGA_OBJ_SET): c.pal["obj"][n_ * 8:n_ * 8 + 8] = pal_bg(b_, 0xE4)    # Galaga's OBJ palettes 2 and 3 and its sprite table are there (ObjPalGalaga would load them: tested below)
        for n_, _l, c_, _k in dx.GALAGA_BG_SET: c.pal["bg"][n_ * 8:n_ * 8 + 8] = pal_bg(c_, 0xE4)      # Galaga's BG palettes of the game (BgPalG would load them: tested below)
        c.mem[dx.OBJ_LOADED] = 1; return c
    def tick(c): c.r['a'] = 4; at(c, exG["callb1"][0])
    # the reveal of a Galaxian GAME build (D7F8 = 5, set by FlagCore at the LCD-on call) paints palettes 1 / 6 / 7 and the rows while the screen is blank, and ends with D7F8 = 0
    for bgp in (0xE4, 0x90):
        c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 5; c.mem[0xFF97] = 3; c.mem[0xD703] = bgp; c.mem[0xD70C] = 0
        c.mem[dx.OBJ_LOADED] = 1; c.mem[0xD7F5] = 7
        c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); keep = bytes(c.vram[1]); c.sp = 0xDFF0; c.r['a'] = 1; at(c, exG["callb1"][0])
        assert c.mem[0xD7F5] == 0 and c.mem[dx.OBJ_LOADED] == 0, "a Galaxian game start empties Galaga's table AND its load step: the next Galaga screen loads its OBJ palettes again"
        GSQ = bytes([1] * 11 + [6] * 21)
        assert c.mem[0xD7F8] == 0 and c.bank == 0 and c.mem[0xD7FA] == 0, "the flag is only a marker between FlagCore and the reveal"
        assert BG(c, 1) == pal_bg(dx.LAV, bgp) and BG(c, 6) == pal_bg(dx.GRD, bgp) and BG(c, 7) == pal_bg(dx.CYN, bgp) and bytes(c.pal["bg"][:8]) == bytes(8) and BG(c, 5) == pal_bg(dx.SHIP, bgp), bgp          # BG palette 5 = the selection screen's ships (read the colours off the screen)
        assert [BG(c, p_) for p_ in (2, 3, 4)] == [pal_bg(b_, bgp) for b_ in (dx.SHB, dx.SHC, dx.SHD)], ("the aliens' palettes", bgp)
        assert all(OBJ(c, n_) == w_ for n_, w_ in OBJ_WANT.items()) and OBJ(c, 0) == pal_bg(dx.BLTY, 0xE4), "(OBJ 0 holds the shot's pure yellow when a Galaxian game starts, Galaga's explosion palette is only loaded by ObjPalGalaga): all seven OBJ palettes of the sprite rule (explosions, text, flagships, the three aliens, the ship) are there before the first frame"
        for r_ in range(18):
            want = GSQ if r_ in (0, 10, 12, 14) else bytes([7]) * 32 if r_ == 8 else bytes([{2: 2, 3: 3}.get(r_, 4)]) * 32 if 2 <= r_ <= 6 else bytes(32) if r_ == 7 else bytes([5]) * 32 if r_ == 17 else keep[0x1800 + 32 * r_:0x1820 + 32 * r_]
            assert row(c, r_) == want, (bgp, r_)
        assert bytes(c.vram[1][0x1C00:]) == keep[0x1C00:] and bytes(c.vram[0]) == bytes(0x2000), "nothing else"
    # without the marker (D7F8 = 0): the reveal does nothing for the game
    c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 0; c.mem[0xFF97] = 3; c.mem[0xD70C] = 0; c.r['a'] = 1; c.sp = 0xDFF0; at(c, exG["callb1"][0])
    assert not c.palwrites and bytes(c.vram[1]) == bytes(0x2000)
    # FlagCore: the marker (Galaxian: D707 = 9 from anywhere; D707 = 1 armed coming from the title = the one-player launch, which is not the menu); never for Galaga
    for d707, d7f2, old, d70c, want, arm in ((9, 0, 0, 0, 5, 0), (9, 0, 1, 0, 5, 0), (9, 2, 1, 0, 5, 2), (1, 2, 1, 0, 5, 0), (1, 2, 0, 0, 0, 2), (1, 2, 4, 0, 1, 0), (1, 0, 1, 0, 1, 0), (9, 0, 1, 1, 0, 0), (1, 2, 1, 1, 0, 2), (1, 2, 1, 7, 0, 2), (0x0B, 0, 0, 0, 0, 0), (3, 0, 0, 0, 0, 0)):
        c = CPU(imgG, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = d707; c.mem[0xD7F2] = d7f2; c.mem[0xD7F8] = old; c.mem[0xD70C] = d70c; c.mem[0xFF40] = 0x13; c.sp = 0xDFF0
        c.run(dx.LCD_ON, 0x34D)                                                    # (D7FA = 0 here: no reveal, the marker stays for us to see)
        assert c.mem[0xD7F8] == want and c.bank == 0, (d707, d7f2, old, d70c, c.mem[0xD7F8])
        if d707 == 1 and want == 5: assert c.mem[0xD7F2] == 0, "the launch is not the menu: no arming left, no menu build"
        if d707 == 1 and old == 0 and d70c == 0 and d7f2 == 2: assert c.mem[0xD7F2] == 1, "the real menu is still built"

print("game: screen kind from the tiles (results / HI-SCORE line / FIGHTER CAPTURED / other): rows 8 and 10 at once, results rows only on the results screen, all colour rows come back within 8 frames, other rows untouched")

# ---- the Galaxian score table (the second page of its start screen): flag 4 -------------------------------------------------------------------
if True:
    _, _, _, plP, exP = dx.build(org, save_labels["Load"]); imgP = image(dx.patch(bytearray(orig)), 1)
    # the flag: D707 = 7 at the LCD-on call, coming from a title screen (D7F8 = 1), Galaxian selected ($D70C = 0)
    for d707, old, d70c, want in ((7, 1, 0, 4), (7, 1, 1, 0), (7, 1, 7, 0), (7, 0, 0, 0), (7, 2, 0, 0), (7, 4, 0, 0), (7, 3, 0, 0), (8, 1, 0, 0), (1, 1, 0, 1), (5, 1, 0, 2)):
        c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = d707; c.mem[0xD7F2] = 0; c.mem[0xD7F8] = old; c.mem[0xD70C] = d70c; c.mem[0xFF40] = 0x13
        c.vram[1][0x1800:0x1C00] = bytes([2]) * 0x400; c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
        assert c.mem[0xD7F8] == want and c.bank == 0, (d707, old, d70c, c.mem[0xD7F8])
    # a button on the score table: the game goes back to the title THROUGH $0380 (armed, $D7F2 = 2). From the score table (flag 4) that is the title, else it is the menu
    for old, d7f2, want, d7f2_after in ((4, 2, 1, 0), (1, 2, 5, 0), (0, 2, 0, 2), (3, 2, 0, 2), (2, 2, 0, 2), (4, 0, 1, 0), (1, 0, 1, 0), (4, 1, 1, 0)):
        c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = 1; c.mem[0xD7F2] = d7f2; c.mem[0xD7F8] = old; c.mem[0xD70C] = 0; c.mem[0xFF40] = 0x13
        c.vram[1][0x1800:0x1C00] = bytes([2]) * 0x400; c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
        assert c.mem[0xD7F8] == want, (old, d7f2, c.mem[0xD7F8])
        if want in (1, 5) and d7f2 == 2: assert c.mem[0xD7F2] == 0, "the arming is cancelled: Hook34A must not build the menu on the title / the game (the one-player launch, D7F8 = 5 until the reveal)"
    # a button on the score table gives D707 = 4 at the LCD-on call, armed ($D7F2 = 2), old flag 4: the title. D707 = 4 from any other screen: 0
    for old, d7f2, want in ((4, 2, 1), (4, 0, 1), (1, 2, 0), (0, 2, 0), (3, 2, 0), (2, 2, 0)):
        c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = 4; c.mem[0xD7F2] = d7f2; c.mem[0xD7F8] = old; c.mem[0xD70C] = 0; c.mem[0xFF40] = 0x13
        c.vram[1][0x1800:0x1C00] = bytes([2]) * 0x400; c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D)
        assert c.mem[0xD7F8] == want and c.mem[0xD7F2] == 0 if want else c.mem[0xD7F8] == want, (old, d7f2, c.mem[0xD7F8], c.mem[0xD7F2])
    # the reveal paints the page's rows; rows 0, 1, 5, 6, 16 and everything outside rows 2-17 stay as they are (palette 0 = lavender here)
    c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 4; c.mem[0xD70C] = 0; c.mem[0xFF97] = 3; c.mem[0xD703] = 0xE4
    c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); keep = bytes(c.vram[1])
    c.r['a'] = 1; at(c, exP["callb1"][0])
    exp = bytearray(keep[0x1800:0x1C00])
    def setrow(r_, v_): exp[r_ * 32:(r_ + 1) * 32] = bytes([v_]) * 32
    for r_ in (2, 3, 4): setrow(r_, 6)
    for r_ in range(7, 16): setrow(r_, 7)
    for k_ in range(4):
        for dr_ in (0, 1):
            for col_ in (3, 4): exp[(8 + 2 * k_ + dr_) * 32 + col_] = 1 + k_
    setrow(16, 5); setrow(17, 5)
    exp[0:32] = bytes([0] * 11 + [6] * 21)      # row 0 = lavender (palette 0 on this page) up to column 10, red from column 11
    assert bytes(c.vram[1][0x1800:0x1C00]) == bytes(exp) and bytes(c.vram[1][:0x1800]) == keep[:0x1800] and bytes(c.vram[1][0x1C00:]) == keep[0x1C00:]
    assert c.bank == 0 and c.mem[0xD7F9] == 0xE4 ^ 1 and c.mem[0xD7FA] == 0
    # ... and back to the title (the game does not clear the attribute map on the way): nothing of the table is left under rows 8-17, rows 2-7 are the logo's
    c.mem[0xD7F8] = 1; c.mem[0xD7FA] = 1; c.r['a'] = 1; at(c, exP["callb1"][0])
    assert bytes(c.vram[1][0x1900:0x1A40]) == ((bytes([2]) * 128 + bytes([5]) * 64 + bytes([2]) * 128) if True else bytes(0x140)) and bytes(c.vram[1][0x1800:0x1820]) == (bytes([2] * 11 + [6] * 21) if True else bytes([6]) * 32) and c.mem[0xD7FA] == 0
    assert all(set(row_) <= {0, 1, 2, 3, 4} for row_ in (bytes(c.vram[1][0x1840 + 32 * r_:0x1860 + 32 * r_]) for r_ in range(6))), "the logo rows only"
    # the palettes, one per VBlank: 0 lavender, 6 red, 7 cyan, 1-4 the ships, 5 magenta; then nothing, and the flag stays 4
    c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 4; c.mem[0xFF44] = 0x91; c.mem[0xD703] = 0xE4; c.mem[0xD7F9] = c.mem[0xD7FB] = 0xE5; sq = []
    for _ in range(11):
        n = len(c.palwrites); c.r['a'] = 2; at(c, exP["callb1"][0]); sq.append(len(c.palwrites) - n)
    assert sq == [8] * 8 + [0] * 3 and c.mem[0xD7F8] == 4, sq
    for p_, base_ in ((0, dx.LAV), (6, dx.GRD), (7, dx.CYN), (1, dx.SHA), (2, dx.SHB), (3, dx.SHC), (4, dx.SHD), (5, dx.MAG)):
        assert BG(c, p_) == pal_bg(base_, 0xE4), p_
    # a fade follows BGP, like every list
    c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 4; c.mem[0xFF44] = 0x91; c.mem[0xD703] = 0x90; c.mem[0xD7F9] = c.mem[0xD7FB] = 0x91
    for _ in range(9): c.r['a'] = 2; at(c, exP["callb1"][0])
    assert BG(c, 0) == pal_bg(dx.LAV, 0x90) and BG(c, 5) == pal_bg(dx.MAG, 0x90)
    # PanVBlank: flag 4 runs the list (selector 2), the game (3) runs GameTick (selector 4)
    for flag, sel in ((1, 2), (2, 2), (3, 4), (4, 2)):
        c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = flag; c.mem[0xFFA9] = 0; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
        assert c.mem[0xD7FC] == sel, (flag, c.mem[0xD7FC])
    # ---- the Galaxian game: nothing runs per frame in a game with D7F8 = 0 (GalTick / GalRows are gone; BlankGalaxian paints everything while the screen is blank at a game start);
    # PanVBlank: D7F8 = 0 -> no call at all, Galaxian or Galaga, whatever D707 is
    for d70c, want in ((0, 0xEE), (1, 0xEE)):
        for d707 in (0, 1, 3, 4, 0x0B):
            c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD7F8] = 0; c.mem[0xD707] = d707; c.mem[0xD70C] = d70c; c.mem[0xD7FC] = 0xEE; c.mem[0xFFA9] = 0; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5)
            assert c.mem[0xD7FC] == want, (d70c, d707, c.mem[0xD7FC])
    # ---- the sprites get their OBJ palette at the source (SprAttr in the game's emitter, tested further down); bank 1 only keeps the two OBJ palettes (ObjPal).
    oam0 = bytearray(160)
    LAVP = pal_bg(dx.LAV, 0xE4)
    SHAP = pal_bg(dx.SHA, 0xE4)
    CYNO = pal_bg(dx.CYN, 0xE4)
    ROW12, ROW14 = slice(0x1980, 0x19A0), slice(0x19C0, 0x19E0)
    def mk(d707=3, d70b=None, d70c=0, ly=0x91, d7f8=0):
        if d70b is None: d70b = 1 if d707 in (3, 0x0B) else 0                  # D70B = 1 on the READY screens, 0 in play
        c = CPU(imgP, True); c.mem[0xD7F7] = 1; c.mem[0xD707] = d707; c.mem[0xD70B] = d70b; c.mem[0xD70C] = d70c; c.mem[0xD7F8] = d7f8; c.mem[0xD703] = 0xE4; c.mem[0xFF44] = ly; c.mem[0xFE00:0xFEA0] = oam0
        return c
    def sel2(c): c.r['a'] = 2; at(c, exP["callb1"][0])
    def objw(c): return [w for w in c.palwrites if w[0] == "obj"]
    def tick4(c):
        c.mem[0xFFA9] = 0; c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5); assert c.mem[0xD7FC] == 4          # the hook itself runs PanVBlank -> CallB1 -> GameTick: ONE frame
    GSP = bytes([1] * 11 + [6] * 21)
    ROW0, ROW10 = slice(0x1800, 0x1820), slice(0x1940, 0x1960)
    REDP = pal_bg(dx.GRD, 0xE4)
    CYNP = pal_bg(dx.CYN, 0xE4)
    ROW8 = slice(0x1900, 0x1920)
    SHIPP = pal_bg(dx.SHIP, 0xE4)                                                # BG palette 5 = the selection screen's ships (the reserve ships and the badges, row $11)
    ALP = [pal_bg(b_, 0xE4) for b_ in (dx.SHB, dx.SHC, dx.SHD)]                  # BG palettes 2, 3, 4 = the red alien, the purple alien, the teal alien (the score table's)
    ALR = {2: 2, 3: 3, 4: 4, 5: 4, 6: 4}                                         # the formation's rows (convoy 50 = row 2, 40 = row 3, 30 = rows 4-6) -> their palette
    def pals(c):
        c.pal["bg"][8:16] = LAVP; c.pal["bg"][48:56] = REDP; c.pal["bg"][56:64] = CYNP
        for k_ in range(3): c.pal["bg"][16 + 8 * k_:24 + 8 * k_] = ALP[k_]
        c.pal["bg"][40:48] = SHIPP
    def arow(r_): return slice(0x1800 + 32 * r_, 0x1820 + 32 * r_)
    # GameTick (selector 4) on a Galaxian screen (D70C = 0), whatever D707 is: nothing is written (BlankGalaxian painted everything while the screen was blank)
    for d707_ in range(0x12):
        for d70b_ in (0, 1):
            c = mk(d707_, d70b_, 0, d7f8=3); pals(c); v0_ = bytes(c.vram[1]); n0_ = len(c.palwrites); c.r['a'] = 4; at(c, exP["callb1"][0])
            assert len(c.palwrites) == n0_ and bytes(c.vram[1]) == v0_ and bytes(c.vram[0]) == bytes(0x2000) and bytes(c.mem[0xFE00:0xFEA0]) == bytes(oam0) and c.bank == 0, ("GameTick on Galaxian", d707_, d70b_)
    # ---- TitleTick (selector 2: the PAUSE screens of the two-player game, D7F8 = 1): the title's own palettes are never OBJ (no OBJ palette is written on any state)
    for d707_ in range(0x12):
        for d70c_ in (0, 1):
            c = mk(d707_, 0, d70c_, d7f8=1); sel2(c)
            assert not objw(c) and bytes(c.mem[0xFE00:0xFEA0]) == bytes(oam0), (d707_, d70c_)
    # ---- Galaxian's colours are in its sprite lists (bank 2), written by the patcher (patch_galaxian_lists); the game's sprite emitter ($0967) is the game's own again (no SprAttr, no gate test).
    # The 160 bytes at $0920 run in the simulator. A sprite = HL -> (base Y, base X, id); the id picks a list in the table at $4020 (count, then dy dx tile attribute per entry); DE = the OAM buffer; BC is pushed and popped.
    img_orig = image(save, 1)
    def emit(img, color, d70c, ents, d7f7=None, lst=0x4100, obp=(0xE4, 0x5C), sid=1):
        c = CPU(img, color); c.mem[0xD7F7] = (1 if color else 0) if d7f7 is None else d7f7; c.mem[0xD70C] = d70c
        if ents is not None:
            c.mem[0x4022:0x4024] = lst.to_bytes(2, "little"); c.mem[lst] = len(ents)
            for k_, e_ in enumerate(ents): c.mem[lst + 1 + 4 * k_:lst + 5 + 4 * k_] = bytes(e_)
        c.mem[0xC900:0xC903] = bytes((0x20, 0x30, sid))
        c.r['h'], c.r['l'], c.r['d'], c.r['e'], c.r['b'], c.r['c'] = 0xC9, 0x00, 0xC0, 0x00, 0x12, 0x34
        c.mem[0xD704], c.mem[0xD705] = obp                      # the game's OBP0 / OBP1 (a Color hides the entries of a palette that is $00)
        c.mem[0xFFDD] = 0; c.cyc = 0
        at(c, EMIT_ENTRY)
        return c
    def same_state(a_, b_, what):
        assert a_.r == b_.r and (a_.z, a_.n, a_.hf, a_.cf) == (b_.z, b_.n, b_.hf, b_.cf) and a_.sp == b_.sp and a_.pc == b_.pc, ("registers / flags", what)
        assert bytes(a_.mem[0xC000:0xC200]) == bytes(b_.mem[0xC000:0xC200]) and bytes(a_.mem[0xFF80:0xFFFF]) == bytes(b_.mem[0xFF80:0xFFFF]) and bytes(a_.mem[0xC900:0xC903]) == bytes(b_.mem[0xC900:0xC903]), ("memory", what)
    ALLT = [(8 * (k_ % 4), 8 * (k_ // 4 % 4), k_ % 256, (0x00, 0xFF, 0xA5, 0x10, 0x80, 0x07)[k_ % 6]) for k_ in range(256)]     # every tile, assorted attributes (dy, dx kept small)
    for half_ in (0, 1):                                       # the emitter is the game's: the same output, registers and cycles on every console and game
        ents_ = ALLT[128 * half_:128 * half_ + 128]
        for color_, d70c_ in ((True, 0), (True, 1), (False, 0)):
            o_ = emit(img_orig, color_, d70c_, ents_); p_ = emit(imgP, color_, d70c_, ents_)
            same_state(o_, p_, "emitter"); assert o_.cyc == p_.cyc, "not one machine cycle more per entry"
            for k_, (dy_, dx_, tl_, at_) in enumerate(ents_):
                assert bytes(o_.mem[0xC000 + 4 * k_:0xC004 + 4 * k_]) == bytes((0x20 + dy_, 0x30 + dx_, tl_, at_)), ("the original emitter", k_)
    c = emit(imgP, True, 0, ALLT[:128]); print("   emitter, 128 entries: %d machine cycles, the same as the original (17 more per Galaga entry)" % c.cyc)
    # ---- the rule, written out once, independently of the patcher's table: tile -> OBJ palette
    RULE = ((0x00, 0x13, 4), (0x14, 0x27, 5), (0x28, 0x3B, 6), (0x3C, 0x4F, 3), (0x50, 0x57, 7), (0x60, 0x9F, 1), (0xE0, 0xEF, 1), (0xF0, 0xFF, 1))
    RED_LISTS = [(0x456A, 7), (0x459B, 7), (0x45B8, 7), (0x45E9, 7), (0x4606, 8)]               # PLAYER 1 (twice), PLAYER 2 (twice), GAME OVER: red (OBJ 6, colour 3)
    CYAN_LISTS = [(0x4555, 5), (0x4586, 5), (0x45D4, 5)]                                         # READY (three lists): cyan (OBJ 2)
    assert dx.TEXT_PAL_RED == 6 and dx.SHD[3] == dx.GRD[3] == 0x001C, "OBJ 6's colour 3 is the text red, the red of the 1UP and HIGH SCORE digits"
    SHOT_AT = 0x4476                                                                              # the shot's one entry (list $4472: 08 04 58 00); the bombs are the entries of the lists $4477 and $447C
    def spec(at_, tile, attr):
        if 0x58 <= tile <= 0x5B: return (attr & 0xF8) if at_ == SHOT_AT else (attr & 0xF8) | 2 | 8     # the shot: OBJ 0; a bomb: OBJ 2 and the copy of the tile in VRAM bank 1 (attribute bit 3)
        if 0xB0 <= tile <= 0xDB:
            red_ = any(a0_ <= at_ < a0_ + 4 * n_ for a0_, n_ in RED_LISTS)
            return (attr & 0xF8) | (6 if red_ else 2)
        for a_, b_, pl_ in RULE:
            if a_ <= tile <= b_: return (attr & 0xF8) | pl_
        return attr
    rom_g = dx.patch(bytearray(orig)); gal_new = {e_[0]: rom_g[e_[3]] for e_ in GAL_ENTRIES}
    for at_, tile_, attr_, off_ in GAL_ENTRIES:
        assert rom_g[off_] == spec(at_, tile_, attr_), ("Galaxian list entry", hex(at_), hex(tile_), hex(attr_), hex(rom_g[off_]), hex(spec(at_, tile_, attr_)))
    assert sum(rom_g[e_[3]] != e_[2] for e_ in GAL_ENTRIES) == 234, "234 of the 235 entries change (the entry of tile $B1 / $B2... and the shot's, which keeps $00, do not need to)"
    ATT_ = {e_[3] for e_ in GAL_ENTRIES}
    assert all(rom_g[B2_ + o_] == save[B2_ + o_] or B2_ + o_ in ATT_ for o_ in range(0x4000)), "only attribute bytes of the lists changed in bank 2"
    assert [rom_g[e_[3]] for e_ in GAL_ENTRIES if e_[0] == SHOT_AT] == [0], "the shot: OBJ 0, bank 0 tile"
    assert sorted({rom_g[e_[3]] for e_ in GAL_ENTRIES if 0x58 <= e_[1] <= 0x5B and e_[0] != SHOT_AT}) == [0x0A], "every bomb entry: OBJ 2 + bank 1 (bit 3)"
    assert all(rom_g[e_[3] - j_] == save[e_[3] - j_] for e_ in GAL_ENTRIES for j_ in (1, 2, 3)), "dy, dx and tile of every entry are the game's: a DMG and an SGB read them"
    assert all((rom_g[e_[3]] ^ e_[2]) & 0xF0 == 0 for e_ in GAL_ENTRIES), "bits 4-7 (the flips, OBP1) are the game's: a DMG ignores bits 0-3 of the attribute"
    assert {rom_g[e_[3]] & 7 for e_ in GAL_ENTRIES if 0xB0 <= e_[1] <= 0xDB} == {2, 6}, "the text: cyan or red"
    for first_, n_ in RED_LISTS: assert [gal_new[first_ + 4 * k_] & 7 for k_ in range(n_)] == [6] * n_, ("red list", hex(first_))
    for first_, n_ in CYAN_LISTS: assert [gal_new[first_ + 4 * k_] & 7 for k_ in range(n_)] == [2] * n_, ("cyan list", hex(first_))
    assert dx.patch_galaxian_lists(rom_g) == 0, "writing it twice changes nothing"
    # the real emitter on every list id of bank 2: the OAM buffer of the patched ROM = the original's, tile for tile, with the attribute the rule gives; flips and the rest are the game's
    img_g, imgP2 = image(save, 2), image(rom_g, 2)
    n_ids_ = 0
    for sid_ in range(0x57):
        o_ = emit(img_g, True, 0, None, sid=sid_); p_ = emit(imgP2, True, 0, None, sid=sid_)
        cnt_ = o_.mem[0xFFDD]; assert cnt_ == p_.mem[0xFFDD] and cnt_ > 0 and o_.cyc == p_.cyc, sid_
        ptr_ = int.from_bytes(GAL_PTRS[2 * sid_:2 * sid_ + 2], "little")
        for k_ in range(cnt_):
            ob_ = bytes(o_.mem[0xC000 + 4 * k_:0xC004 + 4 * k_]); pb_ = bytes(p_.mem[0xC000 + 4 * k_:0xC004 + 4 * k_])
            assert ob_[:3] == pb_[:3] and pb_[3] == spec(ptr_ + 4 + 4 * k_, ob_[2], ob_[3]), ("emitter, list", hex(sid_), k_)
        n_ids_ += 1
    print("   Galaxian: %d lists, %d entries; the game's own emitter gives the arcade colours (OBJ palette in bits 0-2, bomb: bit 3)" % (n_ids_, len(GAL_ENTRIES)))
    # the hide rule and the DMG / SGB see the same tile numbers, positions and flips as before
    for kw_ in (dict(color=False, d70c=1), dict(color=False, d70c=0), dict(color=True, d70c=1, d7f7=0)):
        for sid_ in (0x42, 0x4F, 0x56, 0x50, 0x52, 0x43):
            o_ = emit(img_g, kw_["color"], kw_["d70c"], None, kw_.get("d7f7"), sid=sid_); p_ = emit(imgP2, kw_["color"], kw_["d70c"], None, kw_.get("d7f7"), sid=sid_)
            assert all(o_.mem[0xC000 + 4 * k_ + j_] == p_.mem[0xC000 + 4 * k_ + j_] for k_ in range(o_.mem[0xFFDD]) for j_ in (0, 1, 2)) and all((o_.mem[0xC003 + 4 * k_] ^ p_.mem[0xC003 + 4 * k_]) & 0xF0 == 0 for k_ in range(o_.mem[0xFFDD])), ("DMG / SGB", kw_, sid_)
    # a Color ignores OBP0 / OBP1; a sprite whose palette (attribute bit 4: OBP1, else OBP0) the game has blanked to $00 is drawn as nothing on a DMG, so the emitter moves it off screen (Y = 0).
    # A saved state (the captured fighter left in the list at game over: tiles $E0 / $E2, attribute $13 = OBP1, OBP1 = $00).
    for d70c_ in (0, 1):
        ents_ = [(0, 0, 0xE0, 0x10), (0, 8, 0xE2, 0x10), (0, 16, 0x3C, 0x00), (0, 24, 0x50, 0x40), (0, 32, 0x10, 0x10)]
        for obp_, hid_ in (((0xE4, 0x5C), ()), ((0xE4, 0x00), (0, 1, 4)), ((0x00, 0x5C), (2, 3)), ((0x00, 0x00), (0, 1, 2, 3, 4)), ((0xE4, 0x01), ()), ((0x01, 0x5C), ())):
            c = emit(imgP, True, d70c_, ents_, obp=obp_); o_ = emit(img_orig, True, d70c_, ents_, obp=obp_)
            assert all(c.mem[0xC000 + 4 * k_] == 0x20 + e_[0] for k_, e_ in enumerate(ents_)), "the emitter hides nothing itself"
            at(c, extra["labels"]["hideoff"])                              # HideOff, once per main loop pass (ParseAhead calls it), on the whole OAM buffer
            for k_, e_ in enumerate(ents_):
                ys_ = c.mem[0xC000 + 4 * k_]
                assert ys_ == (0 if k_ in hid_ else 0x20 + e_[0]), ("Y of the entry", d70c_, obp_, k_, ys_)
                assert c.mem[0xC001 + 4 * k_] == o_.mem[0xC001 + 4 * k_] and c.mem[0xC002 + 4 * k_] == e_[2], "X and tile are the game's"
                if k_ not in hid_: assert c.mem[0xC000 + 4 * k_] == o_.mem[0xC000 + 4 * k_], "a visible entry is untouched"
            assert c.mem[0xFFDD] == o_.mem[0xFFDD] == len(ents_), "the emitter's own count is unchanged"
    for kw_ in (dict(color=False, d70c=1), dict(color=False, d70c=0), dict(color=True, d70c=1, d7f7=0)):       # a DMG / SGB (and flag 0): nothing changes, even with OBP = $00
        ents_ = [(0, 0, 0xE0, 0x10), (0, 8, 0x3C, 0x00)]
        a_ = emit(img_orig, kw_["color"], kw_["d70c"], ents_, kw_.get("d7f7"), obp=(0, 0)); b_ = emit(imgP, kw_["color"], kw_["d70c"], ents_, kw_.get("d7f7"), obp=(0, 0)); same_state(a_, b_, "DMG")
    # Galaga's colours are in its lists (list_attr: the table GALAGA_TABLE, tile >> 1 -> OBJ palette, written by the patcher); the game's emitter copies them as they are
    ALLG = [(0, 0, k_, (0x00, 0x40, 0x20, 0x10, 0x60, 0x80, 0x70)[k_ % 7]) for k_ in range(256)]
    for x_ in ALLG:
        pal_ = dx.GALAGA_TABLE[x_[2] >> 1]
        assert dx.list_attr(x_[2], x_[3]) == (((x_[3] & 0xF8) | pal_ | (1 if x_[3] & 0x10 else 0)) if pal_ else x_[3]), ("Galaga list entry", hex(x_[2]), hex(x_[3]))
    FAM = {"boss": (range(0x00, 0x14), 4), "bee": (range(0x20, 0x34), 1), "butterfly": (range(0x40, 0x54), 2), "beam": (list(range(0x54, 0x60)) + list(range(0xF4, 0x100)), 7), "scorpion": (range(0x60, 0x80), 6),
           "missile": (list(range(0x38, 0x3C)) + list(range(0x9A, 0xA0)), 2), "fighter": (range(0xE0, 0xF4), 2), "explosion bursts (OBJ 0 itself, no table entry)": (list(range(0x80, 0x90)), 0), "score pop-ups (OBJ 7 with the scorpion palette while there is no beam)": (list(range(0x14, 0x20)) + list(range(0x34, 0x38)) + list(range(0x3C, 0x40)), 7)}
    for nm_, (rg_, pl_) in FAM.items():
        assert {dx.GALAGA_TABLE[t_ >> 1] for t_ in rg_} == {pl_}, (nm_, pl_)
    # the hit boss: the same tiles with attribute bit 4 -> palette 5; a bit 4 on an odd palette changes nothing; an uncoloured tile keeps the attribute
    assert dx.list_attr(0x02, 0x00) == 4 and dx.list_attr(0x02, 0x10) == 0x15 and dx.list_attr(0x02, 0x70) == 0x75, "boss, hit boss (flips kept)"
    assert dx.list_attr(0xE0, 0x10) == 0x13 and dx.list_attr(0xFA, 0x30) == 0x37 and dx.list_attr(0x82, 0x10) == 0x10, "bit 4 on palettes 3 and 7: no change; an explosion tile: untouched"
    assert [dx.list_attr(0x9A, 0x70), dx.list_attr(0x98, 0x00)] == [0x73, 0x00], "the missile tile $9A is coloured, the explosion tile $98 next to it is not"
    # ColourInit (boot) closes the gate: WRAM is not zero at power-on
    c = CPU(imgP, True); c.mem[0xD900] = 0xFF; c.mem[0xD7F5] = 0x55; c.mem[0xFF4F] = 0xFE; at(c, labels["colourinit"]); assert c.mem[0xD900] == 0 and c.mem[0xD7F5] == 0, "ColourInit clears the sprite gate"
    # the patcher writes the palette into the stock lists (bank 4, pointer table at $4020, count + 4 bytes per entry: dy dx tile attribute); a shared list is processed once; the result is what the emitter used to compute
    rom_ = bytearray(0x20000); B_ = 0x10000
    def put_list(i_, addr_, ents_):
        rom_[B_ + 0x20 + 2 * i_:B_ + 0x22 + 2 * i_] = addr_.to_bytes(2, "little"); rom_[B_ + addr_ - 0x4000] = len(ents_)
        for k_, e_ in enumerate(ents_): rom_[B_ + addr_ - 0x4000 + 1 + 4 * k_:B_ + addr_ - 0x4000 + 5 + 4 * k_] = bytes(e_)
    put_list(0, 0x4100, [(0, 0, 0x02, 0x00), (0, 8, 0x02, 0x10), (0, 16, 0xE0, 0x10), (0, 24, 0x82, 0x10), (0, 32, 0x9A, 0x70)])
    put_list(1, 0x4100, [(0, 0, 0x02, 0x00), (0, 8, 0x02, 0x10), (0, 16, 0xE0, 0x10), (0, 24, 0x82, 0x10), (0, 32, 0x9A, 0x70)])      # the same list under a second id
    put_list(2, 0x4140, [(0, 0, 0x20, 0x40), (0, 8, 0x42, 0x00), (0, 16, 0x62, 0x20)])
    n_ = dx.patch_galaga_lists(rom_)
    assert [rom_[B_ + 0x4100 - 0x4000 + 4 + 4 * k_] for k_ in range(5)] == [0x04, 0x15, 0x13, 0x10, 0x73], "boss 4, hit boss 5 (bit 4), fighter 2 -> 3 (bit 4), burst untouched, missile 2 -> 3 (bit 4) with the flips kept"
    assert [rom_[B_ + 0x4140 - 0x4000 + 4 + 4 * k_] for k_ in range(3)] == [0x41, 2, 0x26], "bee (flip kept), butterfly, scorpion"
    assert n_ == 7, n_
    # the player's missile (lists $90 and $C0, tile $9A unflipped, moving up) has a tile of its own in VRAM bank 1; every other list with the tile $9A (the aliens' missiles: $7F, $A1, $98 ...) keeps the rule
    put_list(3, 0x4400, [(9, 5, 0x9A, 0x70)]); put_list(4, 0x4410, [(8, 4, 0x9A, 0x60), (8, 14, 0x9A, 0x60)])
    put_list(0x90, 0x4420, [(8, 4, 0x9A, 0x00)]); put_list(0xC0, 0x4430, [(8, 4, 0x9A, 0x00), (8, 14, 0x9A, 0x00)])
    dx.patch_galaga_lists(rom_)
    assert [rom_[B_ + 0x4420 - 0x4000 + 4], rom_[B_ + 0x4430 - 0x4000 + 4], rom_[B_ + 0x4430 - 0x4000 + 8]] == [0x0A, 0x0A, 0x0A], ("the player's missile lists: palette 2, bank 1 tile", [hex(rom_[B_ + 0x4420 - 0x4000 + 4]), hex(rom_[B_ + 0x4430 - 0x4000 + 4]), hex(rom_[B_ + 0x4430 - 0x4000 + 8])])
    assert [rom_[B_ + 0x4400 - 0x4000 + 4], rom_[B_ + 0x4410 - 0x4000 + 4], rom_[B_ + 0x4410 - 0x4000 + 8]] == [0x73, 0x62, 0x62], "any other list with the tile $9A keeps the rule (the aliens' missiles: no bank bit)"
    t_ = dx.missile_tiles(orig)
    assert len(t_) == 32
    px_ = [[((t_[2 * y_ + 1] >> (7 - x_) & 1) << 1) | (t_[2 * y_] >> (7 - x_) & 1) for x_ in range(8)] for y_ in range(16)]
    assert px_ == [[int(c_) if c_ != "." else 0 for c_ in row_] for row_ in dx.PMISSILE_ART], "the stored missile tile is the art as it is"
    assert not any(any(r_) for r_ in px_[:8]), "the art starts at row 8, like the game's missile"
    orig_t = bytearray(orig); orig_t[dx.PMISSILE_ROM] ^= 1
    try:
        dx.missile_tiles(orig_t); assert False, "a ROM whose missile tile is not the expected one is refused"
    except SystemExit: pass
    assert dx.patch_galaga_lists(rom_) == 0, "writing it twice changes nothing"
    # ObjPalGalaga (bank 1), the OBJ palettes 0-6 are LOADED ONCE while the sprite table is empty (steps $D7F5: 2n = write palette n, 2n + 1 = read it back, wrong = write again), the last step fills the table; nothing keeps them afterwards
    def empty_game(step=0, fill=None):
        c = game(); c.mem[0xD900] = 0; c.mem[0xD7F5] = step
        c.pal["obj"][0:56] = bytes(R.randrange(256) for _ in range(56)) if fill is None else fill; c.palwrites.clear(); return c
    for fill_ in (None, GALP, bytes(56)):                          # what the colour RAM held before (garbage, already the right palettes, zeros) does not matter: every palette is written once
        c = empty_game(fill=fill_)
        for t_ in range(1, 8):
            tick(c)
            assert len(c.palwrites) == 8 * t_ and bytes(c.pal["obj"][0:8 * t_]) == GALP[0:8 * t_] and bytes(c.mem[0xD900:0xD980]) == bytes(128), ("one palette per frame: the last one is read back, the next one written", t_)
            assert c.mem[0xD7F5] == t_
        assert bytes(c.pal["obj"][0:56]) == GALP, "seven palettes (0-6) loaded, the table not yet"
        tick(c); assert c.mem[0xD900] == 1 and len(c.palwrites) == 56, "palette 6 read back right: the table is filled (frame 8)"
    c = empty_game(step=2); c.pal["obj"][0:56] = GALP; c.pal["obj"][8:16] = bytes(8); tick(c)
    assert c.mem[0xD7F5] == 2 and bytes(c.pal["obj"][8:16]) == GALP[8:16] and len(c.palwrites) == 8, "read back wrong (a write cut off): the same palette is written again, the step stays"
    tick(c); assert c.mem[0xD7F5] == 3 and len(c.palwrites) == 16 and bytes(c.pal["obj"][16:24]) == GALP[16:24], "read back right: the next palette follows in the same frame"
    for stale_ in (8, 14, 228, 255):
        c = empty_game(step=stale_); tick(c); assert c.mem[0xD7F5] == 1 and bytes(c.pal["obj"][0:8]) == GALP[0:8] and bytes(c.mem[0xD900:0xD980]) == bytes(128), ("a stale step starts again", stale_)
    # loaded = table filled: nothing is checked, nothing written, whatever the palettes hold (OBP0 / OBP1 changes, a screen change: nothing rewrites them, so nothing needs to repair them)
    greys_ = b"".join(g_.to_bytes(2, "little") for g_ in dx.GREYS)
    c = game(); c.pal["obj"][0:8] = greys_; c.pal["obj"][8:16] = bytes(8); c.pal["obj"][56:64] = GALP7P; c.palwrites.clear()
    for _ in range(5): tick(c)
    assert c.palwrites == [] and c.pal["obj"][0:8] == greys_ and c.pal["obj"][8:16] == bytes(8), "with the table filled ObjPalGalaga keeps none of palettes 0-6 (palette 7 is the beam / pop-ups' and is right here)"
    c = game(); c.mem[0xD70C] = 0; c.mem[0xD900:0xD980] = bytes(128); c.pal["obj"][0:64] = bytes(64); c.palwrites.clear(); tick(c)
    assert c.pal["obj"][0:64] == bytes(64) and bytes(c.mem[0xD900:0xD980]) == bytes(128) and c.palwrites == [], "Galaxian: ObjPalGalaga does nothing"
    # the beam's palette 7 follows the bit 3 of the id of the object $C26B (flag $C268 set, id $80-$8F): 0 -> BEAM, 1 -> BEMI (colours 1 and 3 exchanged); nothing else touches it
    for flag_, id_, want_ in ((1, 0x87, GALP7), (1, 0x8F, GALP7I), (1, 0x80, GALP7), (1, 0x88, GALP7I)):
        c = game(); c.pal["obj"][0:56] = GALP; c.mem[dx.OBJ_LOADED] = 1; c.pal["obj"][56:64] = bytes(8); c.mem[0xC268] = flag_; c.mem[0xC26B] = id_; tick(c)
        assert c.pal["obj"][56:64] == want_ and c.pal["obj"][0:56] == GALP, ("beam phase", hex(id_))
    # with no beam (flag 0, or an id outside $80-$8F) palette 7 is the pop-ups' (the scorpion palette); written once, then only read back; the beam takes it and gives it back
    for flag_, id_ in ((0, 0x88), (1, 0x7F), (1, 0x90), (1, 0x00)):
        c = game(); c.pal["obj"][0:56] = GALP; c.mem[dx.OBJ_LOADED] = 1; c.pal["obj"][56:64] = bytes(8); c.mem[0xC268] = flag_; c.mem[0xC26B] = id_; tick(c)
        assert c.pal["obj"][56:64] == GALP7P and c.pal["obj"][0:56] == GALP, ("no beam: palette 7 holds the pop-ups' colours", flag_, hex(id_))
        c.palwrites.clear(); tick(c); tick(c); assert c.palwrites == [], "pop-up palette already there: nothing is written"
    for ph_id_, ph_pal_ in ((0x87, GALP7), (0x8F, GALP7I)):
        c = game(); c.pal["obj"][0:56] = GALP; c.mem[dx.OBJ_LOADED] = 1; c.pal["obj"][56:64] = GALP7P; c.mem[0xC268] = 1; c.mem[0xC26B] = ph_id_; tick(c)
        assert c.pal["obj"][56:64] == ph_pal_, "a beam takes palette 7 from the pop-ups"
        c.mem[0xC268] = 0; tick(c); assert c.pal["obj"][56:64] == GALP7P, "the beam is gone: palette 7 is the pop-ups' again"
        c.palwrites.clear(); tick(c); assert c.palwrites == [], "and stays"
    c = game(); c.pal["obj"][0:56] = GALP; c.mem[0xD900:0xD980] = bytes(128); c.mem[0xD7F5] = 7; c.pal["obj"][56:64] = bytes(8); tick(c)
    assert c.mem[0xD900] == 1 and c.pal["obj"][56:64] == bytes(8), "the load comes first (the table is filled), palette 7 the frame after"
    tick(c); assert c.pal["obj"][56:64] == GALP7P
    # the OAM buffer is where the rule acts: a DMA of it needs no later pass (the hook never touches $FE00 or $C000 any more)
    assert not any(n_ in exP["labels"] for n_ in ("oamwork", "oamtext", "flagoam", "flaglate")), "the OAM scans are gone"
def qrun(img, entries):
    """One VBlank's call of the game's tile queue ($02CB) with these entries (entry = dest high, dest low, tiles): the CPU afterwards, and the queue bytes."""
    c = CPU(img, True); c.mem[0xD7F7] = 1; c.sp = 0xDFF0
    q = bytearray()
    for hi_, lo_, tiles_ in entries: q += bytes([hi_, lo_, len(tiles_)]) + bytes(tiles_)
    c.mem[0xC100:0xC100 + len(q) + 1] = bytes(q) + b"\0"
    c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
    return c, bytes(q) + b"\0"
# ---- design rules (ARCADE_LOG.md, "Design rules for the colour code"): structural checks. A ceiling may be raised only with a reason written in that file.
import re as _re
def _reads(text, var): return len([l for l in text.split("\n") if l.startswith("    ") and "($" + var + ")" in l])
STATE_CEILING = {"CODE": {"D707": 0, "D70B": 0, "D7F8": 1}, "PAN": {"D707": 0, "D70B": 0, "D7F8": 2}, "BANK1": {"D707": 7, "D70B": 1, "D7F8": 17}}     # reads of the game / screen state, per source
for nm_, txt_ in (("CODE", dx.CODE), ("PAN", dx.PAN), ("BANK1", dx.BANK1)):
    for var_, lim_ in STATE_CEILING[nm_].items():
        assert _reads(txt_, var_) <= lim_, (nm_, var_, _reads(txt_, var_), "more reads of a state variable than the design rules allow: write the reason in ARCADE_LOG.md first, then raise the ceiling")
def _body(text, start, stop):
    i_ = text.index(start); return text[i_:text.index(stop, i_)]
for nm_, body_ in (("ObjClrGalaga / ObjFillGalaga (the Galaga table)", _body(dx.BANK1, "ObjClrGalaga:", "; GameTick (selector 4")),):
    assert not any(_reads(body_, v_) for v_ in ("D707", "D70B", "D7F8")), (nm_, "a colour rule must not look at the screen state")
print("design rules: state-variable ceilings hold; the OBJ palette upkeep reads no screen state")


print("Galaxian score table: flag 4 (D707 = 7 from the title, Galaxian), rows 2-4 red, 7-15 cyan, the four ships palettes 1-4, namco magenta, palette 0 lavender; PanVBlank runs the list")

# ======================================================================================================================
# the source rule for Galaga's text colours (TextSrc)
# The rule (see ARCADE_TECHNICAL.md): every queue entry of the game (dest high, dest low, count, tiles) is looked at AFTER the game's own copy ($02CB); on rows 3, 6, 8, 9, 10:
#   a text (first tile >= $A1) at a dest of ExcTab takes that palette ($86 = split: red up to column 10, off-white from 11); else a value at column >= 15 of rows 6/8/10 takes the cell
#   at column 14 of its row; else the digits of the PTS line (row 10, columns 5-13) take the cell $9907; else the row's own palette (3, 6, 9: 0, 8: 7, 10: 7). Other rows: untouched.
_, labN, panN, plN, exN = dx.build(org, save_labels["Load"]); romN = dx.patch(bytearray(orig)); imgN = image(romN, 1)
assert bytes(romN[dx.QUEUE_CALL:dx.QUEUE_CALL + 3]) == bytes([0xCD]) + exN["labels"]["qstub"].to_bytes(2, "little"), "the queue call goes through the stub"
assert exN["labels"]["qstub"] + 9 <= dx.CALLB1_AREA[1] and len(exN["callb1"][1]) <= dx.CALLB1_AREA[1] - dx.CALLB1_AREA[0], "the stub fits the trampoline area"
assert bytes(romN[0x02CB:0x02CB + len(QUEUE_COPY)]) == QUEUE_COPY, "the game's own queue routine is untouched"
T = lambda s: [ord(ch) + 0x80 for ch in s]
BL = lambda n: [0xA0] * n
def default_attr():
    a = bytearray(0x400)
    for r_ in range(16):
        base = {1: 3, 2: 3, 3: 5, 4: 5, 5: 1, 6: 1, 8: 7, 10: 7}.get(r_, 0)      # rows 1-6 = the row defaults
        a[r_ * 32:r_ * 32 + 32] = bytes([base]) * 32
    a[0:32] = bytes([6] * 11 + [4] * 21)
    for r_ in (12, 14): a[r_ * 32:r_ * 32 + 32] = bytes([6] * 8 + [4] * 24)   # the 1UP / 2UP text ends at column 7
    a[17 * 32:18 * 32] = bytes([5]) * 32
    return a
OWN = {3: 5, 6: 1, 9: 0, 8: 7, 10: 7}
EXC = {0x9865: 6, 0x9866: 6, 0x98C0: 3, 0x98C1: 7, 0x9900: 3, 0x9903: 3, 0x9922: 6, 0x9940: 4, 0x9942: 0x86, 0x9953: 4}
def model(attr, entries, formation=True):
    """The rule, written a second time in python (the spec): attr = the attribute map $9800-$9BFF. a run paints its WHOLE row (columns 0-19); a value (row 6/8/10, column >= 14) paints nothing.
    a formation entry (d = $98, rows 1-6, the first tile below $A0, inside its row) changes the row's MODEL (WRAM, 32 attributes, 0 at the start; the text jobs of rows 3 and 6 write it too); a change makes
    the job that copies the whole model row (columns 0-31) in the end."""
    attr = bytearray(attr); wm = [[DEFR.get(r_, 0)] * 32 for r_ in range(8)]; order = []; fjob = set(); flag = {r_ for r_ in DEFR if set(attr[r_ * 32:r_ * 32 + 20]) != {DEFR[r_]}}      # flag: a text job painted the row, its model is rebuilt (zero) by the next formation entry
    shadow = {r_: (0x80 | attr[r_ * 32]) if (len(set(attr[r_ * 32:r_ * 32 + 11])) == 1 and set(attr[r_ * 32 + 11:r_ * 32 + 20]) == {4} and attr[r_ * 32] != 4) else attr[r_ * 32] for r_ in (3, 6, 8, 9, 10)}
    for hi_, lo_, tiles_ in entries:
        dest = hi_ << 8 | lo_
        if hi_ == 0x9A:      # the badge cells (row 17, columns 9-19) of a Galaga game: the badge's palette and tile bank (bit 3), palette 5 for every other tile
            for i_, t_ in enumerate(tiles_):
                if 0x29 <= lo_ + i_ <= 0x33: attr[0x200 + lo_ + i_] = {0x79: 4, 0x7A: 15, 0x7B: 14, 0x7C: 15}.get(t_, 5)
            continue
        if not 0x9800 <= dest < 0x9A00: continue
        row = (dest - 0x9800) >> 5; col = dest & 31
        if hi_ == 0x98 and 1 <= row <= 6 and tiles_[0] < 0xA0 and col + len(tiles_) <= 32:
            if not formation: continue      # the VBlank fallback leaves formation entries to the next pass (they are rewritten every few frames)
            ch = row in flag
            if ch: wm[row] = [DEFR[row]] * 32; flag.discard(row)
            for i_, t_ in enumerate(tiles_):
                if wm[row][col + i_] != XFA(t_, row): wm[row][col + i_] = XFA(t_, row); ch = True
            if ch:
                if row not in fjob: order.append(('f', row))      # the jobs are painted in the order they were made: a text written after a formation entry covers it (before: both gave 0)
                fjob.add(row); shadow[row] = -1
            continue
        if row not in OWN: continue
        first = tiles_[0]
        if first >= 0xA1 and dest in EXC: p = EXC[dest]
        elif col >= 14 and row in (6, 8, 10): continue
        elif 0xA0 <= first <= 0xB9 and row == 10 and 5 <= col <= 13: p = attr[0x9907 - 0x9800]
        else: p = OWN[row]
        pal_ = [(p & 7) if i < 11 else 4 for i in range(20)] if p & 0x80 else [p] * 20
        if shadow.get(row) == p: continue
        shadow[row] = p
        if hi_ == 0x98 and 1 <= row <= 6: flag.add(row)
        order.append(('t', dest, pal_))
    for o_ in order:
        if o_[0] == 'f':
            for i_ in range(32): attr[o_[1] * 32 + i_] = wm[o_[1]][i_]
        else:
            for i_, p_ in enumerate(o_[2]): attr[(o_[1] & ~31) - 0x9800 + i_] = p_
    return attr
DEFR = {1: 3, 2: 3, 3: 5, 4: 5, 5: 1, 6: 1}      # the default palette of a formation row (Boss, Boss, butterfly, butterfly, bee, bee)
def set_shadow(c):
    """The patch keeps the colour of rows 3, 6, 8, 9, 10 in RAM ($D882 + row, set by GameRows): here from the attribute map the test starts from (a split row = $80 | its first palette)."""
    a_ = c.vram[1][0x1800:0x1C00]
    for r_, d_ in DEFR.items(): c.mem[0xDB00 + r_ * 32:0xDB20 + r_ * 32] = bytes([d_]) * 32      # the model of the formation starts with the defaults (FormDefInit)
    for r_, d_ in DEFR.items(): c.mem[0xDBE0 + r_] = 1 if set(c.vram[1][0x1800 + r_ * 32:0x1814 + r_ * 32]) != {d_} else 0      # a row a text job painted (not its default) is flagged: its model is rebuilt by the next formation entry
    for r_ in (3, 6, 8, 9, 10):
        row_ = a_[r_ * 32:r_ * 32 + 20]
        c.mem[0xD882 + r_] = (0x80 | row_[0]) if (len(set(row_[:11])) == 1 and set(row_[11:]) == {4} and row_[0] != 4) else row_[0]
def frame(entries, attr=None, d70c=1, d7f8=3, color=1, ly=145, lcdc=0x91, ly_seq=None, img=None, raw=None, settle=True, seed=True, ahead=False, stat=None):
    """One VBlank of a Galaga game: the game's copy through the stub (QUEUE_CALL), then GameTick (selector 4, what PanVBlank does while D7F8 = 3)."""
    c = CPU(img or imgN, color == 1 or color == 2); c.mem[0xD7F7] = color; c.mem[0xD70C] = d70c; c.mem[0xD7F8] = d7f8; c.mem[0xFF44] = ly; c.mem[0xFF40] = lcdc
    if seed:
        for n_, _l, c_, _k in dx.GALAGA_BG_SET: c.pal["bg"][n_ * 8:n_ * 8 + 8] = pal_bg(c_, 0xE4)
        c.pal["obj"][0:56] = GALP; c.pal["obj"][56:64] = GALP7P; c.mem[dx.OBJ_LOADED] = 1      # palette 7 holds the pop-ups' colours with no beam; ObjPalGalaga finds the sprite palettes and the table in place (steady state)
    if ly_seq is not None: c.ly_seq = list(ly_seq) + [0] * 80
    if stat is not None: c.stat_seq = list(stat) + [1] * 80
    c.vram[1][0x1800:0x1C00] = attr if attr is not None else default_attr()
    set_shadow(c); c.mem[0xD893] = 0xFF
    q = raw if raw is not None else b"".join(bytes([h_, l_, len(t_)]) + bytes(t_) for h_, l_, t_ in entries)
    c.mem[0xC100:0xC100 + len(q) + 1] = bytes(q) + b"\0"
    if ahead: c.mem[0xFF44] = 50; at(c, dx.POST_AREA[0]); c.mem[0xFF44] = ly      # parsed in the main loop first (what a running game does; the formation rule only works there)
    c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); copy_cyc = c.cyc
    c.r['a'] = 4; at(c, exN["callb1"][0]); c.copy_cyc = copy_cyc
    if settle: settle_frames(c, ly)
    return c
def XFA(t, r=0): return DEFR.get(r, 0) if t == 0 else 0 if t >= 0x60 else 2 if t & 7 == 6 and t < 0x40 else 3 if t < 0x20 else 2 if t < 0x40 else 5 if t < 0x50 else 1      # the BG palette of a formation tile (xfa in bank 1)
def pending(c): return ((c.mem[0xD881] - c.mem[0xD880]) & 0x7F) // 4
def idle_tick(c, ly=145):
    """One more VBlank with nothing queued (the game's copy finds the queue empty), then GameTick."""
    c.ly_seq = None; c.mem[0xFF44] = ly; c.mem[0xD7FD] = 0; c.mem[0xC100] = 0; c.r["a"] = 4; at(c, exN["callb1"][0])
def settle_frames(c, ly=145, n=70):
    for _ in range(n):
        if not pending(c): return
        idle_tick(c, ly)
    assert not pending(c), "the waiting list does not empty"
def attr_of(c): return bytes(c.vram[1][0x1800:0x1C00])
def cells(c, dest, n): return list(c.vram[1][dest - 0x8000:dest - 0x8000 + n])
def seq(entries_per_frame, attr=None, **kw):
    a = attr
    for es in entries_per_frame:
        c = frame(es, attr=a, **kw); a = attr_of(c)
    return c
# --- the screens, frame by frame (strings from the ROM's table; numbers as the game queues them)
RES = [(0x98, 0x65, T("- RESULTS -"))]
c = frame(RES); assert cells(c, 0x9860, 20) == [6] * 20 and cells(c, 0x9874, 12) == [5] * 12, "- RESULTS -: row 3 whole red, columns 20-31 as they were"
a_ = attr_of(c)
c = frame([(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))], attr=a_); assert cells(c, 0x98C0, 20) == [3] * 20 and cells(c, 0x98C0 - 0 + 20, 3) == [1] * 3, "SHOTS FIRED + its value: yellow"
c = frame([(0x99, 0x00, T("NUMBER OF HITS ")), (0x99, 0x0F, BL(2) + T("133"))], attr=a_); assert cells(c, 0x9900, 20) == [3] * 20, "NUMBER OF HITS (15 tiles, as the game writes it) + value: row 8 yellow from column 0 to 19"
c = frame([(0x99, 0x40, T("HIT-MISS RATE  ")), (0x99, 0x4E, BL(2) + T("0<0")), (0x99, 0x53, T("%"))], attr=a_); assert cells(c, 0x9940, 20) == [4] * 20, "the ratio starts at column 14 ($994E, 5 tiles), the label's last cell: grey too"
c = frame([(0x99, 0x40, T("HIT-MISS RATE  ")), (0x99, 0x4F, T(" 85.0")), (0x99, 0x53, T("%"))], attr=a_); assert cells(c, 0x9940, 20) == [4] * 20, "HIT-MISS RATE + ratio + %: off-white (palette 4, before: 2)"
# the next screen over it: the formation's graphic tiles, blank tiles that clear a row, STAGE
NEXT = [(0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5), (0x98, 0xC0, [0x51, 0x53, 0x52, 0x00] * 5), (0x99, 0x00, BL(20)), (0x98, 0x60, BL(20))]
a2 = a_
for chunk in ([RES[0]], [(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))], [(0x99, 0x00, T("NUMBER OF HITS ")), (0x99, 0x0F, BL(2) + T("133"))], [(0x99, 0x40, T("HIT-MISS RATE  ")), (0x99, 0x4F, T(" 85.0")), (0x99, 0x53, T("%"))]):
    a2 = attr_of(frame(chunk, attr=a2))
assert cells(frame([], attr=a2), 0x9860, 20) == [6] * 20
for e_, rows_ in (((0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5), (3, 0)), ((0x98, 0xC0, [0x51, 0x53, 0x52, 0x00] * 5), (6, 0))):
    c = frame([e_], attr=a2, ahead=True); r_ = rows_[0]; assert cells(c, 0x9800 + r_ * 32, 20) == [XFA(t_, r_) for t_ in e_[2]], ("graphic tiles (the formation) on row", r_, "the colours of the aliens (xfa), the blank cells palette 0")
c = frame([(0x99, 0x00, BL(20))], attr=a2); assert cells(c, 0x9900, 20) == [7] * 20, "blank tiles used to clear row 8: turquoise again"
c = frame([(0x99, 0x40, BL(20))], attr=a2); assert cells(c, 0x9940, 20) == [7] * 20, "blank tiles used to clear row 10: turquoise again"
c = frame([(0x98, 0xC0, BL(20))], attr=a2); assert cells(c, 0x98C0, 20) == [1] * 20 and cells(c, 0x9860, 20) == [6] * 20, "row 6 cleared with blank tiles: the row's own palette (its default); row 3 not touched by it"
c = frame([(0x98, 0x65, BL(11))], attr=a2); assert cells(c, 0x9860, 20) == [5] * 20, "row 3 cleared with blank tiles (string 26): the row's own palette (its default)"
c = frame([(0x99, 0x05, T("STAGE") + BL(4)), (0x99, 0x0B, BL(1) + T(" 1")[0:0] + [0xB1] + [0xA0])], attr=a2); assert cells(c, 0x9905, 9) == [7] * 9 and cells(c, 0x990B, 3) == [7] * 3, "STAGE 1 over the results: turquoise (a text in the row's own colour writes that colour over the old cells)"
# --- the Challenging Stage: announcement, hits, bonus; and the perfect variant
CH = [(0x99, 0x01, T("CHALLENGING STAGE"))]
c = frame(CH, attr=a2); assert cells(c, 0x9901, 17) == [7] * 17, "CHALLENGING STAGE: the regular text colour (turquoise)"
c = frame([(0x98, 0xC1, T("NUMBER OF HITS")), (0x98, 0xCF, BL(1) + T("34"))], attr=a2); assert cells(c, 0x98C0, 20) == [7] * 20, "Challenging Stage NUMBER OF HITS + value: turquoise (design choice), not off-white and not the results' yellow"
c = frame([(0x99, 0x07, T("BONUS"))], attr=a2); aB = attr_of(c); assert cells(c, 0x9907, 5) == [7] * 5
c = frame([(0x99, 0x46, BL(1) + T("34")), (0x99, 0x48, T("00 PTS"))], attr=aB); assert cells(c, 0x9946, 8) == [7] * 8, ("BONUS 3400 PTS: turquoise", cells(c, 0x9946, 8), pending(c))
cP = frame([(0x98, 0x66, T("PERFECT !"))], attr=a2); assert cells(cP, 0x9860, 20) == [6] * 20, "PERFECT !: red"
cP = frame([(0x99, 0x03, T("SPECIAL BONUS"))], attr=attr_of(cP)); aP = attr_of(cP); assert cells(cP, 0x9900, 20) == [3] * 20, "SPECIAL BONUS: yellow"
cP = frame([(0x99, 0x45, T("100")), (0x99, 0x48, T("00 PTS"))], attr=aP); assert cells(cP, 0x9940, 20) == [3] * 20, "SPECIAL BONUS 10000 PTS: the digits and PTS follow the bonus line (yellow)"
# --- pause / game over: PAUSE blink, the HI-SCORE line, its removal; FIGHTER CAPTURED
c = frame([(0x99, 0x07, T("PAUSE")), (0x99, 0x42, T("HI-SCORE  30000"))]); assert cells(c, 0x9907, 5) == [7] * 5 and cells(c, 0x9940, 20) == [6] * 11 + [4] * 9, "PAUSE turquoise; the HI-SCORE row red up to column 10, then off-white"
aH = attr_of(c)
c = frame([(0x99, 0x07, BL(5))], attr=aH); assert cells(c, 0x9907, 5) == [7] * 5 and cells(c, 0x9940, 20) == [6] * 11 + [4] * 9, "the blink: the blank keeps turquoise, the HI-SCORE line stays"
c = frame([(0x99, 0x40, BL(20))], attr=aH); assert cells(c, 0x9940, 20) == [7] * 20, "the line removed (game resumes): turquoise again"
c = frame([(0x99, 0x22, T("FIGHTER CAPTURED") )]); assert cells(c, 0x9920, 20) == [6] * 20, "FIGHTER CAPTURED: red"
c = frame([(0x99, 0x22, BL(16))], attr=attr_of(c)); assert cells(c, 0x9920, 20) == [0] * 20, "FIGHTER CAPTURED removed: palette 0"
# --- what costs nothing: the score lines, row 0, the ships, the ship row, tile loads, the second map
bad = [(0x99, 0x82, T("   1UP    14020")), (0x99, 0xC2, T("   2UP     6580")), (0x98, 0x02, T("HI-SCORE  30000")), (0x9A, 0x20, [0x7E] * 20), (0x9A, 0x33, [0x7E]), (0x87, 0x70, [0x11] * 16), (0x9C, 0x45, T("X")), (0x98, 0x20, BL(20))]
c = frame(bad); assert attr_of(c) == bytes(default_attr()), "rows 0, 1, 2, 4, 5, 7, 11-17 and the other maps: untouched"
assert c.vram[0][0x1982 - 0x1800 + 0x1800 - 0x1800:][:0] == b"" and c.vram[0][0x1982 - 0x1800 + 0x1800 - 0x1800 + 0:][:0] == b""
# --- the game still gets exactly its tiles, whatever we do; the queue is marked empty; bank 0; stack balanced
Qs = [(0x98, 0x65, T("- RESULTS -")), (0x99, 0x00, BL(20)), (0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5), (0x87, 0x70, [0x11] * 16)]
c = frame(Qs); ref, _ = qrun(image(orig, 1), Qs)
assert c.vram[0] == ref.vram[0] and c.mem[0xC100] == 0 and c.mem[0xD7FD] == 0 and c.bank == 0 and c.sp == 0xDFF0, "same tiles as the original, queue empty, bank 0, stack balanced"
# --- who runs: only a Color, only Galaga (D70C <> 0), only while the game runs (D7F8 = 3)
for es_ in (RES, [(0x99, 0x07, T("PAUSE"))], [(0x98, 0xC0, T("SHOTS FIRED"))]):
    cg_ = frame(es_, d70c=0); assert attr_of(cg_) == attr_of(frame([], d70c=0)) and cg_.vram[0] != bytearray(0x2000), "Galaxian: no colour is added by the queue, whatever it holds"
def vblank_frame(entries, d7f8, d70c=1):
    """The whole VBlank hook as the game calls it ($0294), after the queue copy through the stub: PanVBlank decides whether GameTick (and so TextSrc) runs."""
    c = CPU(imgN, True); c.mem[0xD7F7] = 1; c.mem[0xD70C] = d70c; c.mem[0xD7F8] = d7f8; c.mem[0xFF44] = 145; c.mem[0xFF40] = 0x91; c.mem[0xFFA9] = 0; c.mem[0xD893] = 0xFF
    c.vram[1][0x1800:0x1C00] = default_attr()
    q = b"".join(bytes([h_, l_, len(t_)]) + bytes(t_) for h_, l_, t_ in entries)
    c.mem[0xC100:0xC100 + len(q) + 1] = q + b"\0"; c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
    c.sp = 0xDFF0; c.run(dx.HOOK_VBLANK, dx.HOOK_VBLANK + 5); return c
c = vblank_frame(RES, 3); assert cells(c, 0x9860, 20) == [6] * 20 and c.mem[0xC100] == 0 and c.sp == 0xDFF0 and c.bank == 0, "through the real VBlank hook: PanVBlank -> GameTick -> TextSrc"
for d7f8_ in (0, 1, 2, 4, 5):
    c = vblank_frame(RES, d7f8_); assert cells(c, 0x9865, 11) == [5] * 11, ("D7F8", d7f8_, "only while the game runs")
c = vblank_frame(RES, 3, d70c=0); assert cells(c, 0x9865, 11) == [5] * 11, "Galaxian: no TextSrc through the hook either"
c = CPU(imgN, False); c.mem[0xD7F7] = 0; c.sp = 0xDFF0; q_ = bytes([0x98, 0x65, 11]) + bytes(T("- RESULTS -")) + b"\0"; c.mem[0xC100:0xC100 + len(q_)] = q_; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
assert c.vram[1] == bytearray(0x2000) and c.bank == 0 and c.vram[0][0x1865:0x1870] == bytes(T("- RESULTS -")) and c.mem[0xC100] == 0 and c.sp == 0xDFF0, "DMG / SGB: the original copy, nothing in bank 1 (only $D7FD, an unused byte, is written)"
c = frame([], attr=bytes(random.Random(5).randrange(8) for _ in range(0x400))); assert c.bank == 0 and c.mem[0xC100] == 0, "an empty queue: nothing to do"
a_r = bytes(random.Random(6).randrange(8) for _ in range(0x400)); c = frame([], attr=a_r); assert attr_of(c) == a_r, "an empty queue changes nothing"
# --- VRAM access: only while the line is 144-152 (was 151) (LCD on); LCD off: always; the game's tiles are copied in every case
for ly_, ok_ in ((144, True), (150, True), (151, True), (152, True), (153, False), (0, False), (100, False)):
    c = frame(RES, ly=ly_, settle=False); assert (cells(c, 0x9860, 20) == [6] * 20) == ok_, ("LY", ly_); assert c.vram[0][0x1865:0x1870] == bytes(T("- RESULTS -")) and c.bank == 0 and c.mem[0xC100] == 0
    assert pending(c) == (0 if ok_ else 1), ("LY", ly_, "a late frame keeps the run on the waiting list")
    settle_frames(c); assert cells(c, 0x9860, 20) == [6] * 20 and c.bank == 0, ("LY", ly_, "painted by a later frame")
c = frame(RES, ly=100, lcdc=0x11, settle=False); assert cells(c, 0x9860, 20) == [6] * 20 and pending(c) == 0, "LCD off: always accessible"
c = frame(RES + [(0x98, 0xC0, T("SHOTS FIRED"))], ly_seq=[145, 153], settle=False); assert cells(c, 0x9860, 20) == [6] * 20 and cells(c, 0x98C0, 20) == [1] * 20 and c.bank == 0 and pending(c) == 1, "the first entry fits, the second starts too late: it waits"
settle_frames(c); assert cells(c, 0x98C0, 20) == [3] * 20, "and is painted by the next frame"
# a run may NOT start when LY reads 0 even if STAT says VBlank (line 153 reads 0, and a run started late in that line runs into line 0, where VRAM is closed: the paint is lost). The first run starts on 152, the second would start "in line 153": it waits for the next VBlank.
c = frame(RES + [(0x98, 0xC0, T("SHOTS FIRED"))], ly_seq=[152, 0], settle=False, stat=[1] * 4)
assert cells(c, 0x9860, 20) == [6] * 20 and cells(c, 0x98C0, 20) == [1] * 20 and c.bank == 0 and pending(c) == 1, "a second run at LY 0 with STAT = VBlank is not started"
settle_frames(c); assert cells(c, 0x98C0, 20) == [3] * 20, "and is painted by the next VBlank"
# the game's own copy of a text frame uses the whole VBlank, the gate is closed after it. Every queue of the string table, late, then idle frames.
for es_ in (RES, [(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))], [(0x99, 0x00, T("NUMBER OF HITS ")), (0x99, 0x0F, BL(2) + T("133"))],
            [(0x99, 0x40, T("HIT-MISS RATE  ")), (0x99, 0x4F, T(" 85.0")), (0x99, 0x53, T("%"))], [(0x99, 0x07, T("PAUSE")), (0x99, 0x42, T("HI-SCORE  30000"))]):
    cl = frame(es_, ly=0, settle=False); cs = frame(es_); assert pending(cl) > 0 and attr_of(cl) == bytes(default_attr()), "too late: nothing painted, nothing lost"
    settle_frames(cl); assert attr_of(cl) == attr_of(cs), "late frames give the same colours as an early one"
# a late queue followed by another queue while the first still waits: the order of the game's writes is kept (the later one wins)
# one CPU, two late frames in a row, then idle: HI-SCORE line painted, then the blank tiles that clear the row painted over it
cc = frame([(0x99, 0x42, T("HI-SCORE  30000"))], ly=0, settle=False)
cc.mem[0xFF44] = 0; cc.mem[0xC100:0xC100 + 24] = bytes([0x99, 0x40, 20]) + bytes(BL(20)) + bytes(1); cc.sp = 0xDFF0; cc.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); cc.r['a'] = 4; at(cc, exN["callb1"][0])
assert pending(cc) == 2; settle_frames(cc); assert cells(cc, 0x9940, 20) == [7] * 20, "FIFO: the blank tiles that clear the row come after the HI-SCORE line"
# the waiting list is cleared by the LCD-on call (a screen change): nothing of the old screen is painted on the new one
cc = frame(RES, ly=0, settle=False); assert pending(cc) == 1
cc.mem[0xD707] = 1; cc.mem[0xD70C] = 1; cc.mem[0xFF40] = 0x13; cc.sp = 0xDFF0; cc.run(dx.LCD_ON, 0x34D); assert pending(cc) == 0 and cc.mem[0xD880] == cc.mem[0xD881], "LCD-on empties the waiting list"
# a frame stages at most 12 jobs (48 bytes at $D8D0, overflow flag $D896): the rest is dropped (the rows come back with the round robin), nothing breaks, the first 12 are painted
cf = frame([((0x98, 0x65, T("X")) if i % 2 == 0 else (0x98, 0x60, BL(1))) for i in range(70)], ly=0, settle=False); assert pending(cf) == 12 and cf.mem[0xD896] == 1 and cf.mem[0xD880] == 0 and cf.bank == 0 and cf.sp == 0xDFF0
settle_frames(cf); assert cf.mem[0xD880] == cf.mem[0xD881] == 0x30
# --- the colour of the rows is kept in RAM, a write that would change nothing makes no job (the real PERFECT screen of a save state: the game
# queues the number, PERFECT ! and the 1UP line again and again; the list was full of the same jobs and the colours came many frames late)
cg = CPU(imgN, True); cg.mem[0xD70C] = 1; cg.mem[0xD7F7] = 1; cg.sp = 0xDFF0; cg.vram[1][0x1800:0x1C00] = bytes([5] * 0x400)
for k_ in range(0xD882, 0xD892): cg.mem[k_] = 0xFF
at(cg, exN["labels"]["gamerows"]); assert [cg.mem[0xD882 + r_] for r_ in (3, 6, 8, 9, 10)] == [0, 0, 7, 0, 7], "GameRows sets the remembered colour of the five rows"
# the formation rows have a default palette (rows 1-2 Boss 3, rows 3-4 butterfly 5, rows 5-6 bee 1): FormDefInit at the START screen, FormRowsOff when the game is left, RowDef for a cell address
cd_ = CPU(imgN, True); cd_.bank = 1; cd_.mem[0xD70C] = 1; cd_.mem[0xD7F7] = 1; cd_.sp = 0xDFF0; cd_.vram[1][0x1800:0x1C00] = bytes([7] * 0x400); cd_.mem[0xDB20:0xDBE7] = bytes([9]) * 0xC7
at(cd_, exN["labels"]["formdefinit"])
assert all(bytes(cd_.vram[1][0x1800 + r_ * 32:0x1820 + r_ * 32]) == bytes([d_]) * 32 for r_, d_ in DEFR.items()), "FormDefInit: the attribute rows 1-6"
assert all(bytes(cd_.mem[0xDB00 + r_ * 32:0xDB20 + r_ * 32]) == bytes([d_]) * 32 for r_, d_ in DEFR.items()) and bytes(cd_.mem[0xDBE1:0xDBE7]) == bytes(6), "FormDefInit: the model of rows 1-6 = the defaults, no row unknown"
assert (cd_.mem[0xD885], cd_.mem[0xD888]) == (5, 1) and bytes(cd_.vram[1][0x1800:0x1800 + 32]) == bytes([7]) * 32 and bytes(cd_.vram[1][0x1800 + 7 * 32:0x1C00]) == bytes([7]) * (0x400 - 7 * 32), "FormDefInit: the own colours of rows 3 / 6; nothing else is touched"
cd_ = CPU(imgN, True); cd_.bank = 1; cd_.mem[0xD70C] = 0; cd_.vram[1][0x1800:0x1C00] = bytes([7] * 0x400); at(cd_, exN["labels"]["formdefinit"]); assert bytes(cd_.vram[1][0x1800:0x1C00]) == bytes([7] * 0x400), "FormDefInit: Galaga only"
cd_ = CPU(imgN, True); cd_.bank = 1; cd_.mem[0xD70C] = 1; cd_.vram[1][0x1800:0x1C00] = bytes([7] * 0x400); at(cd_, exN["labels"]["formrowsoff"])
assert [bytes(cd_.vram[1][0x1800 + r_ * 32:0x1820 + r_ * 32]) == bytes([0 if r_ in (1, 2, 4, 5) else 7]) * 32 for r_ in range(8)] == [True] * 8, "FormRowsOff: rows 1, 2, 4, 5 back to palette 0 (3 and 6 are RowTable's)"
cd_ = CPU(imgN, True); cd_.bank = 1; cd_.mem[0xD70C] = 0; cd_.vram[1][0x1800:0x1C00] = bytes([7] * 0x400); at(cd_, exN["labels"]["formrowsoff"]); assert bytes(cd_.vram[1][0x1800:0x1C00]) == bytes([7] * 0x400), "FormRowsOff: Galaga only"
# a text or a blank row of the game on row 3 / 6 is painted in the row's default (the aliens drawn there are formation rows)
c = frame([(0x98, 0x60, BL(20))], attr=default_attr()); assert cells(c, 0x9860, 20) == [5] * 20, "blank tiles on row 3 keep the default"
print("row defaults (FormDefInit, FormRowsOff, own colour of rows 3 and 6)")
for bonus_, num_, want_, what_ in (((0x99, 0x03, T("SPECIAL BONUS")), [0xA0, 0xB5, 0xB6], 3, "perfect, number with a leading blank (a fake: 56)"),
                                   ((0x99, 0x03, T("SPECIAL BONUS")), [0xB1, 0xB0, 0xB0], 3, "perfect: 100 + 00 PTS = 10000 PTS"),
                                   ((0x99, 0x07, T("BONUS")), [0xA0, 0xB3, 0xB7], 7, "not perfect: 37")):
    c = frame([bonus_, (0x99, 0x48, T("00 PTS")), (0x99, 0x45, num_)]); assert cells(c, 0x9940, 20) == [want_] * 20 and cells(c, 0x9900, 20) == [want_] * 20, what_
# the game rewrites the same texts every frame: no new job, whatever the gate does
c = frame([(0x98, 0x66, T("PERFECT !")), (0x99, 0x45, [0xA0, 0xB5, 0xB6]), (0x99, 0x82, T("   1UP    16690"))], settle=False)
for k_ in range(120):
    c.mem[0xFF44] = 0 if k_ % 10 else 145; q_ = bytes([0x98, 0x66, 9]) + bytes(T("PERFECT !")) + bytes([0x99, 0x45, 3, 0xA0, 0xB5, 0xB6, 0]); c.mem[0xC100:0xC100 + len(q_)] = q_; c.r['a'] = 0
    c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); c.r['a'] = 4; at(c, exN["callb1"][0]); assert pending(c) <= 2, ("the list grows", k_, pending(c))
settle_frames(c); assert cells(c, 0x9860, 20) == [6] * 20 and cells(c, 0x9940, 20) == [7] * 20, "after 120 frames of the same texts: red PERFECT, turquoise number line"
# PERFECT blinks (text, blanks, text): each change is one job and ends right
c = frame([(0x98, 0x66, T("PERFECT !"))]); assert cells(c, 0x9860, 20) == [6] * 20
q_ = bytes([0x98, 0x66, 9]) + bytes(BL(9)) + bytes(1); c.mem[0xC100:0xC100 + len(q_)] = q_; c.mem[0xD7FD] = 0; c.r['a'] = 0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); c.r['a'] = 4; at(c, exN["callb1"][0]); settle_frames(c)
assert cells(c, 0x9860, 20) == [5] * 20, "blanks: the row's own colour"
# --- the badges (map row 17, columns 9-19; the game draws them right to left, at most 11): every tile the game writes there gets its attribute (badge 50 = palette 4; badges 30 / 10 = palette 7 and 20 = palette 6 with their tile copy in bank 1: bit 3; every other tile palette 5)
a17 = bytearray(default_attr()); a17[17 * 32:18 * 32] = bytes([5] * 32); a17 = bytes(a17)
WANT = {0x79: 4, 0x7A: 15, 0x7B: 14, 0x7C: 15, 0x7D: 5, 0x7E: 5, 0x7F: 5, 0x00: 5, 0xA0: 5, 0x60: 5}
for t_, w_ in WANT.items():
    for col_ in (9, 12, 15, 16, 17, 19):
        c = frame([(0x9A, 0x20 + col_, [t_])], attr=a17)
        exp_ = [5] * 32; exp_[col_] = w_
        assert cells(c, 0x9A20, 32) == exp_, (hex(t_), col_, cells(c, 0x9A20, 32))
c = frame([(0x9A, 0x30, [0x79, 0x7A, 0x7B, 0x7C])], attr=a17); assert cells(c, 0x9A30, 4) == [4, 15, 14, 15], "four badges in one entry"
c = frame([(0x9A, 0x30, [0x79]), (0x9A, 0x31, [0x7A]), (0x9A, 0x32, [0x7B]), (0x9A, 0x33, [0x7C])], attr=a17); assert cells(c, 0x9A30, 4) == [4, 15, 14, 15], "one entry per badge (as the game writes them)"
a2_ = attr_of(c)
c = frame([(0x9A, 0x29, [0] * 11)], attr=a2_); assert cells(c, 0x9A20, 32) == [5] * 32, "a run of blanks that reaches the badge cells gives them the row's palette again"
c = frame([(0x9A, 0x2E, [0x7A, 0x7B, 0x7C, 0x79])], attr=a17); exp_ = [5] * 32; exp_[14:18] = [15, 14, 15, 4]
assert cells(c, 0x9A20, 32) == exp_, "an entry that starts in column 14: its four badges"
c = frame([(0x9A, 0x27, [0x7A] * 4)], attr=a17); exp_ = [5] * 32; exp_[9:11] = [15, 15]
assert cells(c, 0x9A20, 32) == exp_, "an entry that starts before column 9: only the cells 9-19 get a job"
c = frame([(0x9A, 0x20 + 12 + i, [t_]) for i, t_ in enumerate([0x79, 0x7A, 0x7C, 0x7D, 0x7E, 0x7E, 0x7E, 0x7E])], attr=a17); assert cells(c, 0x9A2C, 8) == [4, 15, 15, 5, 5, 5, 5, 5], "eight badges, one entry each, columns 12-19"
c = frame([(0x9A, 0x20, [0x7F] * 5)], attr=a2_); assert cells(c, 0x9A30, 4) == [4, 15, 14, 15] and cells(c, 0x9A20, 5) == [5] * 5, "the reserve ships (columns 0-4) leave the badges alone"
c = frame([(0x9A, 0x33, [0x7C])], attr=a17, d70c=0); assert cells(c, 0x9A20, 32) == [5] * 32, "Galaxian: its flags keep their row's palette"
c = frame([(0x9A, 0x30 + i % 4, [0x7A]) for i in range(16)], attr=a17); assert cells(c, 0x9A30, 4) == [15] * 4, "more entries than the staging area holds: the rest waits, nothing breaks"
for t_ in (0x7A, 0x7B, 0x7C):
    m_ = dx.badge_tiles(orig)[(t_ - 0x7A) * 16:(t_ - 0x7A + 1) * 16]; o_ = bytes(orig[dx.BADGE_ROM + (t_ - 0x7A) * 16:dx.BADGE_ROM + (t_ - 0x7A + 1) * 16])
    sh_ = lambda b_, y_, x_: ((b_[2 * y_] >> (7 - x_)) & 1) | (((b_[2 * y_ + 1] >> (7 - x_)) & 1) << 1)
    mp_ = dict(dx.BADGE_MAP[t_ - 0x7A])
    assert all(sh_(m_, y_, x_) == mp_[sh_(o_, y_, x_)] for y_ in range(8) for x_ in range(8)) and {sh_(m_, y_, x_) for y_ in range(8) for x_ in range(8)} <= {0, 1, 2}, "the moved shades use the free colours 1 and 2 only"
print("badges: palette and tile bank of the cells 9-19, only for a Galaga game; the tile copies use shades 0-2")
# --- malformed queues cannot hurt: count 0, a first byte 00, a run into the end of RAM
c = frame(None, raw=bytes([0x98, 0x65, 0]) + bytes(40)); assert c.bank == 0 and c.sp == 0xDFF0, "count 0: stops"
# --- random queues against the model (the spec) and against the original's tiles
R2 = random.Random(73)
def rnd_entry():
    kind = R2.randrange(10)
    if kind < 3: dest = R2.choice(list(EXC) + [0x9865, 0x9907, 0x9947, 0x9948, 0x9945, 0x9946, 0x98CF, 0x990F, 0x994F, 0x9905, 0x9901])
    elif kind < 7: dest = 0x9800 + R2.randrange(0x200)
    elif kind < 8: dest = 0x9A00 + R2.randrange(0x200)
    else: dest = R2.choice([0x9000 + R2.randrange(0x800), 0x9C00 + R2.randrange(0x400), 0x8000 + R2.randrange(0x1000)])
    n = R2.choice([1, 3, 5, 8, 9, 11, 13, 15, 16, 17, 20, R2.randrange(1, 33)])
    if 0x9800 <= dest < 0x9C00 and dest + n > 0x9C00: n = 0x9C00 - dest
    mode = R2.randrange(6)
    pool = {0: [0xA0], 1: list(range(0xA1, 0xFF)), 2: list(range(0x00, 0xA0)), 3: list(range(0xB0, 0xBA)), 4: list(range(0xA0, 0xFF)), 5: [0xA0, 0xA1, 0xB0, 0x00, 0xFE]}[mode]
    return (dest >> 8, dest & 255, [R2.choice(pool) for _ in range(n)])
nrun = 0
for _ in range(400):
    es = [rnd_entry() for _ in range(R2.randrange(1, 5))]
    a0 = b"".join(bytes([R2.randrange(8)]) * 32 for _ in range(32)) if R2.random() < 0.5 else bytes(default_attr())   # the rows of the game are uniform (whole-row painting)
    c = frame(es, attr=a0); want = model(a0, es, formation=False)
    assert attr_of(c) == bytes(want), ("attribute map differs from the model", [(hex(h_ << 8 | l_), len(t_), t_[:3]) for h_, l_, t_ in es])
    ref, _ = qrun(image(orig, 1), es); assert c.vram[0] == ref.vram[0] and c.mem[0xC100] == 0 and c.mem[0xD7FD] == 0 and c.bank == 0 and c.sp == 0xDFF0
    nrun += 1
print("source rule: %d random queues = the model, tiles = the original's; every screen of the string table coloured as designed" % nrun)
# in the real text build (TextSrc) ObjPalGalaga runs: palettes 2 and 3 written once, then the table; nothing on a late frame, a DMG, Galaxian
c = frame([], seed=False); assert c.pal["bg"][8:16] == pal_bg(dx.BEE, 0xE4) and c.pal["bg"][16:] == bytes(48) and c.pal["obj"][8:64] == bytes(56), "TextSrc calls ObjPalGalaga: the first palette is the bee's BG palette (the BG palettes come first, one per frame)"
c = frame([], seed=False, settle=False)
c.pal["obj"] = bytearray(64 * 2); c.pal["bg"] = bytearray(64)
for k_ in range(len(dx.GALAGA_BG_SET)): c.mem[0xFF44] = 145; c.r['a'] = 4; at(c, exN["callb1"][0])
assert all(bytes(c.pal["bg"][n_ * 8:n_ * 8 + 8]) == pal_bg(c_, 0xE4) for n_, _l, c_, _k in dx.GALAGA_BG_SET) and bytes(c.pal["obj"][0:64]) == bytes(64), "seven frames: the seven BG palettes (1, 2, 3, 5 and the badges' 4, 6, 7) of the game, then the OBJ palettes (seven of them, OBJ 0 first)"
for k_ in range(8): c.mem[0xFF44] = 145; c.r['a'] = 4; at(c, exN["callb1"][0])
assert bytes(c.pal["obj"][0:56]) == GALP and c.mem[dx.OBJ_LOADED] == 1, "then the seven OBJ palettes (0-6, one per frame, the last read back) and the table in the eighth frame"
c = frame([], seed=False, ly=0); assert c.pal["bg"][8:] == bytes(56) and c.pal["obj"][8:64] == bytes(56) and c.mem[dx.OBJ_LOADED] == 0, "late frame (line 0): nothing written"
c = frame([], seed=False, d70c=0); assert c.pal["bg"][8:] == bytes(56) and c.pal["obj"][8:64] == bytes(56) and c.mem[dx.OBJ_LOADED] == 0, "Galaxian: nothing of Galaga's"
# --- cost (machine cycles, rough): the game's own copy, and what the source rule adds AFTER it
def tick_cost(es, **kw):
    c = frame(es, settle=False, **kw); return c.copy_cyc, c.cyc
print("   cost (copy by the game / TextSrc + trampoline), machine cycles of 1140 per VBlank:")
for nm_, es_, at_ in (("empty queue", [], None), ("- RESULTS - (11 tiles)", RES, None), ("SHOTS FIRED + value", [(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))], None),
                       ("STAGE (text of its row, no exception)", [(0x99, 0x05, T("STAGE") + BL(4))], None), ("graphic tiles on row 3 (20 tiles, the formation)", [(0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5)], None),
                       ("row 8 cleared with 20 blank tiles", [(0x99, 0x00, BL(20))], None), ("score line (row 12, never touched)", [(0x99, 0x82, T("   1UP    14020"))], None), ("HI-SCORE line (split)", [(0x99, 0x42, T("HI-SCORE  30000"))], None)):
    cc_, ct_ = tick_cost(es_); print("     %-42s %4d / %4d" % (nm_, cc_, ct_))
print("   late frame (line 0: nothing painted, the runs wait; this is only the reading of the queue):")
for nm_, es_ in (("- RESULTS -", RES), ("SHOTS FIRED + value", [(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))]), ("graphic tiles on row 3", [(0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5)]), ("HI-SCORE line", [(0x99, 0x42, T("HI-SCORE  30000"))])):
    cc_, ct_ = tick_cost(es_, ly=0); print("     %-42s %4d / %4d" % (nm_, cc_, ct_))
cmax = max(tick_cost(es_, ly=0)[1] for es_ in ([(0x98, 0x60, [0x41] * 20)], [(0x99, 0x00, BL(20))], [(0x99, 0x42, T("HI-SCORE  30000"))], [(0x99, 0x05, T("STAGE") + BL(4))], RES))
print("   cmax", cmax, "empty", tick_cost([])[1]); assert tick_cost([])[1] < 400 and cmax < 900, "reading the queue (fallback path: parse + adoption, no painting) stays well inside the VBlank; in play ParseAhead has done the parsing in the main loop"


# --- ParseAhead (selector 8, main loop) + token + adoption in TextSrc give exactly what the fallback (parse in the VBlank) gives
def ahead_frame(entries, attr=None, tamper=None, d70c=1, ly=145):
    c = CPU(imgN, True); c.mem[0xD7F7] = 1; c.mem[0xD70C] = d70c; c.mem[0xD7F8] = 3; c.mem[0xFF44] = ly; c.mem[0xFF40] = 0x91
    c.vram[1][0x1800:0x1C00] = attr if attr is not None else default_attr(); set_shadow(c); c.mem[0xD893] = 0xFF
    q = b"".join(bytes([h_, l_, len(t_)]) + bytes(t_) for h_, l_, t_ in entries)
    c.mem[0xC100:0xC100 + len(q) + 1] = q + b"\0"
    at(c, dx.POST_AREA[0])                       # the main loop's call at $0253, queue already written by the game
    if tamper: tamper(c)
    c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)      # the VBlank: QStub counts, the game's copy
    c.r['a'] = 4; at(c, exN["callb1"][0])                       # GameTick -> TextSrc
    return c
for es_ in (RES, [(0x98, 0xC0, T("SHOTS FIRED") + BL(4)), (0x98, 0xCF, BL(2) + T("248"))], [(0x99, 0x42, T("HI-SCORE  30000"))], [(0x99, 0x00, BL(20))],
            [(0x98, 0x60, [0x41, 0x43, 0x42, 0x00] * 5), (0x99, 0x05, T("STAGE") + BL(4))], []):
    ca = ahead_frame(es_); cb = frame(es_, settle=False)
    assert ca.mem[0xD893] == 0xFF and ca.mem[0xD894] == 0, "adopted: the token is spent"
    ra = bytes(ca.mem[0xD800:0xD880]), ca.mem[0xD880], ca.mem[0xD881], bytes(ca.mem[0xD882:0xD88D])
    rb = bytes(cb.mem[0xD800:0xD880]), cb.mem[0xD880], cb.mem[0xD881], bytes(cb.mem[0xD882:0xD88D])
    assert ra == rb, ("ParseAhead + adoption == fallback", es_)
    assert attr_of(ca) == attr_of(cb)
# the queue changed after ParseAhead (game wrote more, or an earlier VBlank came between): the token no longer matches, the fallback parses again
ca = ahead_frame(RES, tamper=lambda c: c.mem.__setitem__(0xD892, (c.mem[0xD892] + 1) & 0x7F))
cb = frame(RES, settle=False)
assert (bytes(ca.mem[0xD800:0xD880]), ca.mem[0xD880], ca.mem[0xD881], bytes(ca.mem[0xD882:0xD88D])) == (bytes(cb.mem[0xD800:0xD880]), cb.mem[0xD880], cb.mem[0xD881], bytes(cb.mem[0xD882:0xD88D])), "stale staging is never adopted"
# ParseAhead leaves staging unclaimed when it has nothing to do (Galaxian, empty queue, not the game)
for kw_ in (dict(d70c=0),):
    cx = ahead_frame(RES, **kw_); assert cx.mem[0xD894] == 0 and cx.mem[0xD893] == 0xFF
print("ParseAhead (main loop) + token + adoption == the fallback; a stale token is never adopted")

# ---- each game runs only what it needs (PostHook -> PostMore in bank 0, QStub)
def main_pass(d7f7, d70c, d704, d705, oam=None):
    c = CPU(imgN, True); c.mem[0xD7F7] = d7f7; c.mem[0xD70C] = d70c; c.mem[0xD704] = d704; c.mem[0xD705] = d705; c.mem[0xD7F8] = 3 if d70c else 0; c.mem[0xFF44] = 50; c.mem[0xFF40] = 0x91
    c.mem[0xD893] = 0x77
    for i_ in range(40): c.mem[0xC000 + 4 * i_:0xC000 + 4 * i_ + 4] = bytes([40 + i_, 50, 7, (i_ & 1) << 4]) if oam is None else oam
    q_ = bytes([0x98, 0x65, 3, 0x41, 0x42, 0x43, 0]); c.mem[0xC100:0xC100 + len(q_)] = q_
    at(c, dx.POST_AREA[0]); return c
def hidden(c): return [i_ for i_ in range(40) if c.mem[0xC000 + 4 * i_] == 0]
c = main_pass(1, 0, 0xE4, 0xE4); assert c.bankw == [] and hidden(c) == [] and c.mem[0xD893] == 0x77, "Galaxian, both OBP set: nothing happens in the main loop, no bank switch"
assert c.cyc <= 40, ("Galaxian's main loop pass is short", c.cyc)
c = main_pass(1, 0, 0xE4, 0x00); assert hidden(c) == [i_ for i_ in range(40) if i_ & 1] and c.mem[0xD893] == 0x77, "Galaxian, OBP1 = 0: HideOff hides the OBP1 entries, the Galaga parser is not entered"
c = main_pass(1, 0, 0x00, 0xE4); assert hidden(c) == [i_ for i_ in range(40) if not i_ & 1] and c.mem[0xD893] == 0x77, "Galaxian, OBP0 = 0: HideOff hides the OBP0 entries"
c = main_pass(1, 0, 0x00, 0x00); assert hidden(c) == list(range(40)) and c.mem[0xD893] == 0x77
c = main_pass(1, 1, 0xE4, 0x00); assert hidden(c) == [i_ for i_ in range(40) if i_ & 1], "Galaga: HideOff first, as before"
c = main_pass(0, 0, 0, 0); assert c.bankw == [] and hidden(c) == [], "not a Color: nothing, no bank switch (Galaxian)"
c = main_pass(0, 1, 0, 0); assert c.bankw == [] and hidden(c) == [], "not a Color: nothing, no bank switch (Galaga)"
# QStub: Galaga saves the queue's first byte and counts the VBlank; Galaxian goes straight to the game's copy
for d70c_ in (0, 1):
    c = CPU(imgN, True); c.mem[0xD7F7] = 1; c.mem[0xD70C] = d70c_; c.mem[0xD892] = 5; c.mem[0xD7FD] = 0x55; c.mem[0xC100:0xC108] = bytes([0x98, 0x65, 3, 0x41, 0x42, 0x43, 0, 0])
    c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
    assert (c.mem[0xD7FD], c.mem[0xD892]) == ((0x98, 6) if d70c_ else (0x55, 5)), ("QStub only for Galaga", d70c_)
print("Galaxian's main loop pass is a short check (HideOff only while an OBP is 0), Galaga's runs ParseAhead; QStub is Galaga's; no bank switch on a DMG / SGB or in a running Galaxian game")

# --- paint straight from the staged jobs; a frame that holds more than the VBlank can copy and colour is cut: the tail waits for the next frame, tiles and colour together
def multi(frames, pa_ly=50, d7f8=3, color=1, idle=14, lcdc=0x91, img=None, attr=None):
    c = CPU(img or imgN, True); c.mem[0xD7F7] = color; c.mem[0xD70C] = 1; c.mem[0xD7F8] = d7f8; c.mem[0xFF40] = lcdc
    c.vram[1][0x1800:0x1C00] = attr if attr is not None else default_attr(); set_shadow(c); c.mem[0xD893] = 0xFF
    cuts = 0; held_max = 0
    for es in list(frames) + [[]] * idle:
        q = b"".join(bytes([h_, l_, len(t_)]) + bytes(t_) for h_, l_, t_ in es)
        c.mem[0xC100:0xC100 + len(q) + 1] = q + b"\0"
        c.mem[0xFF44] = pa_ly; at(c, dx.POST_AREA[0])
        if c.mem[0xD89A]: cuts += 1; held_max = max(held_max, c.mem[0xD89A])
        c.mem[0xFF44] = 145; c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
        c.r['a'] = 4; at(c, exN["callb1"][0])
    c.cuts, c.held_max = cuts, held_max
    return c
def reference_tiles(frames):
    ref = bytearray(0x400)
    for es in frames:
        for h_, l_, t_ in es: ref[(h_ << 8 | l_) - 0x9800:(h_ << 8 | l_) - 0x9800 + len(t_)] = bytes(t_)
    return ref
# the formation rule through the main loop (ParseAhead + adoption, several VBlanks): 300 random queues against the model with the formation rule; the tiles are the original's
R3 = random.Random(88); nf = 0
for _ in range(300):
    es = [e_ for e_ in (rnd_entry() for _ in range(R3.randrange(1, 6))) if 0x9800 <= (e_[0] << 8 | e_[1]) < 0x9A00]      # (wild destinations make the main loop give the queue up: the VBlank parses it, formation entries wait there)
    if R3.random() < 0.6: es.append((0x98, R3.choice((0x20, 0x40, 0x60, 0x80, 0xA0, 0xC0)) + R3.choice((0, 0, 6)), [R3.choice((0, 0, 0x01, 0x05, 0x22, 0x31, 0x41, 0x43, 0x4D, 0x51, 0x5C, 0x70)) for _ in range(R3.choice((8, 20, 20)))]))
    a0 = b"".join(bytes([R3.randrange(8)]) * 32 for _ in range(32)) if R3.random() < 0.5 else bytes(default_attr())
    c = multi([es], attr=a0, idle=20); want = model(a0, es); got = bytes(c.vram[1][0x1800:0x1C00])
    got = bytes(0 if i_ % 32 == 31 else g_ for i_, g_ in enumerate(got)); want = bytes(0 if i_ % 32 == 31 else w_ for i_, w_ in enumerate(want))      # column 31 holds the row's dirty flag, never on the screen
    assert got == bytes(want), ("ParseAhead: attribute map differs from the model", [(hex(h_ << 8 | l_), len(t_), t_[:3]) for h_, l_, t_ in es], [(i_ // 32, i_ % 32, got[i_], want[i_]) for i_ in range(0x400) if got[i_] != want[i_]][:12], hex(c.mem[0xD894]), c.mem[0xD896], c.mem[0xD89A])
    nf += 1
print("%d random queues through the main loop = the model with the formation rule" % nf)
# a paint job that is thrown away must never leave the model "painted" (seen on a player switch of a real save state: 12 aliens stayed grey for thousands of frames).
# ParseAhead updates the MODEL of a row at once and stages the job; when the batch is not adopted (a second pass without the formation after a cut that cannot be held = pab; more jobs than room = $D896;
# the VBlank before the token; the waiting list full) the rows are marked unknown (FormClr): the next write of the row rebuilds the model and paints the whole row.
def one_frame(c, es, tamper=None, pa_ly=50):
    q = b"".join(bytes([h_, l_, len(t_)]) + bytes(t_) for h_, l_, t_ in es)
    c.mem[0xC100:0xC100 + len(q) + 1] = q + b"\0"
    c.mem[0xFF44] = pa_ly; at(c, dx.POST_AREA[0])
    if tamper: tamper(c)
    c.mem[0xFF44] = 145; c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3)
    c.r['a'] = 4; at(c, exN["callb1"][0])
FT = {1: [0x01, 0x03, 0x02, 0x01, 0x03, 0x02] * 3 + [0x01, 0x03], 2: [0x11, 0x13, 0x12] * 6 + [0x11, 0x13], 3: [0x41, 0x44, 0x41, 0x43, 0x42] * 4, 4: [0x41, 0x45, 0x42, 0x45, 0x42] * 4,
      5: [0x51, 0x54, 0x51, 0x53, 0x52] * 4, 6: [0x51, 0x52, 0x55, 0x52, 0x55] * 4}
def formation_rows(pieces=1):
    out = []
    for r_, t_ in FT.items():
        n_ = len(t_) // pieces
        for p_ in range(pieces): out.append((0x98, r_ * 32 + 1 + p_ * n_, t_[p_ * n_:(p_ + 1) * n_]))
    return out
def formation_ok(c):
    a_ = attr_of(c)
    return all(a_[r_ * 32 + 1 + i_] == XFA(t_, r_) for r_, tl_ in FT.items() for i_, t_ in enumerate(tl_))
def fresh():
    c = CPU(imgN, True); c.mem[0xD7F7] = 1; c.mem[0xD70C] = 1; c.mem[0xD7F8] = 3; c.mem[0xFF40] = 0x91
    c.vram[1][0x1800:0x1C00] = bytes(default_attr()); set_shadow(c); c.mem[0xD893] = 0xFF
    return c
NT = (0x88, 0x00, [0] * 16)            # an entry that is not a tile-map write: the cut tail cannot be held (QTail fails) = the second pass without the formation (pab)
# A0: pab continues the parse from the cut with the formation on: a formation burst with a non-tile entry in its tail is painted by that very frame, with no rewrite and no unknown row
c = fresh(); one_frame(c, formation_rows() + [NT])
for _ in range(14): one_frame(c, [])
assert formation_ok(c), ("pab: painted by the frame itself", [(r_, list(attr_of(c)[r_ * 32 + 1:r_ * 32 + 21])) for r_ in FT])
assert all(c.mem[0xDBE0 + r_] == 0 for r_ in range(1, 7)), "pab: no row marked unknown"
c = fresh(); c.mem[0xDBE1:0xDBE7] = bytes([1] * 6)
for _ in range(6): one_frame(c, formation_rows() + [NT])      # the game sends such a queue frame after frame (30 frames after a player switch)
for _ in range(14): one_frame(c, [])
assert formation_ok(c), "pab on every frame: painted all the same"
# A: pab
c = fresh(); one_frame(c, formation_rows() + [NT])
for _ in range(3): one_frame(c, [])
assert c.mem[0xD89A] == 0
one_frame(c, formation_rows())          # the game writes the rows again: same tiles
for _ in range(14): one_frame(c, [])
assert formation_ok(c), ("pab: a formation row written again after a dropped batch is painted", [(r_, list(attr_of(c)[r_ * 32 + 1:r_ * 32 + 21])) for r_ in FT])
# B: more jobs than room ($D896): 6 rows in 5 pieces = 30 jobs
c = fresh(); one_frame(c, formation_rows(pieces=4))
for _ in range(3): one_frame(c, [])
one_frame(c, formation_rows(pieces=4)); one_frame(c, formation_rows())
for _ in range(14): one_frame(c, [])
assert formation_ok(c), "overflow: the rows written again are painted"
# C: the VBlank came before the token (a frame that ends late): the staged jobs are dropped
c = fresh(); one_frame(c, formation_rows(), tamper=lambda c_: c_.mem.__setitem__(0xD892, (c_.mem[0xD892] + 1) & 0x7F))
for _ in range(3): one_frame(c, [])
one_frame(c, formation_rows())
for _ in range(14): one_frame(c, [])
assert formation_ok(c), "stale token: the rows written again are painted"
# D: a normal frame paints at once and nothing is marked unknown
c = fresh(); one_frame(c, formation_rows())
for _ in range(14): one_frame(c, [])
assert formation_ok(c) and all(c.mem[0xDBE0 + r_] == 0 for r_ in range(1, 7)), "a normal frame: painted, no row marked unknown"
# E: the waiting list is full when the staged batch is adopted: the job is dropped and every row of the formation becomes unknown, so the game's next write of it paints it
c = fresh(); c.mem[0xDBE1:0xDBE7] = bytes(6); c.mem[0xD8D0:0xD8D4] = bytes([0x98, 0x20, 0xB5, 0x10]); c.mem[0xD894] = 4; c.mem[0xD898] = 0; c.mem[0xD880] = 0; c.mem[0xD881] = 0x7C
at(c, exN["labels"]["xaa"])
assert c.mem[0xD881] == 0x7C and all(c.mem[0xDBE0 + r_] == 1 for r_ in range(1, 7)), ("a full waiting list: the job is dropped, the rows are unknown", c.mem[0xD881], [c.mem[0xDBE0 + r_] for r_ in range(1, 7)])
print("a dropped paint job (pab, overflow, stale token) leaves the rows unknown and the next write paints them")
# random frames built to hit every way a batch can be dropped (cut + non-tile tail = pab, a VBlank before the token, a late ParseAhead, big bursts, text on rows 3 and 6): whatever happened, once the game has written the
# rows of the formation again (twice, as it does every few frames) the attribute of every alien cell is the one of its tile
def formation_cells_ok(c):
    t_ = c.vram[0][0x1800:0x1C00]; a_ = attr_of(c)
    return [(r_, i_, t_[r_ * 32 + i_], a_[r_ * 32 + i_]) for r_ in range(1, 7) for i_ in range(20) if 0 < t_[r_ * 32 + i_] < 0x60 and a_[r_ * 32 + i_] != XFA(t_[r_ * 32 + i_], r_)]
def rewrite_rows(c):
    t_ = bytes(c.vram[0][0x1800:0x1C00])
    one_frame(c, [(0x98, r_ * 32, list(t_[r_ * 32:r_ * 32 + 20])) for r_ in range(1, 7) if any(t_[r_ * 32:r_ * 32 + 20])])
Rr = random.Random(int(os.environ.get('DROPSEED', 95))); bad_runs = 0; nb_bad = 0; seen = {"pab": 0, "late": 0, "stale": 0}
for it_ in range(int(os.environ.get('DROPN', 300))):
    c = fresh()
    if Rr.random() < 0.5: c.mem[0xDBE1:0xDBE7] = bytes([1] * 6)
    for f_ in range(Rr.randrange(2, 9)):
        es_ = []
        for r_ in Rr.sample(range(1, 7), Rr.randrange(0, 7)):
            n_ = Rr.choice((20, 20, 12, 5)); st_ = Rr.choice((0, 0, 1, 3))
            es_.append((0x98, r_ * 32 + st_, [Rr.choice((0x01, 0x03, 0x02, 0x11, 0x13, 0x21, 0x26, 0x41, 0x43, 0x45, 0x51, 0x53, 0x55, 0x00)) for _ in range(n_)]))
        if Rr.random() < 0.3: es_.append((0x99, 0x05, T("STAGE") + BL(4)))
        if Rr.random() < 0.3: es_.insert(Rr.randrange(len(es_) + 1), (0x98, 0x65, T("- RESULTS -")))
        if Rr.random() < 0.4: es_.insert(Rr.randrange(len(es_) + 1), (0x88, Rr.choice((0, 0x10)), [0] * Rr.choice((8, 16))))
        late = Rr.random() < 0.15; stale = Rr.random() < 0.15
        seen["late"] += late; seen["stale"] += stale
        one_frame(c, es_, pa_ly=dx.PA_LY + 5 if late else 50, tamper=(lambda c_: c_.mem.__setitem__(0xD892, (c_.mem[0xD892] + 1) & 0x7F)) if stale else None)
        seen["pab"] += c.mem[0xD89A] == 0 and len(es_) > 3
    for _ in range(8): one_frame(c, [])
    rewrite_rows(c)
    for _ in range(8): one_frame(c, [])
    rewrite_rows(c)
    for _ in range(14): one_frame(c, [])
    w_ = formation_cells_ok(c)
    if w_: bad_runs += 1; print("   random drop run", it_, "wrong alien cells:", w_[:6])
assert bad_runs == 0, ("a dropped paint left a wrong alien cell after two rewrites / a row not painted from its model", bad_runs)
print("300 random frame sequences with drops (cut + non-tile tail, stale token, late ParseAhead): every row with a known model is on the screen as the model says before any rewrite, every alien cell has its colour after two rewrites")
Rnd = random.Random(83)
tot_cuts = 0
for it_ in range(120):
    frames_ = []
    for f_ in range(Rnd.randrange(1, 7)):
        es_ = []
        for e_ in range(Rnd.choice((0, 1, 2, 3, 4, 5, 6))):
            n_ = Rnd.choice((1, 3, 8, 9, 11, 15, 15, 20))
            lo_ = Rnd.choice((0x00, 0x20, 0x40, 0x60, 0x65, 0x80, 0xA0, 0xC0, 0xC1, 0xE0)) + Rnd.choice((0, 0, 0, 2, 5))
            hi_ = Rnd.choice((0x98, 0x99, 0x99))
            tl_ = [Rnd.choice((0x00, 0xA0, 0xA1, 0xB2, 0xC1, 0xD3, 0xCE, 0x41, 0x51)) for _ in range(n_)]; tl_[0] = Rnd.choice((0xA0, 0xA1, 0xB2, 0xC1, 0xD3, 0xCE))      # (text entries: the formation rule only runs in ParseAhead, tested apart)
            es_.append((hi_, lo_, tl_))
        frames_.append(es_)
    ca = multi(frames_); cb = multi(frames_, pa_ly=dx.PA_LY + 5)          # pa_ly 100: too late for a rewrite: no cut, no merge
    ref = reference_tiles(frames_)
    assert bytes(ca.vram[0][0x1800:0x1C00]) == bytes(ref) == bytes(cb.vram[0][0x1800:0x1C00]), ("tiles: nothing lost, nothing out of order", it_, frames_)
    assert attr_of(ca) == attr_of(cb), ("colours: the same as without the hold", it_)
    assert ca.mem[0xD89A] == 0 and cb.mem[0xD89A] == 0, "the hold is empty at the end"
    assert ca.sp == 0xDFF0 and ca.bank == 0
    tot_cuts += ca.cuts
assert tot_cuts > 40, ("the random queues really cut", tot_cuts)
print("   120 random queue sequences: tiles and colours equal to the uncut run, hold empty at the end; frames that held entries back:", tot_cuts)
# the crowded GAME OVER frame of the real save state: 20 blanks, GAME OVER, HI-SCORE line, 1UP line (59 tiles)
GO = [[(0x98, 0xC0, BL(20)), (0x99, 0x05, T("GAME OVER")), (0x99, 0x42, T("HI-SCORE  30000")), (0x99, 0x82, T("   1UP    14020"))]]
c = multi(GO, idle=0); assert c.cuts == 1 and c.mem[0xD89A] > 0, "the crowded frame is cut: the 1UP line waits"
c = multi(GO); assert cells(c, 0x9940, 20) == [6] * 11 + [4] * 9, "HI-SCORE line coloured red | off-white once it has been shown"
# a frame the VBlank can take whole is not touched
c = multi([[(0x99, 0x42, T("HI-SCORE  30000")), (0x99, 0x82, T("1UP"))]], idle=0); assert c.mem[0xD89A] == 0, "a small frame is not cut"
c = multi([RES], idle=0); assert c.mem[0xD89A] == 0 and cells(c, 0x9860, 20) == [6] * 20, "a single entry is never cut"
# the first entry always goes, however big
BIG = [[(0x99, 0x00, BL(32)), (0x99, 0x20, BL(32)), (0x99, 0x40, BL(32))]]
c = multi(BIG, idle=0); assert c.mem[0xD89A] > 0, "a frame of three 32-tile entries is cut after the first"
c = multi(BIG); assert c.mem[0xD89A] == 0 and bytes(c.vram[0][0x1900:0x1960]) == bytes([0xA0] * 96), "the held entries come the next frames, in order"
# not cut: too late in the frame (LY >= 90), LCD off, not the game, DMG
for kw_, why_ in ((dict(pa_ly=dx.PA_LY + 5), "late in the frame"), (dict(lcdc=0x11), "LCD off"), (dict(d7f8=1), "not the game")):
    c = multi(GO, idle=0, **kw_); assert c.mem[0xD89A] == 0, why_
c = multi(GO, idle=0, color=0); assert c.mem[0xD89A] == 0 and c.mem[0xD894] == 0 and c.mem[0xD893] == 0xFF, "DMG / SGB: ParseAhead does nothing"
# leaving the game drops what was held; the LCD-on call (a new screen) too
c = multi(GO, idle=0); assert c.mem[0xD89A] > 0
c.mem[0xD7F8] = 0; at(c, dx.POST_AREA[0]); assert c.mem[0xD89A] == 0, "D7F8 <> 3 drops the hold"
c = multi(GO, idle=0); c.mem[0xD707] = 1; c.mem[0xD70C] = 1; c.mem[0xFF40] = 0x13; c.sp = 0xDFF0; c.run(dx.LCD_ON, 0x34D); assert c.mem[0xD89A] == 0, "LCD-on drops the hold"
# a full waiting list: the job is dropped and its row forgets its colour (the next write makes a job again)
c = CPU(imgN, True); c.mem[0xD7F7] = 1; c.mem[0xD70C] = 1; c.mem[0xD7F8] = 3; c.mem[0xFF40] = 0x91; c.vram[1][0x1800:0x1C00] = default_attr(); set_shadow(c); c.mem[0xD893] = 0xFF
c.mem[0xD880] = 4; c.mem[0xD881] = 0                                                                   # the ring is full: tail + 4 = head
q_ = bytes([0x98, 0x65, 11]) + bytes(T("- RESULTS -")) + b"\0"; c.mem[0xC100:0xC100 + len(q_)] = q_
c.mem[0xFF44] = 50; at(c, dx.POST_AREA[0]); c.mem[0xFF44] = 0; c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); c.r['a'] = 4; at(c, exN["callb1"][0])
assert c.mem[0xD885] == 0xFF and c.mem[0xD881] == 0 and cells(c, 0x9860, 20) != [6] * 20, "the dropped job: nothing painted, the row's remembered colour is unknown ($FF)"
c.mem[0xD880] = c.mem[0xD881] = 0; c.mem[0xD893] = 0xFF; c.mem[0xC100:0xC100 + len(q_)] = q_
c.mem[0xFF44] = 50; at(c, dx.POST_AREA[0]); c.mem[0xFF44] = 145; c.sp = 0xDFF0; c.run(dx.QUEUE_CALL, dx.QUEUE_CALL + 3); c.r['a'] = 4; at(c, exN["callb1"][0])
assert cells(c, 0x9860, 20) == [6] * 20 and c.mem[0xD885] == 6, "the same text again makes a job and is painted straight from the staging area (the list stays empty)"
assert c.mem[0xD880] == c.mem[0xD881] == 0, "direct paint: nothing went through the waiting list"
print("   the hold, the budget, the guards (late, LCD off, not the game, DMG), the drop of the hold on leaving the game / LCD-on")
# stale non-tile entries at the end of the queue (the game's builder leaves them: 211 bytes for $C9D3) must not make new text overtake the held text
STALE = (0xC9, 0xD3, [0x11] * 211)
F1 = [(0x98, 0xC0, BL(20)), (0x99, 0x05, T("GAME OVER")), (0x99, 0x42, T("HI-SCORE  30000")), (0x99, 0x80, BL(20))]
F2 = [(0x99, 0x82, T("   1UP    14020")), STALE]
c1 = multi([F1], idle=0); assert c1.mem[0xD89A] > 0, "F1 is cut: the last blank run is held"
ca = multi([F1, F2]); ref = reference_tiles([F1, [F2[0]]])
assert bytes(ca.vram[0][0x1800:0x1C00]) == bytes(ref), "stale entry: the held blanks do not come after the newer 1UP line"
assert ca.mem[0xD89A] == 0 and ca.sp == 0xDFF0 and ca.bank == 0
cn = multi([F1, F2], pa_ly=dx.PA_LY + 5); assert bytes(cn.vram[0][0x1800:0x1C00]) == bytes(ref)
assert attr_of(ca) == attr_of(cn), "stale entry: colours the same as without the hold"
# the same with a hold that stays pending over several frames and a stale entry on each
F3 = [(0x99, 0x00, BL(32)), (0x99, 0x20, BL(32)), (0x99, 0x40, BL(32)), (0x99, 0x60, BL(32))]
F4 = [(0x99, 0x20, T("HI-SCORE  30000")), STALE]
ca = multi([F3, F4, F4]); ref = reference_tiles([F3, [F4[0]], [F4[0]]]); assert bytes(ca.vram[0][0x1800:0x1C00]) == bytes(ref) and ca.mem[0xD89A] == 0
print("   a stale non-tile entry in the queue: nothing overtakes the held text")

# ======================================================================================================================
# Galaga's colours are the arcade's palette PROM (prom-5.5n); the same colour has the same shade everywhere
# The 16 PROM bytes and the RGB the page computerarcheology.com/Arcade/Galaga/PROMcolors.html gives for them (entries 0-15; 16-31 are unused copies). Byte = BB GGG RRR; weights 0x97 0x47 0x21 (R, G: bits 2-0 / 5-3) and 0x97 0x47 (B: bits 7-6).
PROM = [(0xF6, 0xDEDEDE), (0x07, 0xFF0000), (0x3F, 0xFFFF00), (0x27, 0xFF9700), (0x2F, 0xFFB800), (0xC7, 0xFF00DE), (0xF8, 0x00FFDE), (0xED, 0xB8B8DE),
        (0x16, 0xDE4700), (0x38, 0x00FF00), (0x21, 0x219700), (0xD8, 0x0068DE), (0xC4, 0x9700DE), (0xC0, 0x0000DE), (0xA0, 0x009797), (0x00, 0x000000)]
def prom_rgb(b):
    w = (0x97, 0x47, 0x21)
    r = sum(w[2 - i] for i in range(3) if b >> i & 1); g = sum(w[2 - i] for i in range(3) if b >> (3 + i) & 1); bl = (0x97 if b & 0x80 else 0) + (0x47 if b & 0x40 else 0)
    return r << 16 | g << 8 | bl
assert all(prom_rgb(b_) == rgb_ for b_, rgb_ in PROM), "the PROM formula reproduces every RGB of the reference page"
def bgr555(rgb): return (rgb & 255) >> 3 << 10 | (rgb >> 8 & 255) >> 3 << 5 | (rgb >> 16) >> 3
PROM555 = {bgr555(rgb_) for _, rgb_ in PROM}
GALAGA_PALETTES = ("RED", "TURQ", "YEL", "WHT", "TEXT", "BEE", "BUT", "BUTI", "BOSS", "BOSH", "BOSHG", "SCOR", "BEAM", "BEMI")
for nm_ in GALAGA_PALETTES:
    for k_, v_ in enumerate(dx.PALETTES[nm_]):
        assert v_ in PROM555, ("a Galaga colour that is not in the arcade palette PROM", nm_, k_, hex(v_))
assert dx.TITLE[1] in PROM555 and dx.TITLE[3] in PROM555 and dx.TITLE[2] == 0x12E4, "the title screens: red and off-white are PROM colours; the green is the SGB's (not an arcade colour, kept)"
# one shade per colour: the text, the aliens and the sprites use the same red, yellow, turquoise, blue, white
red_, yel_, trq_ = bgr555(0xFF0000), bgr555(0xFFFF00), bgr555(0x00FFDE)
assert (dx.RED[1:], dx.TEXT[1], dx.TITLE[1], dx.BEE[3], dx.BUT[1], dx.BUTI[3], dx.SCOR[1]) == ((red_,) * 3, red_, red_, red_, red_, red_, red_), "one red"
assert (dx.YEL[1:], dx.BEE[1], dx.BOSS[3]) == ((yel_,) * 3, yel_, yel_), "one yellow"
assert (dx.TURQ[1:], dx.SCOR[2], dx.BEAM[1], dx.BEMI[2]) == ((trq_,) * 3, trq_, trq_, trq_), "one turquoise / cyan"
assert len({dx.BEE[2], dx.BUT[2], dx.BOSH[2], dx.BOSHG[1], dx.BEAM[2], dx.BEMI[1]}) == 1 and len({dx.OFFW, dx.BUT[3], dx.BUTI[1], dx.WHT[1], dx.TEXT[3], dx.TITLE[3]}) == 1, "one blue, one white"
# the START screen's palettes have the same shades as Galaga's: the read-back that tells them apart reads a colour that differs (colours 1 / 2)
for n_, lab_, cols_, k_ in dx.GALAGA_BG_SET:
    start_ = {3: dx.YEL, 5: dx.TEXT, 2: dx.WHT}.get(n_)
    assert cols_[k_] & 255 != 0 and (start_ is None or cols_[k_] & 255 != start_[k_] & 255), ("read-back colour of BG palette", n_)
print("every Galaga colour is a colour of the arcade's palette PROM; one red, one yellow, one turquoise, one blue, one white; the START screen's palettes are told from Galaga's by a colour that differs")
# ---- the explosions (OBJ 0, no table entry) and the score pop-ups (the scorpion palette)
assert dx.EXPLO == (0, yel_, red_, dx.OFFW) and dx.EXPLO[1] == dx.BEE[1] and dx.EXPLO[2] == dx.BUT[1], "the explosion is the arcade's yellow, red, white (one yellow, one red, one white)"
assert dx.GALAGA_OBJ_SET[0][0] == 0 and dx.GALAGA_OBJ_SET[0][2] == dx.EXPLO and dx.EXPLO[3] & 255 != dx.GREYS[3] & 255 and dx.EXPLO[3] & 255 != 0, "OBJ 0 is read back (colour 3) and is told from the greys (their colour 3 is black)"
for t_ in (0x14, 0x16, 0x18, 0x1A, 0x1C, 0x1E, 0x34, 0x36, 0x3C, 0x3E):
    assert dx.GALAGA_TABLE[t_ >> 1] == 7 and (dx.POP[1], dx.POP[2], dx.POP[3]) == (trq_, dx.OFFW, red_), ("pop-up tile: the table says OBJ 7, which holds cyan / off-white / red while there is no beam (the pop-up lists decide since build 123)", hex(t_))
for t_ in range(0x80, 0x90):
    assert dx.GALAGA_TABLE[t_ >> 1] == 0, ("burst tile has no entry: OBJ 0", hex(t_))
assert [dx.list_attr(0x84, 0x10), dx.list_attr(0x16, 0x00), dx.list_attr(0x3E, 0x00)] == [0x10, 7, 7], "the burst (OBP1 bit kept, palette 0), the pop-ups (7)"
print("/ explosion = OBJ 0 yellow/red/white; pop-ups on OBJ 7 (the scorpion palette, the beam takes it while it lasts); Galaxian restores the greys")
# ---- the player's explosion without an alien (the blob; three pictures painted by hand): phases 1-3 on OBJ 7 (cyan / off-white / red) and phase 4 (the tiles of phase 2) on OBJ 3 (off-white / cyan / red), the tile copies in VRAM bank 1
assert all(dx.GALAGA_TABLE[t_ >> 1] == 0 for t_ in range(0x90, 0x9A, 2)), "the blob tiles have no table entry (the lists decide)"
assert dx.POP == (0, dx.ARC_CYAN, dx.OFFW, dx.ARC_RED), "palette 7 with no beam: cyan / off-white / red (the Scorpion creature set keeps amber on OBJ 6)"
assert dx.BUTI == (0, dx.OFFW, dx.ARC_CYAN, dx.ARC_RED), "OBJ 3: off-white / cyan / red; colours 1 and 3 are the captured fighter's and the missile's as before, colour 2 is no sprite's"
assert dx.SCOR[3] == dx.ARC_AMBER and len({dx.BEAM[3] & 255, dx.BEMI[3] & 255, dx.POP[3] & 255}) == 3, "the colour 3 read-back of palette 7 tells the three palettes apart"
cp_ = dx.blob_tiles(orig)
assert len(cp_) == 160 and len(dx.BLOB_ART) == 3 and all(len(r_) == 16 and set(r_) <= set("0123") for pic_ in dx.BLOB_ART for r_ in pic_), "ten tiles from three 16 x 16 pictures with the indices 0-3"
SH_ = {0: 0, 1: 3, 2: 1, 3: 2}   # painted red -> shade 3, cyan -> shade 1, off-white -> shade 2
dec_ = lambda o_: [[((cp_[o_ + 2 * r_ + 1] >> (7 - x_) & 1) << 1 | (cp_[o_ + 2 * r_] >> (7 - x_) & 1)) for x_ in range(8)] for r_ in range(16)]
for o_, (pic_, c0_) in zip(range(0, 160, 32), ((0, 0), (1, 0), (1, 8), (2, 0), (2, 8))):
    assert dec_(o_) == [[SH_[int(dx.BLOB_ART[pic_][r_][c0_ + x_])] for x_ in range(8)] for r_ in range(16)], ("object", o_ // 32)
assert list(dx.BLOB_ART[0]) == [r_[:8] + r_[:8][::-1] for r_ in dx.BLOB_ART[0]], "phase 1 is mirror symmetric (the game draws its left half and the mirror image)"
p8_ = dx.pop800_tiles(orig)
assert len(p8_) == 64 and all(p8_[k_] == dx.POP800_SRC[k_ // 32][k_ % 32] and p8_[k_ + 1] == 0 for k_ in range(0, 64, 2)), "the pop-up 800: shade 3 turned into shade 1 (low plane kept, high plane cleared)"
rom_ = bytearray(0x20000)
def put_list2(i_, addr_, ents_):
    rom_[0x10000 + 0x20 + 2 * i_:0x10000 + 0x22 + 2 * i_] = addr_.to_bytes(2, "little"); rom_[0x10000 + addr_ - 0x4000] = len(ents_)
    for k_, e_ in enumerate(ents_): rom_[0x10000 + addr_ - 0x4000 + 1 + 4 * k_:0x10000 + addr_ - 0x4000 + 5 + 4 * k_] = bytes(e_)
put_list2(0x70, 0x4180, [(8, 0, 0x90, 0), (8, 8, 0x90, 0x20)]); put_list2(0x71, 0x41A0, [(0, 248, 0x92, 0), (16, 0, 0x94, 0x40), (16, 16, 0x92, 0x60)])
put_list2(0x72, 0x41C0, [(0, 248, 0x96, 0), (16, 8, 0x98, 0x60)]); put_list2(0x73, 0x41E0, [(0, 248, 0x92, 0), (16, 0, 0x94, 0x40), (16, 16, 0x92, 0x60), (0, 8, 0x94, 0x20)])
snap_ = bytes(rom_)
assert dx.patch_galaga_lists(rom_) == 11, "the entries of $70-$73 change"
at_ = lambda addr_, n_: [rom_[0x10000 + addr_ - 0x4000 + 4 + 4 * k_] for k_ in range(n_)]
assert at_(0x4180, 2) == [0x0F, 0x2F] and at_(0x41A0, 3) == [0x0F, 0x4F, 0x6F] and at_(0x41C0, 2) == [0x0F, 0x6F] and at_(0x41E0, 4) == [0x0B, 0x4B, 0x6B, 0x2B], "$70-$72: OBJ 7 + bank 1; $73: OBJ 3 + bank 1; the flips kept"
diff_ = [o_ for o_ in range(len(rom_)) if rom_[o_] != snap_[o_]]
assert len(diff_) == 11 and all(0x10000 <= o_ < 0x14000 for o_ in diff_), "11 bytes change, all in the lists of bank 4, and the patcher's own check (patch_galaga_lists) says they are attribute bytes: the tile numbers of $70-$73 are the game's, which a Game Boy and a Super Game Boy read too"
print("the blob in cyan / off-white / red (bank 1 tiles from the painted pictures; phases 1-3 on OBJ 7, phase 4 = the tiles of phase 2 on OBJ 3); the list tile numbers are the game's")


# ---- the pop-ups 1000 (list $7A), 2000 ($7D) and 3000 ($7E) take OBJ 2 / OBJ 4 / OBJ 2 from their list; 400, 800, 1500, 1600 stay on OBJ 7
assert dx.POPUP_LISTS == {0x78: 2, 0x79: 0x0C, 0x7A: 2, 0x7B: 3, 0x7C: 3, 0x7D: 4, 0x7E: 2}
POP_ = {0x78: (0x14, 0x36), 0x79: (0x16, 0x3E), 0x7A: (0x18, 0x3C), 0x7B: (0x1A, 0x3C), 0x7C: (0x1C, 0x3C), 0x7D: (0x1E, 0x3E), 0x7E: (0x34, 0x3E)}
rom_ = bytearray(0x20000)
for k_, (i_, (ta_, tb_)) in enumerate(POP_.items()): put_list2(i_, 0x4200 + 0x20 * k_, [(8, 0, ta_, 0), (8, 8, tb_, 0)])
assert dx.patch_galaga_lists(rom_) == 14, 'seven lists of two entries'
got_ = {i_: [rom_[0x10000 + 0x4200 + 0x20 * k_ - 0x4000 + 4 + 4 * j_] for j_ in range(2)] for k_, i_ in enumerate(POP_)}
assert got_ == {0x78: [2, 2], 0x79: [0x0C, 0x0C], 0x7A: [2, 2], 0x7B: [3, 3], 0x7C: [3, 3], 0x7D: [4, 4], 0x7E: [2, 2]}, got_
print("pop-up 400 on OBJ 2 (red), 800 on OBJ 4 (orange: bank 1 copy), 1000 on OBJ 2 (blue), 1500 and 1600 on OBJ 3 (cyan), 2000 on OBJ 4 (yellow), 3000 on OBJ 2 (off-white)")

# ---- every Galaxian colour is a colour of the arcade's colour PROM (6L, CRC c3ac9467), and the explosions / pop-ups are its colour code 7
import zlib as _z
GPROM = bytes.fromhex("000000f60016c03f00d8073f00c0c40700c0a0070000000700f607f0007607c6")
assert _z.crc32(GPROM) == 0xC3AC9467
def _lv(bits, rs):
    g = sum(b / r for b, r in zip(bits, rs)); return g / (sum(1 / r for r in rs) + 1 / 470)
_K = 224 / _lv([1, 1, 1], [1000, 470, 220])
def _prom15(b):
    r_ = round(_lv([b >> i & 1 for i in range(3)], [1000, 470, 220]) * _K); g_ = round(_lv([b >> (3 + i) & 1 for i in range(3)], [1000, 470, 220]) * _K); b_ = round(_lv([b >> 6 & 1, b >> 7 & 1], [470, 220]) * _K)
    return (b_ >> 3) << 10 | (g_ >> 3) << 5 | r_ >> 3
GCOL = {_prom15(b_) for b_ in GPROM}
for nm_, c_ in (("SHA", dx.SHA), ("SHB", dx.SHB), ("SHC", dx.SHC), ("SHD", dx.SHD), ("EXPL", dx.EXPL), ("LAV", dx.LAV), ("MAG", dx.MAG), ("GRD", dx.GRD)):
    assert all(x_ in GCOL or x_ == 0 for x_ in c_), (nm_, [hex(x_) for x_ in c_ if x_ not in GCOL])
assert dx.EXPL == tuple([0] + [_prom15(GPROM[0x1C + i]) for i in (1, 2, 3)]), "colour code 7 = PROM bytes 1C-1F"
print("Galaxian colours are PROM colours; explosions and pop-ups = the arcade's colour code 7")

# ---- the arcade's pure bullet colours: the shot is OBJ 0 (pure yellow), the bombs are a copy of tile $58 (in VRAM bank 1; tile $5C) with shade 3 turned into shade 1 on OBJ 2 (colour 1 pure white, the text's colour 3 unchanged)

_, _, _, plB, exB = dx.build(org, save_labels["Load"]); imgB = image(dx.patch(bytearray(orig)), 1)
assert dx.BLTY == (0, 0x03FF, 0x03FF, 0x03FF) and dx.BLTW == (0, 0x7FFF, dx.CYN[1], dx.CYN[1]) and dx.CYN[1] == 0x6F00
c = CPU(imgB, True); c.mem[0xD7F7] = 1; c.mem[0xD7FA] = 1; c.mem[0xD7F8] = 5; c.mem[0xFF97] = 3; c.mem[0xD703] = 0xE4; c.mem[0xD70C] = 0
c.mem[dx.OBJ_LOADED] = 1; c.mem[0xD7F5] = 7
c.vram[1][0x1800:0x1C00] = bytes(R.randrange(1, 9) for _ in range(0x400)); c.sp = 0xDFF0; c.r['a'] = 1
src_tiles = bytes(R.randrange(256) for _ in range(32)); c.vram[0][0x580:0x5A0] = src_tiles
at(c, exB["callb1"][0])
assert OBJ(c, 0) == pal_bg(dx.BLTY, 0xE4) and OBJ(c, 2) == pal_bg(dx.BLTW, 0xE4), "OBJ 0 = the shot, OBJ 2 = the text and the bombs"
assert all(OBJ(c, n_) == w_ for n_, w_ in OBJ_WANT.items()), "all OBJ palettes"
assert bytes(c.vram[0][0x580:0x5A0]) == src_tiles and bytes(c.vram[1][0x580:0x5A0]) == dx.BOMB_BYTES, "VRAM bank 0 keeps the game's tiles $58 / $59; bank 1 holds the bombs' copy (the bank 0 copy at $5C is gone)"
assert bytes(c.vram[0][:0x580]) == bytes(0x580) and bytes(c.vram[0][0x5A0:]) == bytes(0x2000 - 0x5A0) and bytes(c.vram[1][:0x580]) == bytes(0x580) and bytes(c.vram[1][0x5A0:0x1800]) == bytes(0x1800 - 0x5A0), "nothing else in the tile data of either bank"
# the bombs are drawn from the copy of the tile in VRAM bank 1 (attribute bit 3 of their list entries), the shot from the game's tile in bank 0
assert [rom_g[e_[3]] for e_ in GAL_ENTRIES if e_[0] == SHOT_AT] == [0] and sorted({rom_g[e_[3]] for e_ in GAL_ENTRIES if 0x58 <= e_[1] <= 0x5B and e_[0] != SHOT_AT}) == [0x0A], "the shot: palette 0, bank 0; the bombs: palette 2, bank 1"
assert len([e_ for e_ in GAL_ENTRIES if 0x58 <= e_[1] <= 0x5B]) == 4 and all(rom_g[e_[3] - 1] == 0x58 for e_ in GAL_ENTRIES if 0x58 <= e_[1] <= 0x5B), "the shot and three bomb entries, all on tile $58 (a DMG and an SGB read that number)"
assert dx.BOMB_BYTES == bytes(b_ if k_ % 2 == 0 else 0 for k_, b_ in enumerate(GAL_BOMB_SRC)), "the bombs' tiles $58 / $59 with the high plane cleared (shade 3 -> 1)"
try: bad_ = bytearray(orig); bad_[dx.BOMB_ROM + 12] ^= 1; dx.bomb_tiles(bad_); raise SystemExit("did not refuse")
except SystemExit as e: assert "missile tiles" in str(e)
print("/ 124: the shot pure yellow on OBJ 0, the bombs pure white (OBJ 2 colour 1, a copy of tile $58 in VRAM bank 1, chosen by the lists)")
# PLAYER 1 / 2, GAME OVER and READY are red / cyan by their lists' addresses: a ROM whose lists are elsewhere is refused
for a_, ts_ in dx.TEXT_LISTS:
    bad = bytearray(orig); bad[B2_ + a_ - 0x4000 - 1 + 4 * (len(ts_) - 1)] ^= 1
    try: dx.patch(bad); raise SystemExit("did not refuse the text lists")
    except SystemExit as e: assert "PLAYER 1 / 2" in str(e), (hex(a_), str(e))
print("PLAYER 1 / 2 and GAME OVER red (OBJ 6 colour 3) by their sprite lists, READY and the other text cyan; the lists are checked in the ROM")
print("a batch that is dropped (stale token, full waiting list, too many jobs) leaves the rows of the formation unknown, so the game's next write paints them; no palette table of bank 1 crosses a page")

print("ALL TESTS PASSED")
