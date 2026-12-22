# palomar-qldpc-128-16-9-lean4: Machine-Checked Pure-Kernel Lean 4 Proof of the `[[128, 16, 9]]` Weight-6 Girth-6 CSS qLDPC Code

Self-contained Lean `4.36.0` + Mathlib pure-kernel formalization (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) certifying the official merged [`unitaryfoundation/qldpc-challenge` PR #13820](https://github.com/unitaryfoundation/qldpc-challenge/pull/13820) **`[[128, 16, 9]]`** weight-6, girth-6 pair-partition-CPM CSS qLDPC code (`kd^2/n = 10.125`, rate `1/8`).

## Code Construction

Both `H_X` and `H_Z` are `56 x 128` binary parity-check matrices over `GF(2) = ZMod 2` constructed from `7 x 16` circulant permutation matrix (CPM) shift tables mod `8` (`cpmMatrix shiftX`, `cpmMatrix shiftZ`). Every row has exact weight `6`, every pair of distinct rows in `H_X` (and in `H_Z`) shares at most `1` column (Tanner girth `>= 6`, zero 4-cycles), and the `Z_8` cyclic block-shift automorphism acts on the 16 blocks of 8 qubits.

## Formalized Headline Theorem

All exact parameters are bundled into one compared theorem `QLDPC128_16_9.qldpc_128_16_9_parameters` (declared in `Challenge.lean` and proved in `Solution.lean` without importing `Challenge.lean`):

1. **CSS orthogonality**: `forall i l : Fin 56, sum_j HX i j * HZ l j = 0` over `ZMod 2`.
2. **Uniform check weight `w = 6`**: `hammingWeight (HX i) = 6` and `hammingWeight (HZ i) = 6` for all `i : Fin 56`.
3. **Tanner girth `>= 6` (zero 4-cycles)**: `rowOverlap HX i1 i2 <= 1` and `rowOverlap HZ i1 i2 <= 1` for all `i1 != i2`.
4. **Exact logical dimension `k = 16`**: full `GF(2)`-rank `56` for both `HX` and `HZ` (linear independence of all 56 rows of `HX` and all 56 rows of `HZ`, proved via explicit right-inverse matrices `RX`, `RZ`), certifying `k = 128 - 56 - 56 = 16`.
5. **Exact X-distance `d_X = 9`**: every X-logical `v in ker(H_Z) \ rowspace(H_X)` satisfies `9 <= hammingWeight v`, proved via `Z_8` cyclic orbit reduction and 16 pure-kernel `rfl`-verified branch-and-bound refutation trees (`32,928` nodes), plus an explicit weight-9 X-logical witness `witnessX` supported on `{0, 1, 20, 28, 40, 49, 77, 101, 127}`.
6. **Exact Z-distance `d_Z = 9`**: every Z-logical `v in ker(H_X) \ rowspace(H_Z)` satisfies `9 <= hammingWeight v`, proved via `Z_8` cyclic orbit reduction and 16 pure-kernel `rfl`-verified branch-and-bound refutation trees (`33,432` nodes), plus an explicit weight-9 Z-logical witness `witnessZ` supported on `{0, 8, 21, 29, 37, 39, 47, 74, 123}`.

## Verification

```bash
lake build
```

Builds both `Challenge` and `Solution` with zero errors and zero warnings in `Solution.lean`. Axiom audit confirms `QLDPC128_16_9.qldpc_128_16_9_parameters` depends only on `[propext, Classical.choice, Quot.sound]`.
