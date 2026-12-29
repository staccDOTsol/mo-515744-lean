> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-515744-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 515744 (`google-deepmind/formal-conjectures#12786`: is every prime `p >= 3` expressible as `2 * p1 - p2` for distinct primes `p1, p2`?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow515744`)

All 8 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero imports, zero `sorry`, zero `native_decide`, zero `set_option`):

- `pairwise_distinct`: any witness satisfies `p != p1`, `p != p2`, and `p1 != p2`.
- `three_ap_dichotomy`: every witness forms either a strictly ascending (`p < p1 < p2`) or strictly descending (`p2 < p1 < p`) 3-term prime arithmetic progression.
- `witness_odd_and_ge_three`: for any odd prime `p >= 3`, both `p1` and `p2` are odd and `>= 3` (never `2`).
- `mod_three_eq_of_gt_three`: if `p, p1, p2 > 3`, then `p % 3 = p1 % 3 = p2 % 3`.
- `diff_dvd_six`: if `p, p1, p2 > 3` and `p < p1`, then `6 | (p1 - p)`.
- `test_p_3` (`(5, 7)`) & `test_p_13` (`(37, 61)`): matching FC#12786 test cases.
- `all_odd_primes_le_100`: every odd prime `p <= 100` (all 24 odd primes `3..97`) satisfies `HasDiffLemoine p`.

Note: `MO515744.lean` includes trailing `#print axioms` statements at lines 261-268 so running `lean` prints axiom usage directly.

## Contents

- `MO515744.lean` (`270` lines, `12,170` bytes, SHA256 `867642d1b7ff518dc6f9ef92ec8079eeb23b4d5e9b459bcd81bf9f0baa7d363b`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO515744.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjecture for all primes `p >= 3` remains open.
