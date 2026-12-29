/-
  MO515744.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 515744 (google-deepmind/formal-conjectures#12786):
  "Is every prime p >= 3 expressible as 2*p1 - p2 for distinct primes p1, p2?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO515744.lean

  Scope (honest):
  - Defines `Prime` (proved equivalent to computable `isPrime`) and the exact
    predicate `HasDiffLemoine p := exists p1 p2, Prime p1 /\ Prime p2 /\ p1 != p2 /\ p + p2 = 2 * p1`
    matching FC#12786.
  - All-p unconditional structural theorems:
    * `pairwise_distinct`: any witness satisfies p != p1, p != p2, and p1 != p2.
    * `witness_odd_and_ge_three`: for any odd prime p >= 3, both p1 and p2 are
      odd and >= 3 (never 2).
    * `mod_three_eq_of_gt_three`: if p, p1, p2 > 3, then p % 3 = p1 % 3 = p2 % 3.
    * `diff_dvd_six`: if p, p1, p2 > 3 and p < p1, then 6 | (p1 - p).
    * `three_ap_dichotomy`: every witness forms either a strictly ascending
      3-term prime AP (p < p1 < p2) or a strictly descending one (p2 < p1 < p).
  - Matching FC#12786 tests & finite completeness:
    * `test_p_3` ((5, 7)), `test_p_13` ((37, 61)),
    * `all_odd_primes_le_100`: every odd prime p <= 100 satisfies `HasDiffLemoine p`.
  - The full conjecture for all primes p >= 3 remains open.
-/

namespace Mathoverflow515744

def isPrimeFuel : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeFuel f n (d + 1)

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else isPrimeFuel n n 2

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem isPrimeFuel_sound (f n d : Nat) (hge : 2 ≤ d) (hf : d + f ≥ n) :
    isPrimeFuel f n d = true ↔ ∀ m : Nat, d ≤ m → m * m ≤ n → ¬ (m ∣ n) := by
  induction f generalizing d with
  | zero =>
    simp [isPrimeFuel]
    intro m hdm hmn
    have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hge
    omega
  | succ f ih =>
    unfold isPrimeFuel
    by_cases hstop : d * d > n
    · simp [hstop]
      intro m hdm hmn
      have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp [hstop]
      by_cases hdvd : n % d = 0
      · simp [hdvd]
        exact ⟨d, Nat.le_refl d, Nat.le_of_not_gt hstop, Nat.dvd_of_mod_eq_zero hdvd⟩
      · simp [hdvd]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h m hdm hmn hmd
          by_cases heq : m = d
          · subst heq; exact hdvd (Nat.mod_eq_zero_of_dvd hmd)
          · exact h m (by omega) hmn hmd
        · intro h m hdm hmn hmd
          exact h m (by omega) hmn hmd

theorem isPrime_iff_Prime (n : Nat) : isPrime n = true ↔ Prime n := by
  unfold isPrime Prime
  by_cases hlt : n < 2
  · simp [hlt]; omega
  · simp [hlt]
    have h2 : 2 ≤ n := Nat.le_of_not_gt hlt
    rw [isPrimeFuel_sound n n 2 (Nat.le_refl 2) (by omega)]
    constructor
    · intro h
      refine ⟨h2, ?_⟩
      intro d hd
      by_cases h1 : d = 1
      · left; exact h1
      · by_cases hn : d = n
        · right; exact hn
        · exfalso
          have hd_pos : 0 < d := by
            cases d with
            | zero => have := Nat.eq_zero_of_zero_dvd hd; omega
            | succ k => omega
          have hd_ge2 : 2 ≤ d := by omega
          have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
          rcases hd with ⟨q, hq⟩
          have hq_ge2 : 2 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ k =>
              cases k with
              | zero => simp at hq; omega
              | succ j => omega
          have hq_dvd : q ∣ n := ⟨d, by rw [hq, Nat.mul_comm]⟩
          by_cases hdd : d * d ≤ n
          · exact h d hd_ge2 hdd ⟨q, hq⟩
          · have hqd : q < d := by
              match Nat.lt_or_ge q d with
              | .inl hlt' => exact hlt'
              | .inr hge' =>
                have : d * d ≤ d * q := Nat.mul_le_mul_left d hge'
                omega
            have hqq : q * q ≤ n := by
              have : q * q ≤ d * q := Nat.mul_le_mul_right q (Nat.le_of_lt hqd)
              omega
            exact h q hq_ge2 hqq hq_dvd
    · intro ⟨_, hp⟩ m hm2 _ hmd
      rcases hp m hmd with rfl | rfl
      · omega
      · have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
        omega

/-- Exact predicate matching `Mathoverflow515744` in FC#12786. -/
def HasDiffLemoine (p : Nat) : Prop :=
  ∃ p1 p2 : Nat, Prime p1 ∧ Prime p2 ∧ p1 ≠ p2 ∧ p + p2 = 2 * p1

/-- Every witness `(p, p1, p2)` consists of three pairwise distinct primes. -/
theorem pairwise_distinct {p p1 p2 : Nat} (hne : p1 ≠ p2) (heq : p + p2 = 2 * p1) :
    p ≠ p1 ∧ p ≠ p2 ∧ p1 ≠ p2 :=
  ⟨by omega, by omega, hne⟩

/-- Every witness forms either a strictly ascending or strictly descending 3-term AP. -/
theorem three_ap_dichotomy {p p1 p2 : Nat} (hne : p1 ≠ p2) (heq : p + p2 = 2 * p1) :
    (p < p1 ∧ p1 < p2) ∨ (p2 < p1 ∧ p1 < p) := by
  omega

/-- For any odd prime `p >= 3`, both `p1` and `p2` are odd and `>= 3` (never `2`). -/
theorem witness_odd_and_ge_three {p p1 p2 : Nat}
    (hp : Prime p) (hp3 : 3 ≤ p) (hp1 : Prime p1) (hp2 : Prime p2)
    (heq : p + p2 = 2 * p1) :
    (3 ≤ p1 ∧ p1 % 2 = 1) ∧ (3 ≤ p2 ∧ p2 % 2 = 1) := by
  have hp_odd : p % 2 = 1 := by
    by_cases hev : p % 2 = 0
    · exfalso
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hev) with h1 | h2 <;> omega
    · omega
  have hp2_odd : p2 % 2 = 1 := by omega
  have hp2_ge3 : 3 ≤ p2 := by have := hp2.1; omega
  have hp1_ge3 : 3 ≤ p1 := by omega
  have hp1_odd : p1 % 2 = 1 := by
    by_cases hev : p1 % 2 = 0
    · exfalso
      rcases hp1.2 2 (Nat.dvd_of_mod_eq_zero hev) with h1 | h2 <;> omega
    · omega
  exact ⟨⟨hp1_ge3, hp1_odd⟩, ⟨hp2_ge3, hp2_odd⟩⟩

/-- If `p, p1, p2` are primes all `> 3` with `p + p2 = 2 * p1`, then `p ≡ p1 ≡ p2 (mod 3)`. -/
theorem mod_three_eq_of_gt_three {p p1 p2 : Nat}
    (hp : Prime p) (hp1 : Prime p1) (hp2 : Prime p2)
    (hgt : 3 < p) (hgt1 : 3 < p1) (hgt2 : 3 < p2)
    (heq : p + p2 = 2 * p1) :
    p % 3 = p1 % 3 ∧ p1 % 3 = p2 % 3 := by
  have hnd3 : ∀ x, Prime x → 3 < x → x % 3 ≠ 0 := by
    intro x hx hx3 hm
    rcases hx.2 3 (Nat.dvd_of_mod_eq_zero hm) with h1 | h3 <;> omega
  have h0 := hnd3 p hp hgt
  have h1 := hnd3 p1 hp1 hgt1
  have h2 := hnd3 p2 hp2 hgt2
  have hc0 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hc1 : p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  have hc2 : p2 % 3 = 1 ∨ p2 % 3 = 2 := by omega
  rcases hc0 with a | a <;> rcases hc1 with b | b <;> rcases hc2 with c | c <;> omega

/-- If `p, p1, p2` are primes all `> 3` with `p < p1` and `p + p2 = 2 * p1`,
    then `6 ∣ (p1 - p)`. -/
theorem diff_dvd_six {p p1 p2 : Nat}
    (hp : Prime p) (hp1 : Prime p1) (hp2 : Prime p2)
    (hgt : 3 < p) (hgt1 : 3 < p1) (hgt2 : 3 < p2)
    (hlt : p < p1) (heq : p + p2 = 2 * p1) :
    6 ∣ (p1 - p) := by
  have ⟨⟨_, hp1_odd⟩, _⟩ := witness_odd_and_ge_three hp (by omega) hp1 hp2 heq
  have hp_odd : p % 2 = 1 := by
    by_cases hev : p % 2 = 0
    · exfalso; rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hev) with h1 | h2 <;> omega
    · omega
  have ⟨hm3, _⟩ := mod_three_eq_of_gt_three hp hp1 hp2 hgt hgt1 hgt2 heq
  exact ⟨(p1 - p) / 6, by omega⟩

/-- Helper constructor for concrete witnesses. -/
private theorem mk_witness {p p1 p2 : Nat}
    (h1 : isPrime p1 = true) (h2 : isPrime p2 = true) (hne : p1 ≠ p2) (heq : p + p2 = 2 * p1) :
    HasDiffLemoine p :=
  ⟨p1, p2, (isPrime_iff_Prime p1).mp h1, (isPrime_iff_Prime p2).mp h2, hne, heq⟩

/-- Matching FC#12786 test cases. -/
theorem test_p_3 : HasDiffLemoine 3 := mk_witness (p1 := 5) (p2 := 7) (by decide) (by decide) (by omega) (by omega)
theorem test_p_13 : HasDiffLemoine 13 := mk_witness (p1 := 37) (p2 := 61) (by decide) (by decide) (by omega) (by omega)

/-- Explicit list of all primes `<= 100`. -/
def primesLe100 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def checkPrimesRange : Nat → Nat → Bool
  | _, 0 => true
  | s, c + 1 => (!isPrime s || primesLe100.contains s) && checkPrimesRange (s + 1) c

theorem checkPrimesRange_sound (s c : Nat) (h : checkPrimesRange s c = true) :
    ∀ k, s ≤ k → k < s + c → isPrime k = true → k ∈ primesLe100 := by
  induction c generalizing s with
  | zero => intro k h1 h2; omega
  | succ c ih =>
    unfold checkPrimesRange at h
    have ⟨he, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    intro k h1 h2 hisp
    by_cases hk : k = s
    · subst hk; rw [hisp] at he; simp at he; exact he
    · exact ih (s + 1) hr k (by omega) (by omega) hisp

theorem checkPrimes_0_50 : checkPrimesRange 0 51 = true := by decide
theorem checkPrimes_51_100 : checkPrimesRange 51 50 = true := by decide

/-- Every odd prime `p <= 100` (all 24 odd primes `3..97`) satisfies `HasDiffLemoine p`. -/
theorem all_odd_primes_le_100 (p : Nat) (hp : Prime p) (hp3 : 3 ≤ p) (hle : p ≤ 100) :
    HasDiffLemoine p := by
  have hisp : isPrime p = true := (isPrime_iff_Prime p).mpr hp
  have hmem : p ∈ primesLe100 := by
    by_cases h50 : p < 51
    · exact checkPrimesRange_sound 0 51 checkPrimes_0_50 p (by omega) h50 hisp
    · exact checkPrimesRange_sound 51 50 checkPrimes_51_100 p (by omega) (by omega) hisp
  simp [primesLe100] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact test_p_3
  · exact mk_witness (p1 := 11) (p2 := 17) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 13) (p2 := 19) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 17) (p2 := 23) (by decide) (by decide) (by omega) (by omega)
  · exact test_p_13
  · exact mk_witness (p1 := 23) (p2 := 29) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 31) (p2 := 43) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 41) (p2 := 59) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 41) (p2 := 53) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 37) (p2 := 43) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 67) (p2 := 97) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 47) (p2 := 53) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 61) (p2 := 79) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 53) (p2 := 59) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 71) (p2 := 89) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 71) (p2 := 83) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 67) (p2 := 73) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 73) (p2 := 79) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 89) (p2 := 107) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 127) (p2 := 181) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 103) (p2 := 127) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 107) (p2 := 131) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 101) (p2 := 113) (by decide) (by decide) (by omega) (by omega)
  · exact mk_witness (p1 := 103) (p2 := 109) (by decide) (by decide) (by omega) (by omega)

#print axioms pairwise_distinct
#print axioms three_ap_dichotomy
#print axioms witness_odd_and_ge_three
#print axioms mod_three_eq_of_gt_three
#print axioms diff_dvd_six
#print axioms test_p_3
#print axioms test_p_13
#print axioms all_odd_primes_le_100

end Mathoverflow515744
