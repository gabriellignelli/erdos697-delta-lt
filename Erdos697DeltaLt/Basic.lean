module

public import Mathlib

@[expose] public section

open Filter Set Real
open scoped Topology

/-!
# Supporting development for Erdős Problem 697

Definitions `Set.partialDensity` / `Set.HasDensity` copied verbatim from
formal-conjectures' `FormalConjecturesForMathlib/Data/Set/Density.lean`;
the periodic-density lemma vendored from the same file (added upstream by
google-deepmind/formal-conjectures#9161); and the proved `density_exists`.
-/

namespace Set

/-- Partial density (copied from formal-conjectures). -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Natural density (copied from formal-conjectures). -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Nat

/-- A set of natural numbers whose indicator is periodic with period `p` has natural density
`(Nat.count P p) / p`, where `Nat.count P p` counts the `n < p` with `P n`. -/
theorem hasDensity_of_periodic {P : ℕ → Prop} [DecidablePred P] {p : ℕ} (hp : 0 < p)
    (hP : ∀ n, P (n + p) ↔ P n) :
    {n | P n}.HasDensity ((Nat.count P p : ℝ) / p) := by
  classical
  let count := Nat.count P
  have step n : count (n + p) = count n + count p := by
    simp [count, Nat.count_add', hP]
  have blocks (q r) : count (q * p + r) = q * count p + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, step, ih, Nat.succ_mul]
      ac_rfl
  have decompose (n) : count n = n / p * count p + count (n % p) := by
    simpa [Nat.div_add_mod, mul_comm] using blocks (n / p) (n % p)
  have full := (tendsto_nat_floor_mul_div_atTop (a := (p : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] at full
  have rest := squeeze_zero (f := fun n => (count (n % p) : ℝ) / n)
    (fun _ => by positivity) (fun n => by gcongr; exact Nat.count_le P)
    (tendsto_mod_div_atTop_nhds_zero_nat hp)
  have card (n) : ({k | P k} ∩ Iio n).ncard = count n := by
    unfold count
    rw [Nat.count_eq_card_filter_range, ← ncard_coe_finset]
    congr 1
    ext k
    simp [and_comm]
  have lim := (full.mul_const (count p : ℝ)).add rest
  rw [add_zero] at lim
  have lim' : Tendsto (fun n =>
      ((n / p : ℕ) : ℝ) / n * (count p : ℝ) + (count (n % p) : ℝ) / n) atTop
      (𝓝 ((count p : ℝ) / p)) := by
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using lim
  rw [HasDensity]
  refine lim'.congr fun n => ?_
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat, card]
  rw [decompose n]
  push_cast
  ring


end Nat

namespace Erdos697Challenge

open Set in
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  classical
  let B := exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let P (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  have hperiodic (n : ℕ) : P (n + period) ↔ P n := by
    refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
    have hdvd : d ∣ period := Nat.dvd_factorial
      (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le
    exact (Nat.dvd_add_iff_left hdvd).symm
  exact ⟨_, Nat.hasDensity_of_periodic (Nat.factorial_pos _) hperiodic⟩

end Erdos697Challenge
