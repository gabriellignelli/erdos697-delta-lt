module

public import Mathlib

@[expose] public section

open Filter Set Real
open scoped Topology

/-!
# Challenge: Erdős Problem 697 — density exists and the `delta_lt` bound

The trusted statement surface. The definitions `Set.partialDensity` and
`Set.HasDensity` are copied verbatim from
`FormalConjecturesForMathlib/Data/Set/Density.lean` in
google-deepmind/formal-conjectures so that this snapshot is self-contained.
-/

namespace Set

/-- Partial density, copied verbatim from formal-conjectures'
`FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Natural density, copied verbatim from formal-conjectures'
`FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos697Challenge

open Set in
/-- For each `m` and `α`, the density of the set of integers which are divisible by
some `d ≡ 1 (mod m)` with `1 < d < exp (m ^ α)` exists. -/
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  sorry

/-- For each `m` and `α`, `δ (m, α)` is the density of the set above. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

open Set in
/-- `δ < (m ^ α + 1) / m` for `m > 0`. -/
theorem delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  sorry

end Erdos697Challenge
