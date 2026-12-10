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

## Why these two theorems matter

This snapshot proves the two foundational steps behind Erdős Problem 697.
First, for every `m` and real `α`, the set of positive integers divisible by
at least one integer `d ≡ 1 (mod m)` with `1 < d < exp(m ^ α)` has a natural
density. Second, that density satisfies the explicit bound
`δ(m, α) < (m ^ α + 1) / m` whenever `m > 0`.

The first result is more than an isolated existence statement. In the
upstream formal-conjectures formalization, `δ (m, α)` is defined by choosing
a witness from `density_exists`. Before `density_exists` was proved, that
definition itself therefore depended on `sorryAx`; consequently every later
statement formulated in terms of `δ`—including `delta_lt` and the remaining
limit statements for `δ (m, α)` as `m → ∞`—inherited that hidden sorry
dependency. Proving `density_exists` removes the axiom from the definition
of `δ` and makes the subsequent Erdős 697 statements genuinely
sorry-free formalizations of the intended real density, rather than
statements about a constant obtained from an unproved existence assertion.

The finite set of eligible divisors is also the mathematical reason the
density exists: membership depends only on divisibility by one of finitely
many integers, each of which divides the factorial period
`⌈exp(m ^ α)⌉!`. The eligible set is consequently periodic, and its density
is the proportion counted in one period. The quantitative bound in
`delta_lt` then comes from a union bound over the admissible divisors,
writing each admissible divisor as `1 + κm`, injecting `κ` into a finite
initial interval, and estimating the resulting harmonic sum. This bound is
the analytic input that makes the dependence of `δ (m, α)` on `m` and `α`
explicit and usable in the remaining parts of Erdős Problem 697.

The relevant research audience is analytic number theory, particularly
researchers working on natural density, sieve-like sets, and problems
concerning integers with restricted prime or divisor structure. The
snapshot also contains the reusable periodic-density principle used in the
proof: a periodic subset of `ℕ` has density equal to its count in one
period divided by that period. Upstream, that lemma is placed in
formal-conjectures' shared `FormalConjecturesForMathlib` density library;
here it is vendored so the Palomar snapshot is self-contained and can be
checked at one immutable commit.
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
