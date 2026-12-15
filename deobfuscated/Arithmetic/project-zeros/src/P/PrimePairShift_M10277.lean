module

public import P.PrimePowerWindowIterateJump_M88766

@[expose] public section

namespace ExtendedRiemannHypothesis_1

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def prime_pair_shift (sh : G → ℕ → ℝ) (σ : G) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    Real.log pj.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1
  else 0

end ExtendedRiemannHypothesis_1
