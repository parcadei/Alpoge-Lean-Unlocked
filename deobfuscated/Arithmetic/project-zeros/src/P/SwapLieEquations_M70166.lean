module

public import P.WeightedChartCondition_M85788
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace prime_residue_estimate

def weighted_polynomial_equiv_1 (p m i : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m ≃ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swap_lie_equations (p m i l : ℕ) : weighted_polynomial_equiv_1 p m i (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap 0 i l) := by
  simp [weighted_polynomial_equiv_1, lie_preservation_equations]

theorem mem_fiber_index (p m i : ℕ) : weighted_polynomial_equiv_1 p m i ∈ fib_100 p m := by
  show ∀ᶠ n in atTop, weighted_polynomial_equiv_1 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swap_lie_equations p m i n
  simpa [lie_preservation_equations, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end prime_residue_estimate

open prime_residue_estimate in
theorem prime_residue_estimate_holds : prime_residue_estimate := fun p _ m i =>
  ⟨⟨weighted_polynomial_equiv_1 p m i, mem_fiber_index p m i⟩, fun l => swap_lie_equations p m i l⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
