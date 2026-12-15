import P.PairEqCodeOfEquality_M90806
import P.PeriodFunctionSpace_M80517
import P.PrimePowerModulusComparison_M57310

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A
variable {F : Sc}
theorem general_type_descent_1 (g : GradedFractionGenerators F) (sl : prime_finset_condition_6.scale_valuation_restriction_condition F) (affine_lie_morphism_of_torsion_fixed : prime_finset_condition_6.matrix_extension_hypothesis F) : X.differential_valuation_of_height_growth (mem_succ_of_bounded_iteration F) := fun D R s matrix_transform_bound_mono_1 ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (height_growth_bounds_iterate g s 97) matrix_transform_bound_mono_1).2.2.1
  obtain ⟨⟨frame_residual, is_term_sum⟩, definable_vector_combination, -⟩ := dt.cut.exists_limit_polynomial_system
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => frame_residual (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (is_term_sum _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mem_rat_span_iff_forall_linear.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (complexify_ad_mul_vec_2 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_matrix_centralizer_iff.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_mul_vec_eq_neg_swap x y))).resolve_left u
  replace sp := sp j
  obtain ⟨transform_polynomial_pair, auxiliary_polynomial_substitution_1, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp transform_polynomial_pair
  generalize U j = U at hU P sp transform_polynomial_pair
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := affine_lie_morphism_of_torsion_fixed D _ ⟨frame_residual, is_term_sum⟩ definable_vector_combination ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, transform_polynomial_pair, auxiliary_polynomial_substitution_1, r2, sp⟩
  exact bounded_iteration_eq F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end PolynomialMethods.J
