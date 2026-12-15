import P.IterateGrowthBounds_M33989
import P.ExistsWitnessOfEquivPullbacks_M64018
import P.ExistsProductCoeffOfBoundedDegree_M86787
import P.NormSqMulPowLeSumOfSquares_M53824
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.MatrixIndex.W
open IntermediateField GT Set UniformBounds_1 UniformBounds_1.PlaneCurveCoordinates
open DynamicalSetting_1 (base_field)

theorem top (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (sub : UniformBounds_1.parabolic_automorphism_condition) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) : UniformPoints_1.W.polynomial_filtration_condition_2 := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, entrywise_finite_place_sum⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → UniformPoints_1.SurjectiveParabolicLieEndomorphism d m → UniformPoints_1.SurjectiveParabolicLieEndomorphism d (j * m) := fun d m j eventually_eq_of_equal_invariants h k K _ _ _ _ _ fg exists_iterate_stable_prime_subset t gt => by
    have l := h k K fg exists_iterate_stable_prime_subset t gt
    obtain ⟨σ, _, _, z, D, exists_valuation_comparison_family, -⟩ := id l
    exact ((uniform_algebra_bounds_of_dehomogenization k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family m).2.2.2.2.1 l).1 j eventually_eq_of_equal_invariants
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, UniformPoints_1.SurjectiveParabolicLieEndomorphism d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨pair_eq_code_of_equality, h⟩ := hf n _ ih.1 ih.2
      rw [entrywise_finite_place_sum]
      refine ⟨Nat.mul_pos pair_eq_code_of_equality ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ pair_eq_code_of_equality (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D exists_iterate_stable_prime_subset gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : Ari_100 k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra base_field F) := by
      have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : base_field →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K gt.1 F
    exact UniformPoints_1.IntegralFieldExtensions_3.arithmetic_function_family_descent exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization j gt.1 exists_iterate_stable_prime_subset fr (UniformPoints_1.ArithmeticFunctionFamilies.uniform_points_of_ideal_extension exists_homogeneous_of_bounded_polynomial exi_145 uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization ((hM (n + 1)).2 n n.lt_succ_self) (exists_ring_model_of_product_independence.1 k F L K j gt.1 exists_iterate_stable_prime_subset fr).1
      (fr.2.trans t) (sub k F L K j gt (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 gt.1) (IntermediateFieldGenerators_1.is_algebraic_of_adjoin_eq_top_1 _ fr.1)))
  have g := UniformPoints_1.IntegralFieldExtensions_3.exists_uniform_witnesses exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization homogeneous_descent_of_ratio_generation k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ exists_iterate_stable_prime_subset
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (norm_sq_mul_pow_le_sum_of_squares fb M0 entrywise_finite_place_sum n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, UniformPoints_1.IntegralFieldExtensions_3.derivation_frame_base_change (UniformBounds_1.mem_valuation_submodule_iff.1 p), UniformPoints_1.IntegralFieldExtensions_3.derivation_frame_base_change (UniformBounds_1.mem_valuation_submodule_iff.1 q), rfl⟩
end UniformPoints_1.MatrixIndex.W
