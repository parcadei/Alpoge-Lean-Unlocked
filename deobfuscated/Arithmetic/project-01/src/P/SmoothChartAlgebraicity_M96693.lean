module
public import P.RationalFieldCondition_M46701
import P.AevalScaledAlgebraMapOfHomogeneous_M67321
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 MvPolynomial

private theorem rat_func_base_eq_bot : localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [localization_relation_of_weighted_sum_eq_zero]

private noncomputable def integer_localization_equiv : ℤ ≃ₐ[ℤ] localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ rat_func_base_eq_bot.symm)

private theorem int_algebra_map_surjective :
    Function.Surjective (algebraMap ℤ (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨integer_localization_equiv.symm b, by
    rw [← integer_localization_equiv.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance inst_noetherian_rat_func_localization : IsNoetherianRing (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) int_algebra_map_surjective

private theorem rat_func_relation_eq_bot (c : Unit) :
    exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [exists_chart_for_parameter_fiber, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def homogeneous_chart_equiv_mv_polynomial (c : Unit) :
    localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ) ≃ₐ[localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)]
      exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (rat_func_relation_eq_bot c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem rat_func_relation_space (c : Unit) :
    Function.Surjective (algebraMap (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ))
      (exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(homogeneous_chart_equiv_mv_polynomial c).symm x, by
    rw [← (homogeneous_chart_equiv_mv_polynomial c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem rat_func_x_transcendental :
    Transcendental (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h int_algebra_map_surjective Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem rational_variable_specialization :
    coordinate_tuple_condition_2 (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 rat_func_x_transcendental).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem rat_func_piece_eq_span_pow (m : ℕ) :
    local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [local_sq_error_cutoff_estimate, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def rational_function_parameter (m : ℕ) :
    local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)] localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (rat_func_piece_eq_span_pow m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem rat_func_pow_coordinate {m : ℕ}
    (s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : rational_function_parameter m s = 1 := by
  rw [rational_function_parameter, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def rat_func_generating_point :
    GeneratingPointData (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  index_eq _ j := j.elim0
  volume := 1
  minor _ := 1
  matrix_strict_bound _ := by simp
  ideal_matrix_eq := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem rat_func_unit_condition (c : Unit) : rat_func_generating_point.is_admissible_coordinate c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (rat_func_relation_space c)
  exact Subsingleton.elim _ _

private theorem smooth_chart_algebraicity (c : Unit) :
    Algebra.Smooth (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ))
      (exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (homogeneous_chart_equiv_mv_polynomial c)

private theorem formally_smooth_localization : Algebra.FormallySmooth ℤ (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv integer_localization_equiv

private noncomputable def projective_chart_of_presentation (h : curve_open_pair_data.polynomial_tensor_condition_1) :
    ProjectiveChartData ℤ (RatFunc ℚ) 0 where
  index_type := Unit
  rank_condition_eq := Unit
  Open := Unit
  CommonFormallyEtaleHypersurfaceChart := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  selected_coordinate_ne_zero_of_minor_ne_zero _ := RatFunc.X_ne_zero
  local_condition_eq _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  exists_power_bound _ := ⟨0, by simp⟩
  deriv j := j.elim0
  index_eq _ j := j.elim0
  volume := 1
  minor _ := 1
  unit_value_1 := 0
  zero_value := 0
  local_chart_condition j := j.elim0
  coordinate_condition_1 _ j := j.elim0
  polynomial_relation_2 := by simp
  polynomial_eq_1 _ := rat_func_generating_point
  local_polynomial_condition_4 _ j := j.elim0
  parameter_condition _ := rfl
  mem_chart _ := rfl
  local_specialization _ _ := (map_one _).symm
  smooth _ := smooth_chart_algebraicity
  faithful _ := rat_func_unit_condition
  eventually_filtration_succ_eq _ := rational_variable_specialization
  order := (exists_uniform_bound_of_smooth_chart h (fun _ ↦ RatFunc.X_ne_zero) rational_variable_specialization
    smooth_chart_algebraicity).choose
  frobenius_lift_approximation _ := (exists_uniform_bound_of_smooth_chart h (fun _ ↦ RatFunc.X_ne_zero) rational_variable_specialization
    smooth_chart_algebraicity).choose_spec
  rank := 0
  projective _ := .of_equiv' (rational_function_parameter _).symm
  finrank_eq _ := by rw [(rational_function_parameter _).finrank_eq, Module.finrank_self]
  padic_coordinate_eval _ _ := 1
  degree_growth_parameter_bound := 0
  local_eq_of_bound _ _ := by simp
  form _ _ := (rational_function_parameter _).toLinearMap
  coefficient_bound_5 _ _ _ := by
    rw [map_one]
    exact rat_func_pow_coordinate _ (by simp [relation_term_combination])
  local_polynomial_condition_3 _ := ⟨fun _ ↦ (rational_function_parameter _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  reduction_of_canonical_height_hypotheses := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((homogeneous_chart_equiv_mv_polynomial ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  vanishing_1 := 0
  componentwise_identity f := f.elim
  frame_condition f := f.elim
  polynomial_instance _ := by
    convert formally_smooth_localization
    exact Subsingleton.elim _ _
  univariate_coordinate_grading _ f := f.elim

private noncomputable def residue_field_specialization (h : curve_open_pair_data.polynomial_tensor_condition_1) (k : Type) [Field k] :
    (projective_chart_of_presentation h).ResidueFieldSpecialization k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  eventually_filtration_succ_eq := MvPolynomial.gradedAlgebra
  adjoin_range_red_eq_top := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  reduction_mem_chart d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  cast_ne_zero_1 := by simp [projective_chart_of_presentation]
  den_reduction_ne_zero _ := by simp [projective_chart_of_presentation]
  jacobian_reduction_ne_zero f := f.elim
  mem_range_of_mem_all_dvr u v _ hu := by simpa [projective_chart_of_presentation] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, div_coordinate_mem_chart_1 (projective_chart_of_presentation h).coord a c⟩ :
        exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (RatFunc ℚ) ((projective_chart_of_presentation h).den i)) (projective_chart_of_presentation h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem rational_polynomial_field_condition : rational_field_condition_1 := fun h ↦
  ⟨projective_chart_of_presentation h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨residue_field_specialization h k⟩⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
