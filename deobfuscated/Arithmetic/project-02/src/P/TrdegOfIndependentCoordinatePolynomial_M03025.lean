import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FiniteWeight

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem mem_action_ring_iff (φ : K ≃ₐ[L] K) (P : Place_1 L K) (x : K) : x ∈ (arithmeticAction_1 φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem matrix_mul_action_eq_comp_apply (φ ψ : K ≃ₐ[L] K) (P : Place_1 L K) : arithmeticAction_1 (φ * ψ) P = arithmeticAction_1 φ (arithmeticAction_1 ψ P) := by
  apply Place_1.function_ext
  ext x
  rw [mem_action_ring_iff, mem_action_ring_iff, mem_action_ring_iff]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem one_matrix_action (P : Place_1 L K) : arithmeticAction_1 1 P = P := by
  apply Place_1.function_ext
  ext x
  rw [mem_action_ring_iff]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem tensor_action_pow (φ : K ≃ₐ[L] K) (n : ℕ) : arithmeticAction_1 (φ ^ n) = (arithmeticAction_1 φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact one_matrix_action P
  | succ n ih => funext P; rw [pow_succ, matrix_mul_action_eq_comp_apply, ih, Function.iterate_succ_apply]

theorem bijective_smul_differential_pow (φ : K ≃ₐ[L] K) : Function.Bijective (arithmeticAction_1 φ) :=
  Function.bijective_iff_has_inverse.2 ⟨arithmeticAction_1 φ⁻¹, fun P => by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action],
    fun P => by rw [← matrix_mul_action_eq_comp_apply, mul_inv_cancel, one_matrix_action]⟩

theorem scale_pos_and_dvd_order (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : Place_1 L K) :
    0 < eve_101 φ P ∧ eve_101 φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (arithmeticAction_1 φ) (orderOf φ) P := by
    show (arithmeticAction_1 φ)^[orderOf φ] P = P
    rw [← tensor_action_pow, pow_orderOf_eq_one, one_matrix_action]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem pull_character_apply (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem pull_one (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [pull_character_apply, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem pull_mul (h_mem_1968 : FinitePrefixPermutation) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, pull_character_apply, pull_character_apply, pull_character_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (h_mem_1968 L K K X X φ).2.1 (ψ X.x)]
  ring

theorem pull_pow (h_mem_1968 : FinitePrefixPermutation) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact pull_one X
  | succ n ih => rw [pow_succ, pow_succ, pull_mul h_mem_1968, ih]

theorem trdeg_of_independent_coordinate_polynomials (hC : Bou_101) (φ : K ≃ₐ[L] K) (P : Place_1 L K) (f : K) :
    (arithmeticAction_1 φ P).valuation_pow_degree_le_of_total_degree_le (φ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧ (arithmeticAction_1 φ P).val (φ f) = P.val f :=
  hC.intermediate_algebra_condition L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem exists_base_coordinates_of_galois_stable_line (hC : Bou_101) (φ : K ≃ₐ[L] K) (P : Place_1 L K) (h : arithmeticAction_1 φ P = P) (f : K) :
    P.valuation_pow_degree_le_of_total_degree_le (φ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧ P.val (φ f) = P.val f := by
  have := trdeg_of_independent_coordinate_polynomials hC φ P f
  rw [h] at this
  exact this

theorem identity_place_factor_eq_one (hC : Bou_101) (P : Place_1 L K) : eventually_exists_algebraic_model 1 P = 1 := by
  unfold eventually_exists_algebraic_model
  rw [AlgEquiv.one_apply, div_self (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), P.val_100 hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem pow_ratio_bounds_of_mul_eq (hC : Bou_101) (φ : K ≃ₐ[L] K) (P : Place_1 L K) (h : arithmeticAction_1 φ P = P) (f : K) (hf : f ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (φ f / f) = 0 ∧ P.val (φ f / f) = eventually_exists_algebraic_model φ P ^ P.valuation_pow_degree_le_of_total_degree_le f := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  refine ⟨by rw [P.ord_div hM (inj φ f hf) hf, (exists_base_coordinates_of_galois_stable_line hC φ P h f).1, sub_self], ?_⟩
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨m, hm⟩ : ∃ m, m = P.valuation_pow_degree_le_of_total_degree_le f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.exists_bounded_homogeneous_reduction ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ h_loc_8439)
  have polynomial_bound_of_arithmetic_point : P.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hM h_loc_8439, hz, hm]; ring
  have hfu : f = u * P.exists_bounded_homogeneous_reduction ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
  have h_loc_21117 := inj φ _ h_loc_8439
  have hs0 : φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction ≠ 0 := div_ne_zero h_loc_21117 h_loc_8439
  have ha : P.valuation_pow_degree_le_of_total_degree_le (φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) = 0 := by
    rw [P.ord_div hM h_loc_21117 h_loc_8439, (exists_base_coordinates_of_galois_stable_line hC φ P h _).1, sub_self]
  have hb : P.valuation_pow_degree_le_of_total_degree_le (φ u / u) = 0 := by rw [P.ord_div hM (inj φ _ hu0) hu0, (exists_base_coordinates_of_galois_stable_line hC φ P h _).1, sub_self]
  have local_valuation_transfer_of_variable_family : φ f / f = φ u / u * (φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.val_aeval_div hC (Or.inr ((exists_base_coordinates_of_galois_stable_line hC φ P h u).1.trans polynomial_bound_of_arithmetic_point).ge) hu0 polynomial_bound_of_arithmetic_point, (exists_base_coordinates_of_galois_stable_line hC φ P h u).2]
    exact div_self ((P.value_ne_zero_iff_order_eq_zero hC hu0 (Or.inr polynomial_bound_of_arithmetic_point.ge)).2 polynomial_bound_of_arithmetic_point)
  have h_ne_208 : P.valuation_pow_degree_le_of_total_degree_le ((φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) ^ m) = 0 := by rw [P.valuation_exponent_zpow_1 hM hs0, ha, mul_zero]
  rw [local_valuation_transfer_of_variable_family, P.residue_congr_mul hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr hb.ge) (Or.inr h_ne_208.ge), hvb, one_mul,
    P.zpow_mem_and_val hC hs0 ha]
  rfl

theorem prod_ratio_le_of_pointwise_le (hC : Bou_101) (h_mem_1968 : FinitePrefixPermutation) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place_1 L K)
    (h : arithmeticAction_1 φ P = P) (q : K) (hq : q ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = eventually_exists_algebraic_model φ P ^ (P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2) := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hDz, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  have hu : P.valuation_pow_degree_le_of_total_degree_le (φ P.exists_bounded_homogeneous_reduction) = 1 := (exists_base_coordinates_of_galois_stable_line hC φ P h _).1.trans hz
  have hu0 := inj φ _ h_loc_8439
  obtain ⟨h_loc_14607, hK'⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hu
  have hc := (h_mem_1968 L K K X X φ).1
  have h_loc_6139 := (h_mem_1968 L K K X X φ).2.1 P.exists_bounded_homogeneous_reduction
  have h_loc_1256 := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.exists_bounded_homogeneous_reduction) / φ P.exists_bounded_homogeneous_reduction * P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction := ⟨_, rfl⟩
  have ha0 : X.D (φ P.exists_bounded_homogeneous_reduction) / φ P.exists_bounded_homogeneous_reduction ≠ 0 := div_ne_zero h_loc_14607 hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 h_loc_8439) hDz
  have height_one_of_maximal_1 : P.valuation_pow_degree_le_of_total_degree_le s = 0 := by
    rw [hs, P.ord_div hM (mul_ne_zero ha0 h_loc_8439) hDz, hM L K P _ _ ha0 h_loc_8439, P.ord_div hM h_loc_14607 hu0, hz, hu]
    linarith [hK, hK']
  have h_loc_21614 := hC.polynomial_algebra_condition_2 L K X P (φ P.exists_bounded_homogeneous_reduction) hu0
  rw [hu, Int.cast_one] at h_loc_21614
  have has_independent_restrictions : P.finrank_le_sum_local_contributions (-(X.K P) - 1) (X.D (φ P.exists_bounded_homogeneous_reduction) / φ P.exists_bounded_homogeneous_reduction) := by
    rw [P.filtration_iff_le_valuation ha0, P.ord_div hM h_loc_14607 hu0, hu, hK']
    linarith
  have h_loc_11674 := hC.algebra_condition_2 L K X P P.exists_bounded_homogeneous_reduction _ hz has_independent_restrictions
  have hvs : P.val s = 1 := by rw [hs, ← h_loc_11674, h_loc_21614]
  have hw0 : (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_loc_8439 hDz)
  have eq_zero_of_rat_mul_integral : q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, wed_100⟩ := pow_ratio_bounds_of_mul_eq hC φ P h _ eq_zero_of_rat_mul_integral
  have h_loc_9962 : P.valuation_pow_degree_le_of_total_degree_le (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) = P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.valuation_exponent_pow hM (div_ne_zero h_loc_8439 hDz), P.ord_div hM h_loc_8439 hDz, hz, hK]
    push_cast; ring
  have local_valuation_transfer_of_variable_family : pull X φ q / q =
      φ (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) / (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) * s ^ 2 := by
    rw [pull_character_apply, hs, map_mul, map_pow, map_div₀, h_loc_6139]
    field_simp
    try ring
  have det_eq_weight_two_minor : P.valuation_pow_degree_le_of_total_degree_le (s ^ 2) = 0 := by rw [P.valuation_exponent_pow hM hs0, height_one_of_maximal_1, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [local_valuation_transfer_of_variable_family, hM L K P _ _ (div_ne_zero (inj φ _ eq_zero_of_rat_mul_integral) eq_zero_of_rat_mul_integral) (pow_ne_zero _ hs0), ho, det_eq_weight_two_minor, add_zero]
  · rw [local_valuation_transfer_of_variable_family, P.residue_congr_mul hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr ho.ge) (Or.inr det_eq_weight_two_minor.ge), wed_100,
      P.valuation_bound_of_curve_expansion hC (Or.inr height_one_of_maximal_1.ge), hvs, one_pow, mul_one, h_loc_9962]

theorem lift_compatibility_of_intertwining (hC : Bou_101) (φ ψ : K ≃ₐ[L] K) (P : Place_1 L K) (h : arithmeticAction_1 φ P = P) (h' : arithmeticAction_1 ψ P = P) :
    eventually_exists_algebraic_model (φ * ψ) P = eventually_exists_algebraic_model φ P * eventually_exists_algebraic_model ψ P := by
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have hu0 := inj φ _ h_loc_8439
  have ho := (pow_ratio_bounds_of_mul_eq hC ψ P h' P.exists_bounded_homogeneous_reduction h_loc_8439).1
  have period_pairing_add_left_1 := exists_base_coordinates_of_galois_stable_line hC φ P h (ψ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction)
  have local_valuation_transfer_of_variable_family : (φ * ψ) P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction = φ (ψ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) * (φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.valuation_pow_degree_le_of_total_degree_le (φ P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction) = 0 := (pow_ratio_bounds_of_mul_eq hC φ P h _ h_loc_8439).1
  unfold eventually_exists_algebraic_model
  rw [local_valuation_transfer_of_variable_family, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr (period_pairing_add_left_1.1.trans ho).ge) (Or.inr hb.ge),
    period_pairing_add_left_1.2, mul_comm]

end FiniteWeight

theorem modular_independence_condition_6 : modular_linear_independence_condition_1 := by
  intro hC h_mem_1968 L K _ _ _ _ X
  exact ⟨fun P => ⟨FiniteWeight.one_matrix_action P, FiniteWeight.identity_place_factor_eq_one hC P⟩, FiniteWeight.pull_one X, fun φ ψ =>
    ⟨FiniteWeight.matrix_mul_action_eq_comp_apply φ ψ, FiniteWeight.pull_mul h_mem_1968 X φ ψ, fun n => ⟨FiniteWeight.tensor_action_pow φ n, FiniteWeight.pull_pow h_mem_1968 X φ n⟩,
      FiniteWeight.bijective_smul_differential_pow φ, FiniteWeight.trdeg_of_independent_coordinate_polynomials hC φ, fun hφ P => FiniteWeight.scale_pos_and_dvd_order φ hφ P,
      fun P h => ⟨FiniteWeight.pow_ratio_bounds_of_mul_eq hC φ P h, FiniteWeight.prod_ratio_le_of_pointwise_le hC h_mem_1968 X φ P h, FiniteWeight.lift_compatibility_of_intertwining hC φ ψ P h⟩⟩⟩

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
