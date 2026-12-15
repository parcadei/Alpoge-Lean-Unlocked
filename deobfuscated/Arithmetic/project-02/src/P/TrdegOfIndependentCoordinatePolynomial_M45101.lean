import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace NonnegativeSums_1

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem conj_apply_1 (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem derivation_complexity_bound (hC : Bou_101) [IsCurveFunctionField L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.field_algebra_condition_10 L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, conj_apply_1, conj_apply_1] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem eval_ne_zero_iff_eventually (hC : Bou_101) [IsCurveFunctionField L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := derivation_complexity_bound hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem trdeg_of_independent_coordinate_polynomials (hC : Bou_101) [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K') (P : Place_1 L K) (f : K) :
    (P.eventually_siegel_family_estimate ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).valuation_pow_degree_le_of_total_degree_le (φ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧
    (P.eventually_siegel_family_estimate ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.intermediate_algebra_condition L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem exists_alg_closed_valuation_extension (hC : Bou_101) [IsCurveFunctionField L K] [IsCurveFunctionField L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : Place_1 L K) (P' : Place_1 L K')
    (trace_bound_of_entry_bounds : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (φ f) = P.valuation_pow_degree_le_of_total_degree_le f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.valuation_pow_degree_le_of_total_degree_le (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P) ∧
    ∀ q, P.finrank_le_sum_local_contributions (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.exists_bounded_homogeneous_reduction / X'.D P'.exists_bounded_homogeneous_reduction) ^ 2) =
        P.val (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hc := eval_ne_zero_iff_eventually hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hDz, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  have hu : P'.valuation_pow_degree_le_of_total_degree_le (φ P.exists_bounded_homogeneous_reduction) = 1 := (trace_bound_of_entry_bounds _).1.trans hz
  obtain ⟨h_loc_14607, hK'⟩ := X'.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P' hu
  have h_loc_6139 := derivation_complexity_bound hC X X' φ P.exists_bounded_homogeneous_reduction
  have h_loc_6536 : P'.valuation_pow_degree_le_of_total_degree_le (X'.D (φ P.exists_bounded_homogeneous_reduction)) = P.valuation_pow_degree_le_of_total_degree_le (X.D P.exists_bounded_homogeneous_reduction) + P'.valuation_pow_degree_le_of_total_degree_le (X'.D (φ X.x)) := by
    rw [h_loc_6139, hM L K' P' _ _ (hinj _ hDz) hc, (trace_bound_of_entry_bounds _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.valuation_exponent_pow hM hc, (trace_bound_of_entry_bounds q).1, hK', h_loc_6536, hK]
    push_cast; ring
  · by_cases tan_101 : q = 0
    · subst tan_101
      simp only [map_zero, zero_mul]
      have := (trace_bound_of_entry_bounds 0).2
      rwa [map_zero] at this
    have hz' := P'.rec_101 hC.algebraic_extension_condition_3
    have h_ne_zero_822 := P'.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    obtain ⟨h_loc_11105, h_loc_14574⟩ := X'.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P' hz'
    have hu0 : φ P.exists_bounded_homogeneous_reduction ≠ 0 := hinj _ h_loc_8439
    have h_loc_1256 : φ (X.D P.exists_bounded_homogeneous_reduction) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.exists_bounded_homogeneous_reduction / P'.exists_bounded_homogeneous_reduction ≠ 0 := div_ne_zero h_loc_11105 h_ne_zero_822
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.exists_bounded_homogeneous_reduction / P'.exists_bounded_homogeneous_reduction * φ P.exists_bounded_homogeneous_reduction / X'.D (φ P.exists_bounded_homogeneous_reduction) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) h_loc_14607
    have exists_linear_derivation_matrix : P'.valuation_pow_degree_le_of_total_degree_le r = 0 := by
      rw [hr, P'.ord_div hM (mul_ne_zero ha0 hu0) h_loc_14607, hM L K' P' _ _ ha0 hu0,
        P'.ord_div hM h_loc_11105 h_ne_zero_822, hz', hu]
      linarith [hK', h_loc_14574]
    have h_loc_21614 := hC.polynomial_algebra_condition_2 L K' X' P' P'.exists_bounded_homogeneous_reduction h_ne_zero_822
    rw [hz', Int.cast_one] at h_loc_21614
    have has_independent_restrictions : P'.finrank_le_sum_local_contributions (-(X'.K P') - 1) (X'.D P'.exists_bounded_homogeneous_reduction / P'.exists_bounded_homogeneous_reduction) := by
      rw [P'.filtration_iff_le_valuation ha0, P'.ord_div hM h_loc_11105 h_ne_zero_822, hz', h_loc_14574]
      linarith
    have h_loc_11674 := hC.algebra_condition_2 L K' X' P' (φ P.exists_bounded_homogeneous_reduction) _ hu has_independent_restrictions
    have h_loc_306 : P'.val r = 1 := by rw [hr, ← h_loc_11674, h_loc_21614]
    have local_valuation_transfer_of_variable_family : φ q * X'.D (φ X.x) ^ 2 * (P'.exists_bounded_homogeneous_reduction / X'.D P'.exists_bounded_homogeneous_reduction) ^ 2 =
        φ (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, h_loc_6139]
      field_simp
    have hw : P.finrank_le_sum_local_contributions 0 (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) := by
      have h1 : (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_loc_8439 hDz)
      rw [P.filtration_iff_le_valuation (mul_ne_zero tan_101 h1), hM L K P _ _ tan_101 h1, P.valuation_exponent_pow hM (div_ne_zero h_loc_8439 hDz),
        P.ord_div hM h_loc_8439 hDz, hz]
      rw [P.filtration_iff_le_valuation tan_101] at hq
      push_cast
      linarith [hK]
    have hw' : P'.finrank_le_sum_local_contributions 0 (φ (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(trace_bound_of_entry_bounds _).1]; exact h
    have h_loc_7373 : P'.finrank_le_sum_local_contributions 0 r⁻¹ := Or.inr (by rw [P'.valuation_exponent_inv_3 hM hr0, exists_linear_derivation_matrix]; simp)
    have hri : P'.finrank_le_sum_local_contributions 0 (r⁻¹ ^ 2) := by
      right; rw [P'.valuation_exponent_pow hM (inv_ne_zero hr0), P'.valuation_exponent_inv_3 hM hr0, exists_linear_derivation_matrix]; simp
    rw [local_valuation_transfer_of_variable_family, P'.residue_congr_mul hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hw' hri, (trace_bound_of_entry_bounds _).2,
      P'.valuation_bound_of_curve_expansion hC h_loc_7373 2, P'.map_inv_of_mem hC hr0 exists_linear_derivation_matrix, h_loc_306]
    simp

end NonnegativeSums_1

theorem modular_linear_independence_1 : modular_rank_bound_1 := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨NonnegativeSums_1.eval_ne_zero_iff_eventually hC X X' φ, NonnegativeSums_1.derivation_complexity_bound hC X X' φ, fun P P' hP =>
    NonnegativeSums_1.exists_alg_closed_valuation_extension hC X X' φ P P' (by subst hP; exact NonnegativeSums_1.trdeg_of_independent_coordinate_polynomials hC φ P)⟩

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
