import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_compatibility_of_intermediate_field

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsAlgClosed K]
  {W σ : Type} [AddCommGroup W] [Module K W]
  (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))

omit [IsAlgClosed K] in
theorem map_smul_algebra_map (u : F) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (u • φ) = algebraMap F K u • map (algebraMap F K) φ := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

omit [IsAlgClosed K] in
theorem map_smul_scalar_tower (c : Ω) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (c • φ) = algebraMap Ω K c • map (algebraMap F K) φ := by
  ext β
  rw [coeff_map, coeff_smul, coeff_smul, coeff_map, Algebra.smul_def, map_mul, smul_eq_mul,
    ← IsScalarTower.algebraMap_apply]

omit [IsAlgClosed K] in
theorem valuation_bound_congr {D D' : is_metric_interpolant K} {V : ValuationSubring K} (h : hom_100 D V = hom_100 D' V) :
    valuation_bound_of_derivation_stability F G e m I D V = valuation_bound_of_derivation_stability F G e m I D' V := by
  simp only [valuation_bound_of_derivation_stability, mem_valuation_relation_of_basis_power, h]

theorem mem_valuation_bound_of_add_span (D : is_metric_interpolant K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ valuation_bound_of_derivation_stability F G e m I (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V) (h' : u • φ ∈ valuation_bound_of_derivation_stability F G e m I (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V) :
    φ ∈ valuation_bound_of_derivation_stability F G e m I D V := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 := h'.2
  simp only [mem_valuation_relation_of_basis_power, map_smul_algebra_map] at h1 h2 ⊢
  rw [vanishing_bound_add, pair_valuation_eq_max] at h1 h2
  rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
  · rwa [max_eq_left hu, mul_one] at h1
  · rw [max_eq_right hu] at h2
    have wed_100 : V.valuation (algebraMap F K u) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu)
    have hu0 : algebraMap F K u ≠ 0 := fun h0 => wed_100 (by rw [h0, map_zero])
    have := smul_mem_series_bound (algebraMap F K u)⁻¹ (γ' := hom_100 D V) (le_of_eq ?_) h2
    · rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at this
    · rw [map_inv₀, mul_comm, mul_assoc, mul_inv_cancel₀ wed_100, mul_one]

theorem mem_valuation_bound_add_span (D : is_metric_interpolant K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ valuation_bound_of_derivation_stability F G e m I D V) (ψ : MvPolynomial σ F) (h' : ψ ∈ valuation_bound_of_derivation_stability F G e m I D V) :
    φ + u • ψ ∈ valuation_bound_of_derivation_stability F G e m I (D + is_algebraic_of_mem_adjoin_1 K {1, u}) V := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rcases Finset.mem_union.mp (support_add hα) with h1 | h1
    · exact h.1 h1
    · exact h'.1 (support_smul h1)
  · simp only [mem_valuation_relation_of_basis_power, map_add, map_smul_algebra_map]
    rw [vanishing_bound_add, pair_valuation_eq_max]
    exact add_mem (homogeneous_relation_mono (le_mul_of_one_le_right' (le_max_left _ _)) subset_rfl h.2)
      (smul_mem_series_bound _ (by rw [mul_comm]; exact mul_le_mul' le_rfl (le_max_right _ _)) h'.2)

omit [IsAlgClosed K] in
theorem closed_valuation_bound (D : is_metric_interpolant K) : Closed_1 Ω (valuation_bound_of_derivation_stability F G e m I D) := fun V =>
  ⟨⟨by simp, by simp only [mem_valuation_relation_of_basis_power, map_zero]; exact zero_mem _⟩,
    fun φ h ψ h' => ⟨fun α hα => by
      rcases Finset.mem_union.mp (support_add hα) with h1 | h1
      · exact h.1 h1
      · exact h'.1 h1, by simp only [mem_valuation_relation_of_basis_power, map_add]; exact add_mem h.2 h'.2⟩,
    fun c hc φ h => ⟨fun α hα => h.1 (support_smul hα), by
      simp only [mem_valuation_relation_of_basis_power, map_smul_scalar_tower]
      exact smul_mem_series_bound _ (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)) h.2⟩⟩

end valuation_compatibility_of_intermediate_field

open valuation_compatibility_of_intermediate_field in
theorem valuation_compatibility_of_intermediate_field : valued_intermediate_field_descent := by
  intro hL L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ W σ _ _ _ o G e M hM m I
  have := hx.closed
  have key : ∀ D, letI := weighted_order_ideal_1 o I
      GradedWittAction L (valuation_bound_of_derivation_stability F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω)
        fun α => mono M α + D := by
    intro D V hV φ hφ
    refine ⟨fun h0 => ?_, fun α hα => ?_⟩
    · ext β
      by_cases hβ : β ∈ I
      · simpa using h0 ⟨β, hβ⟩
      · exact (notMem_support_iff.mp fun h => hβ (hφ.1 h)).trans (by simp)
    · show V.valuation (algebraMap F K (φ.coeff α.1)) ≤ hom_100 (mono M α.1 + D) V
      rw [← coeff_map]
      refine hL L Ω K t x ht hx W σ o G e M hM V hV m D _ hφ.2 α.1 fun β hβ => ?_
      rw [coeff_map]
      by_cases h_mem_2042 : β ∈ I
      · have := hα ⟨β, h_mem_2042⟩ hβ
        simp only [LinearMap.restrictScalars_apply, lcoeff_apply] at this
        rw [this, map_zero]
      · rw [notMem_support_iff.mp fun h => h_mem_2042 (hφ.1 h), map_zero]
  exact ⟨⟨fun D D' h V hV => valuation_bound_congr G e m I (h V hV),
    fun D u V φ h h' => mem_valuation_bound_of_add_span G e m I D u V φ h h',
    fun D u V φ h ψ h' => mem_valuation_bound_add_span G e m I D u V φ h ψ h',
    ⟨weighted_order_ideal_1 o I, fun α => (lcoeff F α.1).restrictScalars Ω, key⟩⟩,
    fun D => ⟨closed_valuation_bound G e m I D, key D⟩⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
