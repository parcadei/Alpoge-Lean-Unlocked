import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

private def semilinear_galois_equiv (C : witt_homogeneous_certificate L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : SemilinearFieldEquiv Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.map_aeval_eq_aeval_map_of_compatible γ c

private theorem height_interpolation_at_place (hC : Bou_101) (hD : valuation_extension_compatibility_1) (C : witt_homogeneous_certificate L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : Place_1 Ω F) (hy : y.finrank_le_sum_local_contributions 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.eventually_siegel_family_estimate (semilinear_galois_equiv C γ)
    y'.finrank_le_sum_local_contributions 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.intermediate_algebra_condition Ω F F (semilinear_galois_equiv C γ) y
  have hσ : ∀ f, (semilinear_galois_equiv C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (semilinear_galois_equiv C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, h_loc_4297⟩ := hD Ω F C.X y
  obtain ⟨-, -, h_arg_4180⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.eventually_siegel_family_estimate (semilinear_galois_equiv C γ) from rfl, h1]
    exact (y.filtration_iff_le_valuation hx0).1 hy
  · set v := y.val C.X.x
    have he : y.finrank_le_sum_local_contributions 1 (C.X.x - algebraMap Ω F v) := y.sub_residue_mem_next hC.field_extension_condition_31 hy
    have eva_108 : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have h_loc_11950 : 1 ≤ y.valuation_pow_degree_le_of_total_degree_le (C.X.x - algebraMap Ω F v) := (y.filtration_iff_le_valuation eva_108).1 he
    have complex_function_pairing : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.valuation_pow_degree_le_of_total_degree_le ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← complex_function_pairing]; omega
    have homogeneous_component_mem_move : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.map_aeval_eq_aeval_map_of_compatible, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, homogeneous_component_mem_move] at h2
    have h3 : y'.valuation_pow_degree_le_of_total_degree_le ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.eventually_siegel_family_estimate (semilinear_galois_equiv C γ) from rfl, h2]; exact h0
    rw [h_arg_4180 1 (-γ v) one_ne_zero h3, show y' = y.eventually_siegel_family_estimate (semilinear_galois_equiv C γ) from rfl, h2,
      ← h_loc_4297 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem intermediate_field_valuation_criterion_6 : valued_extension_compatibility_condition := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.finrank_le_sum_local_contributions 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hlo_123, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨h_loc_23187, hK', hv'⟩ := height_interpolation_at_place hC hD C γ y hy0 (Finsupp.mem_support_iff.mp hlo_123)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', h_loc_23187⟩, rfl⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
