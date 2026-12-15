import P.IntegralValuationPresentation_M93984
import P.ExistsValuationComparisonFamily_M42168

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.B
open PolynomialReduction_2

theorem valuation_extension_of_arithmetic_atlas_1 : ArithmeticAtlasHypotheses → paired_model_polynomial_compatibility := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω bounded_aeval_int _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.smooth_hypersurface_condition_1 k L).2.2 E).2 p τ δ bounded_aeval_int.basis bounded_aeval_int.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have symmetric_shear_conjugation : ∀ j, aeval z (G' j) = 0 := fun j => (pa.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _ (pa.pro_100.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → is_polynomial_map N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1, on _ G' symmetric_shear_conjugation⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, rational_box_approximation_of_coordinates, hT⟩ := embedding_extension_of_range_subset (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, rational_box_approximation_of_coordinates, fun A _ _ _ G₁ P₁ _ _ h_loc_15320 _ _ _ h_loc_16674 component_mul_projection_apply _ φ => ?_⟩
  subst h_loc_16674 component_mul_projection_apply
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, h_loc_15320 h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, CompatibleCoordinateModel.field_range_le_of_ratios_generate, eval_eq_zero_of_aeval_eq_zero_of_indep, aeval_def, eval₂_map] at symmetric_shear_conjugation h0 hω hw
  have z0 := on _ G₁ symmetric_shear_conjugation
  have pow_mul_unit_identity : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := PolynomialReduction_2.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (value_direct_sum_ge_log_card _ (D (.inr u)) (pow_mul_unit_identity u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((quadratic_form_eq_eval_ratio P₁ β _ (fun u => D (.inr u)) pow_mul_unit_identity z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties_1.B
