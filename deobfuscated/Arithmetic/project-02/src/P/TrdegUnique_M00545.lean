import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem trdeg_unique {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : HasTrdeg_1 L E p) (h' : HasTrdeg_1 L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem algebraic_independent_of_coe_1 {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem projective_image_char_zero (hD : CosetPolynomialFamily) (h_loc_13832 : exists_valuation_normalized_jacobian_data) (h_arg_7038 : transform_valuation_condition)
    (h_loc_22492 : independent_ratios_iff_of_scalar_extension) (h_loc_17789 : extension_condition_for_valuations) (automorphic_norm_condition_holds : pluriform_measure_transfer) (h_loc_20356 : derivation_det_integral_valuation_condition)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
    (n : ℕ) (hΔ : indexed_number_field_valuation_condition Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (ProjectiveImageCriterion L E))
    (hp : HasTrdeg_1 L E p) : intermediate_field_valuation_condition_12 Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), differential_coordinate_condition Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', h_ne_zero_691, hp', h_loc_15676⟩
    obtain rfl := trdeg_unique hp hp'
    obtain ⟨Y, hY, h_arg_7268⟩ := h_arg_7038 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, mat_106⟩ := h_loc_15676 Y hY
    obtain ⟨τ, hτ⟩ := hp
    have ten_101 := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => ten_101 (ω i)
    have h_loc_22891 : (fun i => exists_joint_modular_model L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, h_ne_zero_691, (h_loc_22492 L K E p m τ f hτ.1).1 (h_loc_22891 ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : pluriform_measure_condition Y (restricted_valuation_mass X (valuation_subring_weight Δ) E) (exists_joint_modular_model L m τ (f i)) := by
      rw [← hf i]; exact mat_106 i
    exact ⟨z, ι, hz, h_loc_17789 L K X Δ n p m E Y τ (f i) b q z ι hΔ h_arg_7268 hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have hlo_133 := (h_loc_20356 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      algebraic_independent_of_coe_1 (h_loc_13832 L K X Δ p m _ _ hlo_133).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => exists_joint_modular_model L m τ (f i),
      (h_loc_22492 L K E p m τ f hind).2 hf.2.1, automorphic_norm_condition_holds L K X Δ p m E Y τ f hp hlo_133⟩⟩

theorem number_field_projective_criterion : intermediate_field_height_condition_8 := by
  intro hD h_loc_13832 h_arg_7038 h_loc_22492 h_loc_17789 automorphic_norm_condition_holds h_arg_14665 h_loc_20356 L K _ _ _ _ X Δ n hΔ
  have two := projective_image_char_zero hD h_loc_13832 h_arg_7038 h_loc_22492 h_loc_17789 automorphic_norm_condition_holds h_loc_20356 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have hlo_133 := (h_loc_20356 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, h_loc_6163, hτ, hf₀⟩ := h_arg_14665 L K X Δ p m τ f hlo_133
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, h_loc_6163⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨hle_121, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p hle_121 hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end w_arith.ValuedFieldExtensions_1
