import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate
open scoped NNReal Classical

namespace CoefficientHeight

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem local_bound_of_frame_membership (hI : intermediate_field_polynomial_property) (X : Frame Ω F) (x : Place_1 Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.finrank_le_sum_local_contributions (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.place_order_antitone (by omega) this

theorem exists_section_vanishing_at_point (hI : intermediate_field_polynomial_property) (hK : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F)
    (hz : x.valuation_pow_degree_le_of_total_degree_le x.exists_bounded_homogeneous_reduction = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x j f = 0 := by
  obtain ⟨-, -, -, -, has_independent_restrictions, -, -, -, h_loc_24889, -⟩ := hK Ω F X x x.exists_bounded_homogeneous_reduction hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.finrank_le_sum_local_contributions (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.finrank_le_sum_local_contributions (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.place_order_antitone (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.place_order_antitone (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.place_order_antitone (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.place_order_antitone (by omega) (h2 P hP)
  rw [hx, hx, h_loc_24889, h_loc_24889, has_independent_restrictions, has_independent_restrictions]
  unfold eval_two_relation_of_algebraic_coefficients
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end CoefficientHeight

theorem finitely_supported_norm_estimate : valued_span_condition := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j eva_108
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.valuation_pow_degree_le_of_total_degree_le x.exists_bounded_homogeneous_reduction = 1 := x.rec_101 hC.algebraic_extension_condition_3
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, -⟩ := hK Ω F C.X x x.exists_bounded_homogeneous_reduction hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => eval_two_relation_of_algebraic_coefficients C.X n x.exists_bounded_homogeneous_reduction x j q
      map_add' := fun f g => by simp only [eval_two_relation_of_algebraic_coefficients, add_div]; exact log_height_add_le_of_finrank_le _ _ _
      map_smul' := fun c f => by simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, RingHom.id_apply]; exact aeval_smul_of_homogeneous_2 _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with h_loc_14994
  have h_ne_zero_699 : W ≤ C.X.R n 0 := theta_translate_mono hC.algebraic_extension_condition_1 (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have exists_det_difference_representation : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [CoefficientHeight.exists_section_vanishing_at_point hC.algebraic_extension_condition_1 hK C.X x hz]
    rfl
  have h_loc_22780 : is_bounded_subspace (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 h_ne_zero_699
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply eva_108
    rw [← exists_det_difference_representation]
    exact inf_eq_left.mpr fun v wed_100 => hcon v wed_100
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have h_loc_14836 : Isn_100 fun b => eta_100 (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [multiplier_pow] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) h_loc_22780 hex hφ).2 h_loc_14836).1
    fun b v wed_100 => (hμ b).upper n (by omega) j v (h_ne_zero_699 wed_100) (CoefficientHeight.local_bound_of_frame_membership hC.algebraic_extension_condition_1 C.X x n j wed_100)
  have h_loc_21451 : (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (μ b ^ m)) = m * mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (μ b) := by
    rw [← hM.valuation_extension_condition_77.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [multiplier_pow]
  rw [exists_det_difference_representation, h_loc_21451] at key
  unfold coefficient_bound_of_algebraic_independence
  rw [hm] at key
  push_cast at key
  linarith

end w_arith.IntermediateFieldIndependence_2.Height
