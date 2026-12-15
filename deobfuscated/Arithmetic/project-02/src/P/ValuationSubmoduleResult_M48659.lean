import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module
open scoped NNReal Classical

namespace FinsuppSubmodule

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem frame_mul_image_eq (hc : Bou_101) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(hol_100 Ω s + c • X.K)) := by
  have hM := hc.intermediate_field_polynomial_condition_holds_6
  have hI := hc.algebraic_extension_condition_1
  have hds : ∀ P : Place_1 Ω F, (hol_100 Ω s + c • X.K) P = P.valuation_pow_degree_le_of_total_degree_le s + c * X.K P := fun P => by
    simp [holomorphic_order_eq_valuation_exponent hc.algebraic_relation hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.place_bound_const_mul hM ((P.filtration_iff_le_valuation hs0).2 le_rfl) (hq P)
    refine P.place_order_antitone ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, Place_1.local_contribution_bound_zero]
    have h1 := (P.filtration_iff_le_valuation hp0).1 (hp P)
    refine (P.filtration_iff_le_valuation (div_ne_zero hp0 hs0)).2 ?_
    rw [P.ord_div hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end FinsuppSubmodule

open FinsuppSubmodule

theorem valuation_submodule_result : valued_submodule_condition_3 := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c nor_101 s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.algebraic_extension_condition_1
  obtain ⟨E, hE⟩ : ∃ E : CartierDivisor Ω F, E = hol_100 Ω s + c • C.X.K := ⟨_, rfl⟩
  have h_loc_1940 : (0 : CartierDivisor Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.filtration_iff_le_valuation hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, holomorphic_order_eq_valuation_exponent hc.algebraic_relation hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have h_loc_4770 := hc.algebraic_extension_condition_2 Ω F C.X
  have exists_weighted_homogeneous_monic_relation : E.finrank_adjoin_le_card_of_galois_labels = c * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) := by
    rw [hE, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hc.algebra_condition_12 Ω F s hs0, h_loc_4770, zero_add]
  refine ⟨E, h_loc_1940, exists_weighted_homogeneous_monic_relation, fun n hn2 => ?_⟩
  obtain ⟨h_arg_9410, -, -, -, mulC⟩ := hb L Ω F t ht hg C c nor_101
  obtain ⟨prime_presentation_add, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨sequence_algebra_target_nonempty, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have is_unit_of_matrix_base_change := frame_mul_image_eq hc C.X c n hs0
  rw [← hE] at is_unit_of_matrix_base_change
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    theta_translate_mono hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 h_loc_1940 P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have ad_single_1 : is_bounded_subspace (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [is_unit_of_matrix_base_change]; exact hdl.sub _ _ _ sequence_algebra_target_nonempty hle
  have bound : ∀ b : AbsoluteValueExtensionPoint L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v wed_100 q hq => (mulC n hn2 b v wed_100 q hq).1
  have pos : ∀ b : AbsoluteValueExtensionPoint L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, hlo_136, h_loc_1051⟩ := h_arg_9410.1 b
    rw [← hlo_136] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [h_loc_1051 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    prime_presentation_add ad_single_1 pos (hdl.line (C.ν c) (C.X.R c 0) s h_arg_9410 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have exists_det_difference_representation : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [exists_det_difference_representation, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 prime_presentation_add).1, is_unit_of_matrix_base_change] at hml
  have hrk := hc.field_algebra_condition_16 Ω F ((c + n) • C.X.K + -E) (by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.neg_label_value, exists_weighted_homogeneous_monic_relation, h_loc_4770]; nlinarith)
  rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.neg_label_value, exists_weighted_homogeneous_monic_relation, h_loc_4770] at hrk
  have h_loc_10667 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold coefficient_bound_of_algebraic_independence bivariate_polynomial_size
    rw [neg_zero, ← h_loc_10667]
    linarith
  · have h_loc_24516 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 h_arg_9410).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have h_loc_3999 : is_bounded_subspace (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact ad_single_1
    have height_pair_one := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ h_arg_9410 hsub) prime_presentation_add h_loc_3999
      (fun b v wed_100 q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub wed_100) q hq) h_loc_24516 hna
    rwa [Submodule.map₂_span_singleton_eq_map, is_unit_of_matrix_base_change, neg_add_eq_sub] at height_pair_one

end w_arith.IntermediateFieldIndependence_2.Height
