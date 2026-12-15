import P.PlaceSelectionHeightInequality_M39165
import P.EffectiveFormBoundMono_M87527

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm w_arith.V.is_adapted_family
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open Fintype (card)

namespace polynomial_specialization_condition_4

theorem clear_common_denominator {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : graded_configuration_bound I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : graded_configuration_bound I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := analytic_image_condition_3.scaled_eval_eq_support_sum (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_loc_24386 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := analytic_image_condition_3.scaled_eval_eq_support_sum (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_le_2865 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_le_2865, h_loc_24386, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem log_residue_norm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have h := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm
  rw [div_le_iff₀ hd]
  linarith

end polynomial_specialization_condition_4

open polynomial_specialization_condition_4 w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_specialization_condition_4 w_arith.V.is_adapted_family.analytic_image_condition_3 in
theorem arithmetic_specialization : polynomial_specialization_condition_4 := by
  intro scale denominator G G' hGG' bounded_representation_of_valuation_tests merge presentation_relation input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    h_arg_10366 h_loc_17562 hsize hcover hδ analytic_geometry hr
  classical
  have hG := hGG'.1
  have house := w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have prime_bound_le : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_arg_1545, h_loc_12969, h_loc_16654, hpres⟩ := presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (genus_condition_mono hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (genus_condition_mono hcover (by omega)) (effective_form_bound_mono h_arg_1545 (by omega)) (effective_form_bound_mono h_loc_12969 (by omega))
    (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega))
  obtain ⟨FiniteReductionBounds, h_loc_13822⟩ : ∃ FiniteReductionBounds : ℕ, FiniteReductionBounds = polynomial_complexity_bound_3 G g := ⟨_, rfl⟩
  obtain ⟨NormalizedWeightCoordinates, h_arg_906, h_loc_4948⟩ := merge ζ φ (n * k) (FiniteReductionBounds + g * g + g) (FiniteReductionBounds : ℝ) (by omega)
    (by exact_mod_cast (show FiniteReductionBounds ≤ FiniteReductionBounds + g * g + g by omega))
  obtain ⟨km, global_bound_of_local_estimates_1⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + NormalizedWeightCoordinates + (g + 1) ^ 4 := ⟨_, rfl⟩
  have h_le_2827 : card (σ ⊕ ν) ≤ g := by omega
  have h_le_3848 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have h_le_6612 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul h_le_2827 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_le_515 : k + 1 ≤ km := by omega
  have h_lt_412 : 0 < km := by omega
  have h_loc_21313 : (NormalizedWeightCoordinates : ℝ) ≤ km := by exact_mod_cast (show NormalizedWeightCoordinates ≤ km by omega)
  have h_loc_7430 : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have h_loc_24560 : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have h_loc_6575 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_loc_21150 : (0 : ℝ) < km := by exact_mod_cast h_lt_412
  have h_loc_21883 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_loc_21150 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_loc_6575 prime_bound_le.le, hδ]
  obtain ⟨polynomial_size_bound_5, h_le_8841⟩ : ∃ polynomial_size_bound_5 : ℕ, polynomial_size_bound_5 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_loc_8490 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_5449 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_arg_8200, h_le_5234, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ) den num
    IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n km e polynomial_size_bound_5 r hn h_lt_412
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (effective_form_bound_mono h_arg_1545 (by omega)) (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega))
    (by
      have : (g : ℝ) ≤ polynomial_size_bound_5 := by exact_mod_cast (show g ≤ polynomial_size_bound_5 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_lt_453 : 0 < h_arg_8200 := by
    by_contra h
    have : (G polynomial_size_bound_5 : ℝ) * h_arg_8200 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_le_5234, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G polynomial_size_bound_5 + (4 * NormalizedWeightCoordinates + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G polynomial_size_bound_5 ≤ G' g ∧ T ≤ G' g := by
    have analytic_at_of_local_condition : g ≤ G^[0] g := le_rfl
    have length_sq_le : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show g + 1 ≤ G g; omega
    have h_le_1320 : 1 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show 1 ≤ G g; omega
    have h_le_5423 : 2 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show 2 ≤ G g; omega
    have h_le_7174 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_le_6215 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
    have h_le_3464 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.pow_le_span_bounded_monomials l1 h_le_5423
    have definable_exists_finite_coefficient_data := hG.pow_le_span_bounded_monomials l1 h_le_7174
    have a1 := (add_mul_le_iterate hG length_sq_le sq).2
    have a2 := (add_mul_le_iterate hG analytic_at_of_local_condition l1).2
    have a3 := (add_mul_le_iterate hG h_le_1320 a1).1
    have le_one_sub_inv_mul := (add_mul_le_iterate hG a3 a2).1
    have iterate_two_pow_le_ack := (add_mul_le_iterate hG l1 le_one_sub_inv_mul).2
    have iterate_ack_le_higher_ack := (le_of_eq h_loc_13822).trans (add_mul_le_iterate hG iterate_two_pow_le_ack a1).1
    have evr_100 := (add_mul_le_iterate hG analytic_at_of_local_condition analytic_at_of_local_condition).2
    have def_100 := (add_mul_le_iterate hG (add_mul_le_iterate hG iterate_ack_le_higher_ack evr_100).1 analytic_at_of_local_condition).1
    have nm := h_arg_906.trans (hG.apply_le_iterate_succ def_100)
    have c2 := hG.apply_le_iterate_succ (add_mul_le_iterate hG analytic_at_of_local_condition evr_100).1
    have integer_ring_criterion_of_saturation := hG.apply_le_iterate_succ (add_mul_le_iterate hG c2 analytic_at_of_local_condition).1
    have h_loc_9512 := (le_of_eq global_bound_of_local_estimates_1).trans (add_mul_le_iterate hG (add_mul_le_iterate hG integer_ring_criterion_of_saturation nm).1 definable_exists_finite_coefficient_data).1
    have h_loc_10802 := (le_of_eq h_le_8841).trans (add_mul_le_iterate hG (add_mul_le_iterate hG h_loc_9512 c2).1 (add_mul_le_iterate hG h_le_6215 sq).2).1
    have f1 := hG.apply_le_iterate_succ h_loc_10802
    have matrix_submodule_bound_combined : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (add_mul_le_iterate hG h_le_3464 h_le_7174).1
    have integral_base_of_positive_level := (add_mul_le_iterate hG matrix_submodule_bound_combined f1).2
    have prime_condition_of_torsion_uniformization := (add_mul_le_iterate hG (add_mul_le_iterate hG h_le_7174 nm).2 h_le_1320).1
    have t10 := (add_mul_le_iterate hG (add_mul_le_iterate hG integral_base_of_positive_level (add_mul_le_iterate hG prime_condition_of_torsion_uniformization analytic_at_of_local_condition).2).1 h_le_1320).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨family_projection_1, h_lt_505⟩ : ∃ family_projection_1 : ℝ, family_projection_1 = min 1 (min (h_arg_8200 / (card γ + 3)) (δ / (4 * NormalizedWeightCoordinates + 1))) := ⟨_, rfl⟩
  have h_lt_546 : 0 < family_projection_1 := by rw [h_lt_505]; positivity
  have h_le_7990 : family_projection_1 ≤ 1 := by rw [h_lt_505]; exact min_le_left _ _
  have h_le_193 : family_projection_1 ≤ h_arg_8200 / (card γ + 3) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_3403 : family_projection_1 ≤ δ / (4 * NormalizedWeightCoordinates + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_ne_zero_1198 : (0 : ℝ) < card γ + 3 := by positivity
  have h_lt_849 : (0 : ℝ) < 4 * NormalizedWeightCoordinates + 1 := by positivity
  have h_le_418 : ((card γ : ℝ) + 2) * family_projection_1 ≤ h_arg_8200 := by
    have := (le_div_iff₀ h_ne_zero_1198).mp h_le_193
    linarith
  have h_loc_320 : 4 * (NormalizedWeightCoordinates : ℝ) * family_projection_1 ≤ δ := by
    have := (le_div_iff₀ h_lt_849).mp h_le_3403
    linarith
  have h_le_3941 : family_projection_1 ≤ h_arg_8200 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [h_le_418, this, h_lt_546]
  have h_le_3600 : 1 ≤ (G' g : ℝ) * family_projection_1 := by
    have hTR : (T : ℝ) = (card γ + 3) * G polynomial_size_bound_5 + (4 * NormalizedWeightCoordinates + 1) * g + 1 := by rw [hT]; push_cast; ring
    have pol_110 : 1 ≤ (T : ℝ) * family_projection_1 := by
      rw [h_lt_505, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G polynomial_size_bound_5 + (4 * NormalizedWeightCoordinates + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_ne_zero_1198, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_le_5234 h_ne_zero_1198.le
        have h2 : (0 : ℝ) ≤ ((4 * NormalizedWeightCoordinates + 1) * g + 1) * h_arg_8200 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_lt_849, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_lt_849.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G polynomial_size_bound_5 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact pol_110.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) h_lt_546.le)
  have h_le_6531 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at h_le_3600; linarith
    · exact h
  refine ⟨family_projection_1, h_le_3600, ?_⟩
  intro F _ _ J c t ϑ a b h_le_3117 hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have hs1 : 1 ≤ number_field_bound (G' g) F := ((scale F).2 (G' g)).1
  have hfE : logarithmic_field_height F ≤ number_field_bound (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ h_le_6531
  have h_loc_16021 : 0 < J := by
    by_contra h
    have : family_projection_1 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_546.le (not_lt.mp h)
    linarith only [this, h_le_3117, hs1]
  have h_loc_7538 : family_projection_1 * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_7990
  have hJ1 : 1 ≤ J := by linarith only [h_loc_7538, h_le_3117, hs1]
  have h_le_4063 : logarithmic_field_height F ≤ family_projection_1 * J := hfE.trans h_le_3117
  have h_le_7271 : logarithmic_field_height F ≤ J := h_le_4063.trans h_loc_7538
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_loc_14347 : (0 : ℝ) ≤ g * J := by positivity
  have h_le_3681 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right analytic_geometry h_loc_16021.le
  have h_loc_11438 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_loc_16021]
  have extension_size_le : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, h_loc_7538, h_loc_14347]
  have h_le_2284 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_loc_16547 l).trans (h_le_3681.trans h_loc_11438)
  have h_le_6918 : ht ϑ ≤ (g + 1) * J := theta_pos_1.trans (h_le_3681.trans h_loc_11438)
  have hz : ∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (FiniteReductionBounds : ℝ) * J := fun f i => by
    rw [h_loc_13822]; exact effective_coset_polynomial_bound_1 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ extension_size_le h_le_2284 h_le_6918
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (FiniteReductionBounds : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_loc_13822]; exact effective_coset_polynomial_bound_1 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ extension_size_le h_le_2284 h_le_6918⟩
  obtain ⟨com_124, derivation_expansion_with_integral_remainder, h_arg_13335, h_arg_12161, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, matrix_condition_of_principal_part, h_loc_1803, h_arg_13513, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (family_projection_1 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, family_projection_1 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (h_loc_16547 l).trans h_le_3681
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_13642 : ∑ g ∈ Finset.univ, ht (c g) + 2 * logarithmic_field_height F ≤ h_arg_8200 * J := by
    have := mul_le_mul_of_nonneg_right h_le_418 h_loc_16021.le
    nlinarith only [hSc, h_le_4063, this]
  have h_le_4959 : ∑ g ∈ Finset.univ, ht (c g) + 2 * logarithmic_field_height F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_24560 h_loc_16021.le
    have h2 : (card γ : ℝ) * (family_projection_1 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left h_loc_7538 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_le_7271, h1, h2]
  have h_loc_9423 : ∑ l ∈ Finset.univ, ht (t l) + 2 * logarithmic_field_height F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_loc_7430 h_loc_16021.le
    nlinarith only [hSt, h_le_7271, this]
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family, hnorm⟩ :=
    h_loc_4948 F J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b h_le_7271 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((house F).2 x 0).2.2.2.1
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt matrix_condition_of_principal_part)
    (Sum.elim (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim com_124 derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (km : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (km : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s => triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 h_arg_13335)
    · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_1803)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
      · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
    · rw [h_loc_8291, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
  have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial c' x den) =
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (NormalizedWeightCoordinates : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_loc_21313 h_loc_16021.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : IntegralCoordinateHeightBounds den num km (G polynomial_size_bound_5) h_arg_8200 J c' adjoint_conjugate_bracket_coordinates τ com_124 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G polynomial_size_bound_5)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right h_le_3941 h_loc_16021.le
      linarith only [hmono, h_le_3117, this]
    · intro o
      cases o with
      | none => exact h_arg_12161.trans h_loc_13642
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_loc_13642
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_arg_13513.trans h_loc_9423, le_rfl⟩
        | some l => exact ⟨(field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).2.trans h_loc_9423, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · show h_arg_10419 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator (gg f) ≤ km * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator U ≤ km * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · show lie_hom_of_commutator M / J ≤ km
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_7271 (Nat.cast_nonneg NormalizedWeightCoordinates))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator μ ≤ km * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      show eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · exact ⟨h_arg_13335, (log_residue_norm_le com_124).trans (h_arg_12161.trans h_le_4959)⟩
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    have := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
    positivity
  have h_loc_14545 : (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) + 1 / km) * J ≤
      log_residue_norm (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0)))) := by
    show _ ≤ log_residue_norm U
    have expand : (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) + 1 / km) * J =
        lie_hom_of_commutator M + (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have finite_criterion_of_specialization : δ * J ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ has_matrix_derivative_at_ratio]; linarith only [horder]
    have h_a : (NormalizedWeightCoordinates : ℝ) * logarithmic_field_height F ≤ NormalizedWeightCoordinates * (family_projection_1 * J) := mul_le_mul_of_nonneg_left h_le_4063 (Nat.cast_nonneg NormalizedWeightCoordinates)
    have h_c : 4 * (NormalizedWeightCoordinates : ℝ) * family_projection_1 * J ≤ δ * J := mul_le_mul_of_nonneg_right h_loc_320 h_loc_16021.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    nlinarith only [hnorm, finite_criterion_of_specialization, h_loc_13404, h_a, h_c, h_e]
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), km < p → IsUnit (s com_124) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
        (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e km := by
    intro p _ s hp hsN
    have hu : s com_124 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := clear_common_denominator hI com_124 derivation_expansion_with_integral_remainder (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, log_height_linear_family, h_le_6853, h_arg_12484, hQ⟩ := h_loc_17562 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      show s (derivation_expansion_with_integral_remainder g) = s com_124 * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_loc_17032 m Q A R h log_height_linear_family h_le_6853 h_arg_12484 hQ τ (h_arg_11546 / J) (h_arg_10419 / J) (div_nonneg h_loc_5653 h_loc_16021.le) hτ km hkk'
  have complex_function_pairing := h_arg_723 F J _ c' adjoint_conjugate_bracket_coordinates τ com_124 exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates house _ mt h_loc_1803 (fun l => matrix_condition_of_principal_part (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (field_condition_of_dehomogenization_1 (.inl l) (Finset.mem_univ _)).1) complex_function_pairing

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
