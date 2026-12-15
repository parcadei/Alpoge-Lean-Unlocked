module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.RegularOnSmul_M79014
public import P.DerivationMvPolynomialAeval_M59310

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace ideal_factorization_condition_7
open NumberField IsDedekindDomain FractionalIdeal Neron_1 Neron_1.number_ring_condition_3

theorem is_transcendence_basis_of_independent {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : Dua_100 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem gram_form_neg {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    gram_form_eq_quadratic_of_sum L (-φ) x = -gram_form_eq_quadratic_of_sum L φ x := by
  unfold gram_form_eq_quadratic_of_sum
  exact neg_smul _ _

theorem exists_mem_order_le_count {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ placeOrder_1 w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_ne_zero_699 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_le_4102 : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have eva_108 : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI h_ne_zero_699, count_self] at this
    omega
  obtain ⟨c, h_mem_2316, h_arg_7424⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h_le_4102 eva_108)
  have hc0 : c ≠ 0 := fun h => h_arg_7424 (h ▸ zero_mem _)
  refine ⟨c, h_mem_2316, hc0, not_lt.1 fun hlt => h_arg_7424 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 h_mem_2316)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, blo_104⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have h_loc_4412 : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [blo_104]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have h_loc_16021 : J ≠ 0 := fun h => h_loc_4412 (by rw [h]; simp)
  have h_loc_18314 : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = placeOrder_1 w c - count L w I := by
    rw [blo_104, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), count_span_singleton_eq_place_order w hc0,
      count_inv]
    ring
  rw [count_coe L w h_loc_16021] at h_loc_18314
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd h_loc_16021 w.irreducible).1 (by omega)
  have commuting_matrix_polynomial_relation : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [blo_104, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, commuting_matrix_polynomial_relation, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end ideal_factorization_condition_7

open ideal_factorization_condition_7 NumberField IsDedekindDomain FractionalIdeal Neron_1 Neron_1.number_ring_condition_3 in
public theorem dedekind_arithmetic_property_2 : arithmetic_finiteness_condition_1 := by
  intro h_le_6850 h_le_5627 special_linear h_loc_16544 L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g φ x I hx hI0 h_arg_4531 s
  classical
  obtain ⟨w, hw⟩ := (special_linear L a).2.1 s
  obtain ⟨O, h_arg_12608, h_arg_4708, h_exists_82⟩ := number_field_prime_condition_holds_2 L K g (gram_form_eq_quadratic_of_sum L φ x) I hI0 h_arg_4531 w
  obtain ⟨T, hT⟩ := dedekind_field_condition_holds_14 L K g w O x (is_transcendence_basis_of_independent hx) h_arg_12608 h_arg_4708
  have h_loc_17789 : Dua_100 L T := ((h_le_6850 L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, coordinate_pair_polynomial_1, h_loc_12629, h_iff_47⟩ := h_loc_16544 L K F a ψ nonvanishing_on_closed_ball_of_frequently g s w O T hw hT h_loc_17789
  obtain ⟨f₀, hf₀, -⟩ := ((h_le_6850 L K g T).2.2 h_loc_17789).1 (gram_form_eq_quadratic_of_sum L φ x)
  have complex_function_pairing : gram_form_eq_quadratic_of_sum base_field (ψ φ) (ψ ∘ x) = gram_form_eq_quadratic_of_sum base_field (ψ f₀) (ψ ∘ T) := by
    have h := (h_le_5627 L K base_field F a ψ g 2 ![φ, -f₀] ![x, T] nonvanishing_on_closed_ball_of_frequently.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, gram_form_neg, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [gram_form_neg, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ weighted_local_height s (ψ φ) (ψ ∘ x) := by
    unfold weighted_local_height
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨coordinate_pair_polynomial_1, ψ ∘ T, ψ f₀, h_loc_12629, complex_function_pairing, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), nonvanishing_on_closed_ball_of_frequently.1, RingHom.comp_apply, coordinate_pair_polynomial_1.const]
  obtain ⟨c₁, h_arg_3124, h_ne_zero_390, hc₁⟩ := exists_mem_order_le_count w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have lie_103 := abs_norm_factor_ne_zero w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero h_ne_zero_390 (inv_ne_zero lie_103)
    have hreg : RegularOn_1 L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • gram_form_eq_quadratic_of_sum L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [gram_form_eq_quadratic_of_sum]
    have h := h_exists_82 _ hc0 hreg
    rw [place_order_mul_1 w h_ne_zero_390 (inv_ne_zero lie_103), place_order_inv_1] at h
    have := place_order_abs_norm_pos w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := height_one_ideal_bound L K w O h_arg_12608 h_arg_4708 f₀ hf
  have hreg : RegularOn_1 L O (algebraMap L K e⁻¹ • gram_form_eq_quadratic_of_sum L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, gram_form_eq_quadratic_of_sum, smul_smul]
  have hle := h_exists_82 e⁻¹ (inv_ne_zero he0) hreg
  rw [place_order_inv_1] at hle
  refine ⟨c₁, h_arg_3124, ?_⟩
  have h_ne_zero_336 : c₁ * e ≠ 0 := mul_ne_zero h_ne_zero_390 he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (h_arg_4708 _).2 ((valuation_le_one_iff_of_lies_above w (inv_ne_zero h_ne_zero_336)).2
    (by rw [place_order_inv_1, place_order_mul_1 w h_ne_zero_390 he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_390
  have lie_bracket_eq_zero_of_ne : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have h_mem_687 : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (h_iff_47 _).1 h_mem_687
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * weighted_local_height s (ψ φ) (ψ ∘ x) := by gcongr

end w_arith.AbelianHeights_1.Dual
