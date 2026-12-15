module
public import P.ValuationEqExpNegOfOrderEq_M16539
public import P.DerivationMvPolynomialAeval_M59310
public import P.NumberFieldExtensionCriterion_M65391
public import P.NumberFieldHeightOneCriterion_M72044
public import P.RegularOnSmul_M79014
public import P.LogNormIdealProduct_M40514
public import P.ValuationFieldCondition_M98175

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace number_ring_condition_3

theorem wei_123 {n z P Q E eta_100 : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ eta_100)
    (h : E * n ≤ -z) : n * P / Q * eta_100 ≤ -(z * P / (E * Q)) * eta_100 := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem ereal_coe_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem smooth_multiplier_parameter_ne_zero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = smoothMultipliers_1 L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem function_field_model_base_change {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) {L₁ K₁ L₄ padic_subfield : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field padic_subfield] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ padic_subfield] [Algebra K padic_subfield] [Algebra K₁ padic_subfield] [Algebra L₁ padic_subfield] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ padic_subfield] [IsScalarTower L₁ K₁ padic_subfield] [IsScalarTower K K₁ padic_subfield]
    (h_loc_3002 : log_lattice_top_form_representation) (com_102 : dedekind_field_hypothesis_9)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (h_arg_14491 : Subalgebra (𝓞 L₄) padic_subfield) (T : Fin g → K₁)
    (hw₁ : IsAbovePlace_1 w w₁) (hw₄ : IsAbovePlace_1 w₁ w₄) (hT : AnalyticGroupCoordinatesAtOne w₁ O₁ T)
    (hT₄ : AnalyticGroupCoordinatesAtOne w₄ h_arg_14491 (algebraMap K₁ padic_subfield ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ padic_subfield x ∈ h_arg_14491)
    (h_exists_82 : ∀ c : L₁, c ≠ 0 → RegularOn_1 L₁ O₁ (algebraMap L₁ K₁ c • m.base_change_volume_form L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ placeOrder_1 w₁ c)
    (eva_108 : m.base_change_volume_form L₄ padic_subfield ≠ 0) :
    ∀ t ∈ m.relative_place_values w w₄ (valuation_subring_of_subalgebra h_arg_14491 hT₄.smooth.1), fractional_ideal_place_weight w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    differential_integral_span (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have h_loc_13438 : m.base_change_volume_form L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold AffineFunctionFieldModel.base_change_volume_form
    simp_rw [hA]
    rw [exterior_power_matrix_action, smul_smul]
  have h_loc_11312 : ∀ j, KaehlerDifferential.D L₄ padic_subfield (algebraMap K padic_subfield (m.coord j : K)) =
      ∑ i, algebraMap K₁ padic_subfield (A j i) • KaehlerDifferential.D L₄ padic_subfield (algebraMap K₁ padic_subfield (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ padic_subfield]
    exact padic_scalar_tower_condition T _ (A j) (hA j)
  have h_loc_20492 : m.base_change_volume_form L₄ padic_subfield = algebraMap K₁ padic_subfield (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti padic_subfield g (fun i => KaehlerDifferential.D L₄ padic_subfield ((algebraMap K₁ padic_subfield ∘ T) i)) := by
    unfold AffineFunctionFieldModel.base_change_volume_form
    simp_rw [h_loc_11312]
    rw [exterior_power_matrix_action, smul_smul, IsScalarTower.algebraMap_apply K K₁ padic_subfield (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with h_arg_7251
  set W := exteriorPower.ιMulti padic_subfield g (fun i => KaehlerDifferential.D L₄ padic_subfield ((algebraMap K₁ padic_subfield ∘ T) i))
  have hW : W ≠ 0 := fun h => eva_108 (by rw [h_loc_20492, h, smul_zero])
  have hh₁ : algebraMap K₁ padic_subfield h₁ ≠ 0 := fun h => eva_108 (by rw [h_loc_20492, h, zero_smul])
  have h_ne_zero_884 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, h_arg_5912, rfl⟩
  have h_loc_19343 := com_102 L₄ padic_subfield w₄ h_arg_14491 hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := h_loc_3002 L₄ padic_subfield g (valuation_subring_of_subalgebra h_arg_14491 hT₄.smooth.1) (algebraMap K₁ padic_subfield ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := h_loc_19343 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ padic_subfield c) _ h_arg_5912
  have hψ : algebraMap K₁ padic_subfield h₁ = algebraMap L₄ padic_subfield c * a := by
    have h0 : (algebraMap K₁ padic_subfield h₁ - algebraMap L₄ padic_subfield c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← h_loc_20492, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := com_102 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ h_ne_zero_884
  have hreg : RegularOn_1 L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.base_change_volume_form L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨tangent_size_one_of_height_axioms, hT.mem⟩, ?_⟩
    rw [h_loc_13438, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have h_loc_18314 := h_exists_82 c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [place_order_inv_1] at h_loc_18314
  have analytic_polynomial_condition_of_special_linear : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ padic_subfield (algebraMap L₁ L₄ c₀ / c) ∈ h_arg_14491 := by
    have h2 := mul_mem (hsub _ rat_norm_inv_two_le_one) ha
    convert h2 using 1
    have hlo_110 : algebraMap L₄ padic_subfield c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ padic_subfield, IsScalarTower.algebraMap_apply L₁ K₁ padic_subfield,
      map_div₀ (algebraMap K₁ padic_subfield), hψ]
    field_simp
  have wed_100 := (hT₄.above _).1 hmem
  rw [valuation_le_one_iff_of_lies_above _ (div_ne_zero analytic_polynomial_condition_of_special_linear hc0), div_eq_mul_inv, place_order_mul_1 _ analytic_polynomial_condition_of_special_linear (inv_ne_zero hc0),
    place_order_inv_1] at wed_100
  obtain ⟨e, he, hmul⟩ := exists_ramification_index_place_order hw₄
  rw [hmul c₀ hc₀] at wed_100
  have lie_103 := abs_norm_factor_ne_zero w
  have hP := place_order_abs_norm_pos w
  have hQ : 0 < placeOrder_1 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (valuation_subring_lt_one_iff _ ((map_ne_zero _).2 lie_103)).1 ((hw₁ _).2 ((valuation_subring_lt_one_iff w lie_103).2 hP))
  have exh_100 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => lie_103 (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -placeOrder_1 w₄ c := by nlinarith
  have h_mem_1236 : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(placeOrder_1 w₄ c : ℝ) := by exact_mod_cast hz
  unfold fractional_ideal_place_weight normalizedLogAbs_1
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 lie_103)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < placeOrder_1 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < placeOrder_1 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact wei_123 heR hQR hPR.le exh_100 h_mem_1236


theorem height_one_prime_tower {L : Type} [Field L] [NumberField L] {L₄ padic_subfield : Type} [Field L₄]
    [NumberField L₄] [Field padic_subfield] [Algebra L L₄] [Algebra L₄ padic_subfield]
    (com_102 : dedekind_field_hypothesis_9) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (h_arg_14491 : Subalgebra (𝓞 L₄) padic_subfield) (hw₄ : IsAbovePlace_1 w w₄) (eval2_smul_of_is_homogeneous : IsSmoothPlace_1 L₄ h_arg_14491)
    (h_loc_18341 : ∀ c : L₄, algebraMap L₄ padic_subfield c ∈ h_arg_14491 ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : padic_subfield, ∃ k : ℕ, algebraMap L₄ padic_subfield (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ h_arg_14491 := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := com_102 L₄ padic_subfield w₄ h_arg_14491 eval2_smul_of_is_homogeneous h_loc_18341 x hx
  obtain ⟨e, he, hmul⟩ := exists_ramification_index_place_order hw₄
  have lie_103 := abs_norm_factor_ne_zero w
  have polynomial_relations : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 lie_103
  have hpo : 0 < placeOrder_1 w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ lie_103]
    exact mul_pos he (place_order_abs_norm_pos w)
  refine ⟨(-placeOrder_1 w₄ c).toNat, ?_⟩
  set k := (-placeOrder_1 w₄ c).toNat
  have hc' : algebraMap L₄ padic_subfield c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ padic_subfield (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ padic_subfield (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ padic_subfield c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [h_loc_18341, valuation_le_one_iff_of_lies_above _ (mul_ne_zero (pow_ne_zero _ polynomial_relations) hc),
    place_order_mul_1 _ (pow_ne_zero _ polynomial_relations) hc, ← zpow_natCast, place_order_zpow_1]
  have hk : -placeOrder_1 w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem dedekind_condition_of_factorization (height_linear_forms_le : number_ring_factorization) (hres : relative_place_values_lower_bound) (has_independent_restrictions : le_local_height_of_le_relative_values)
    (hch : exists_smooth_local_coordinates_1) (com_102 : dedekind_field_hypothesis_9) (hsum : finsum_le_height_threshold_of_local_bounds) (hnorm : scaled_log_norm_le_finsum_place_weights)
    (hcomp : exists_compositum_preserving_transcendence_basis) (h_loc_9098 : exists_common_place_above_in_compositum) (h_exists_82 : ideal_count_le_place_order_of_regular_smul) (h_loc_3002 : log_lattice_top_form_representation) :
    equivariant_family_dedekind_field_condition := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, exi_115⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, denominator_mul_height_le_prod⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, h_arg_4531, h_mem_563⟩ := exi_115 L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨complexity_select_option, aeval_factorization, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((fractional_ideal_place_weight w (complexity_select_option w) I : ℝ) : EReal) ≤ m.local_height_contribution w := by
    intro w
    apply has_independent_restrictions g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, padic_subfield, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, h_le_3817, neg_three_quarters_lt_im, h_le_8713, hc1⟩ :=
      h_loc_9098 L K L₁ K₁ L₃ K₃ w (complexity_select_option w) w₃ halg hK₁ hinj hadj (aeval_factorization w) hw₃
    obtain ⟨O₁, h_loc_14223, h_arg_3460, noe_100⟩ := h_exists_82 L₁ K₁ g (m.base_change_volume_form L₁ K₁) I hI0 h_arg_4531 (complexity_select_option w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (complexity_select_option w) O₁ _ denominator_mul_height_le_prod h_loc_14223 h_arg_3460
    obtain ⟨h_arg_14491, hT₄, hsub⟩ := height_linear_forms_le L₁ K₁ g (complexity_select_option w) O₁ T hT L₄ padic_subfield w₄ hc1 h_le_3817
    have h_loc_639 : IsCompositum_1 ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ padic_subfield) (algebraMap K padic_subfield) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨h_arg_2195, -, h_arg_8079, -⟩ := exi_115 L₄ padic_subfield (algebraMap L₁ L₄) h_loc_639
    have eva_108 := smooth_multiplier_parameter_ne_zero h_arg_8079
    obtain ⟨h_loc_18391, h_arg_4740⟩ := hres g L K m w _ L₃ L₄ K₃ padic_subfield w₃ w₄ (valuation_subring_of_subalgebra h_arg_14491 hT₄.smooth.1) neg_three_quarters_lt_im hT₄.above
      (function_field_model_base_change m h_loc_3002 com_102 w (complexity_select_option w) w₄ I O₁ h_arg_14491 T (aeval_factorization w) h_le_3817 hT hT₄ hsub noe_100 eva_108)
    refine ⟨_, h_loc_18391, ?_, h_arg_4740⟩
    have hw₄ : IsAbovePlace_1 w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, neg_three_quarters_lt_im, hw₃]
    intro x
    obtain ⟨k, hk⟩ := height_one_prime_tower com_102 w w₄ h_arg_14491 hw₄ hT₄.smooth hT₄.above (algebraMap K₃ padic_subfield x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ padic_subfield, IsScalarTower.algebraMap_apply L₃ L₄ padic_subfield,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have h_loc_1904 : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((Real.log (m.archimedean_contribution s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have h_loc_24232 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((∑ s : L →+* ℂ, Real.log (m.archimedean_contribution s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [h_loc_1904]
    exact (ereal_coe_sum _ _).symm
  unfold AffineFunctionFieldModel.lang_silverman_constant
  rw [h_loc_24232]
  set A := ∑ s : L →+* ℂ, Real.log (m.archimedean_contribution s).toReal / 2
  set S := ∑ᶠ w, fractional_ideal_place_weight w (complexity_select_option w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have h_loc_17422 : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left h_mem_563 hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.height_threshold_1 + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 h_loc_17422

end number_ring_condition_3

open number_ring_condition_3 in
public theorem number_ring_condition_holds_1 : number_ring_condition_3 := fun height_linear_forms_le hres has_independent_restrictions =>
  dedekind_condition_of_factorization height_linear_forms_le hres has_independent_restrictions dedekind_field_condition_holds_14 height_one_ideal_bound height_one_prime_condition height_one_place_condition_1
    number_field_extension_criterion_3 number_field_height_one_criterion number_field_prime_condition_holds_2 valuation_field_condition_25

end w_arith.AbelianHeights_1.Neron_1
