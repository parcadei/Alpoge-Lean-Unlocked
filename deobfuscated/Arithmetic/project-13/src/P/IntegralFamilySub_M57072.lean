import P.ExistsGluedResidueData_M97681
import P.IdealEstimateLinearIndependence_M77753
import P.IntegralFamilySub_M13919

namespace w_arith.AllDegreesForm_1

structure FiniteCodingHypotheses : Prop where
  code : derivation_condition_3
  auxiliary_bivariate_family : local_approximation_of_integral_approximation
  denominator : bounded_common_denominator
  finite : polynomial_height_condition_53
  infinite : integral_frame_exp_coeff_bounds
  kernel : number_field_specialization_condition
  presentation_relation : arithmetic_polynomial_condition_80
  exists_uniform_affine_relation_bound : number_field_polynomial_height_condition_5
  extend : bounded_integral_lifts_of_frame_change
  value : integral_frame_specialization_condition
  generators : arithmetic_polynomial_of_height_specialization
  abelian_height_galois_bound : arithmetic_polynomial_lifting
  conductor : exists_taylor_substitution_congruent
  maximal : maximal_ideal_generators_of_mem_prime
  number_field_polynomial_condition_9 : arithmetic_polynomial_specialization
  power : arithmetic_matrix_of_polynomial_conditions
  symbol : arithmetic_polynomial_approximation
  arithmetic_polynomial_condition_23 : arithmetic_polynomial_interpolation
  exists_glued_residue_data : polynomial_conclusion_of_elimination_compat
  number_field_polynomial_condition_62 : taylor_substitution_linear_congruence
  normal : nonempty_bounded_integral_polynomial_data_1
  inverse : arithmetic_polynomial_descent
  parameter : arithmetic_polynomial_uniformity
  small : polynomial_height_bound_of_uniformity
  monomial : etale_inverse_coefficient_formula
  shift : arithmetic_polynomial_separation
  order : arithmetic_mv_polynomial_condition
  flag : polynomial_coefficient_condition_of_descent
  number_field_polynomial_condition_holds_17 : repeated_integral_tuple_data_nonempty
  presentation : polynomial_criterion_of_matrix_derivation_degree
  data : glued_residue_number_field_polynomial_hypothesis

theorem number_field_property_of_finite_coding (h : FiniteCodingHypotheses) : arithmetic_matrix_condition_4 :=
  have abelian_height_galois_bound := h.abelian_height_galois_bound h.exists_uniform_affine_relation_bound h.value
  h.data (h.presentation (h.presentation_relation h.code h.auxiliary_bivariate_family h.denominator h.finite h.infinite h.kernel)
      h.code h.extend) h.value
    abelian_height_galois_bound h.number_field_polynomial_condition_62
    (h.flag h.conductor
      (h.exists_glued_residue_data h.exists_uniform_affine_relation_bound (h.symbol h.exists_uniform_affine_relation_bound h.value (h.generators h.exists_uniform_affine_relation_bound h.value) abelian_height_galois_bound
        (h.power (h.number_field_polynomial_condition_9 h.maximal))) (h.arithmetic_polynomial_condition_23 h.exists_uniform_affine_relation_bound))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.number_field_polynomial_condition_holds_17

end w_arith.AllDegreesForm_1

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

variable {F : Type} [Field F] [NumberField F]

private lemma degree_exponential_bound_pos : 0 < degree_exponential_bound F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold degree_exponential_bound
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)

private lemma house_le_of_forall_infinite_place {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma finite_algebraic_integers_of_bounded_house (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩

omit [NumberField F] in
private lemma norm_at_place_triangle_sub (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)

omit [NumberField F] in
private lemma norm_at_place_lt_of_mem_convex_body {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩

omit [NumberField F] in
private lemma mem_convex_body_of_norm_at_place_lt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1

open scoped Classical in
private lemma volume_convex_body_constant (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]

private lemma house_count_volume_bound {R : ℝ} (hR : 2 * degree_exponential_bound F ≤ R) :
    (R - degree_exponential_bound F) ^ finrank ℚ F ≤
      ({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℝ) * (2 * degree_exponential_bound F) ^ finrank ℚ F := by
  classical
  have hμ : 0 < degree_exponential_bound F := degree_exponential_bound_pos
  have hfin := finite_algebraic_integers_of_bounded_house (F := F) R
  set T := hfin.toFinset
  set a : ℝ≥0 := ⟨R - degree_exponential_bound F, by linarith⟩
  set b : ℝ≥0 := ⟨2 * degree_exponential_bound F, by linarith⟩
  have hcover : (convexBodyLT F fun _ => a) ⊆ ⋃ u ∈ T,
      (· + -mixedEmbedding F (u : F)) ⁻¹' convexBodyLT F fun _ => b := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := number_field_independence_condition_holds F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
      (by simp) x
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    simp only [mul_one] at hxu
    refine Set.mem_biUnion (x := v) ?_ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change house (v : F) ≤ R
      refine house_le_of_forall_infinite_place (by linarith) fun w => ?_
      have h1 := norm_at_place_triangle_sub w x (mixedEmbedding F (algebraMap (𝓞 F) F v))
      have h2 : normAtPlace w x < R - degree_exponential_bound F := norm_at_place_lt_of_mem_convex_body hx w
      rw [normAtPlace_apply] at h1
      have h3 := hxu w
      rw [RingOfIntegers.coe_eq_algebraMap]
      linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine mem_convex_body_of_norm_at_place_lt fun w => ?_
      change normAtPlace w _ < 2 * degree_exponential_bound F
      rw [← RingOfIntegers.coe_eq_algebraMap] at hxu
      linarith [hxu w]
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_biUnion_finset_le T _)
  simp only [measure_preimage_add_right, volume_convex_body_constant, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [mul_left_comm] at hvol
  have hnn : convexBodyLTFactor F * a ^ finrank ℚ F ≤
      convexBodyLTFactor F * ((T.card : ℝ≥0) * b ^ finrank ℚ F) := by
    exact_mod_cast hvol
  have hc0 : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 (convexBodyLTFactor_ne_zero (K := F))
  have hle' := le_of_mul_le_mul_left hnn hc0
  have ha : (a : ℝ) = R - degree_exponential_bound F := rfl
  have hb : (b : ℝ) = 2 * degree_exponential_bound F := rfl
  rw [Set.ncard_eq_toFinset_card _ hfin, ← ha, ← hb]
  exact_mod_cast hle'

theorem ideal_height_condition_holds : ideal_height_condition_6 := by
  intro F _ _ R hR
  have hμ : 0 < degree_exponential_bound F := degree_exponential_bound_pos
  by_cases h2 : 2 * degree_exponential_bound F ≤ R
  · have key := house_count_volume_bound h2
    calc (R / (4 * degree_exponential_bound F)) ^ finrank ℚ F
        ≤ ((R - degree_exponential_bound F) / (2 * degree_exponential_bound F)) ^ finrank ℚ F := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (R - degree_exponential_bound F) ^ finrank ℚ F / (2 * degree_exponential_bound F) ^ finrank ℚ F := div_pow _ _ _
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          exact key
  · have h0 : (0 : 𝓞 F) ∈ {x : 𝓞 F | house (x : F) ≤ R} := by
      simpa [house] using hR
    have hn : 0 < {x : 𝓞 F | house (x : F) ≤ R}.ncard :=
      Set.ncard_pos (finite_algebraic_integers_of_bounded_house R) |>.2 ⟨0, h0⟩
    calc (R / (4 * degree_exponential_bound F)) ^ finrank ℚ F ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ _ := by exact_mod_cast hn

theorem le_ncard_integers_of_house_le : ideal_height_condition_6 := ideal_height_condition_holds

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module InfinitePlace

private def infinite_place_coordinate {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ :=
  if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im

private lemma infinite_place_coordinate_sub {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : infinite_place_coordinate w j (x - y) = infinite_place_coordinate w j x - infinite_place_coordinate w j y := by
  unfold infinite_place_coordinate
  split_ifs <;> simp [map_sub]

private lemma abs_infinite_place_coordinate_le {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |infinite_place_coordinate w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold infinite_place_coordinate
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private lemma place_lt_twice_of_coordinates_lt {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |infinite_place_coordinate w j x| < r) :
    w x < 2 * r := by
  have twisted_real_part_cosine_bound : |(w.embedding x).re| < r := by
    simpa [infinite_place_coordinate] using h ⟨0, mult_pos⟩
  have has_fderiv_at_im_of_has_deriv_at : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [infinite_place_coordinate] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]

private lemma ideal_norm_le_product_exp {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {x : 𝓞 F} (hx : x ∈ I) (h0 : x ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hx
  have eva_108 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h0
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero eva_108) (Ideal.absNorm_dvd_absNorm_of_le hle)
  rw [Ideal.absNorm_span_singleton] at hle'
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hle'
    _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl

private lemma abs_sub_lt_one_of_floor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

theorem number_field_ideal_criterion : ideal_box_count_bound_by_norm := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with h_loc_20177
  set N : ℝ := (Ideal.absNorm I : ℝ) with h_loc_22791
  have hd : 0 < finrank ℚ F := finrank_pos
  by_cases h0 : ∃ w, ρ w = 0
  · obtain ⟨wei_121, hw0⟩ := h0
    have hsub : S ⊆ {0} := by
      intro s hs
      have h1 := hs.2 wei_121
      rw [hw0] at h1
      by_contra eva_108
      have hne' : (s : F) ≠ 0 := by exact_mod_cast eva_108
      exact absurd (pos_iff.2 hne') (not_lt.2 h1)
    have h1 : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (Set.ncard_singleton 0).le
    calc (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (hρ w) _
        exact one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg hP0 (Nat.cast_nonneg _)) _)))
  push Not at h0
  have h_lt_112 : ∀ w, 0 < ρ w := fun w => lt_of_le_of_ne (hρ w) (h0 w).symm
  have hP : 0 < P := Finset.prod_pos fun w _ => pow_pos (h_lt_112 w) _
  have hN : 0 < N :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  set μ := (N / P) ^ ((finrank ℚ F : ℝ)⁻¹) with h_arg_11858
  have hμ : 0 < μ := Real.rpow_pos_of_pos (div_pos hN hP) _
  have h_loc_13164 : μ ^ finrank ℚ F = N / P := Real.rpow_inv_natCast_pow (div_pos hN hP).le hd.ne'
  set t := μ / 2 with h_arg_10601
  have ht : 0 < t := by positivity
  set K := ⌊2 / t⌋₊ with h_loc_10744
  let idx : 𝓞 F → (w : InfinitePlace F) → Fin w.mult → Fin (K + 1) := fun s w j =>
    ⟨min ⌊(infinite_place_coordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnn : ∀ s ∈ S, ∀ w j, 0 ≤ (infinite_place_coordinate w j (s : F) + ρ w) / (t * ρ w) := by
    intro s hs w j
    have h1 := (abs_infinite_place_coordinate_le w j (s : F)).trans (hs.2 w)
    have h2 := neg_abs_le (infinite_place_coordinate w j (s : F))
    have := mul_pos ht (h_lt_112 w)
    apply div_nonneg _ this.le
    linarith
  have hidx : ∀ s ∈ S, ∀ w j, ⌊(infinite_place_coordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ ≤ K := by
    intro s hs w j
    apply Nat.floor_le_floor
    have h1 := (le_abs_self _).trans ((abs_infinite_place_coordinate_le w j (s : F)).trans (hs.2 w))
    have h2 := h_lt_112 w
    rw [div_le_div_iff₀ (mul_pos ht h2) ht]
    nlinarith
  have hinj : Set.InjOn idx S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra eva_108
    have hx : s₁ - s₂ ≠ 0 := sub_ne_zero.2 eva_108
    have hmem : s₁ - s₂ ∈ I := I.sub_mem hs₁.1 hs₂.1
    have h_loc_8553 : ∀ w, w ((s₁ - s₂ : 𝓞 F) : F) < μ * ρ w := by
      intro w
      have hr : 0 < t * ρ w := mul_pos ht (h_lt_112 w)
      have := place_lt_twice_of_coordinates_lt w ((s₁ - s₂ : 𝓞 F) : F) (t * ρ w) hr (fun j => by
        have hj := congrArg Fin.val (congrFun (congrFun heq w) j)
        simp only [idx, min_eq_left (hidx s₁ hs₁ w j), min_eq_left (hidx s₂ hs₂ w j)] at hj
        have h1 := abs_sub_lt_one_of_floor_eq (hnn s₁ hs₁ w j) (hnn s₂ hs₂ w j) hj
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr,
          div_lt_one hr] at h1
        push_cast
        rwa [infinite_place_coordinate_sub])
      have h2 : 2 * (t * ρ w) = μ * ρ w := by rw [h_arg_10601]; ring
      linarith
    have hlt : ∏ w : InfinitePlace F, w ((s₁ - s₂ : 𝓞 F) : F) ^ w.mult <
        ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun w _ => pow_pos (pos_iff.2 (by exact_mod_cast hx)) _)
        (fun w _ => pow_lt_pow_left₀ (h_loc_8553 w) (apply_nonneg _ _) mult_ne_zero)
        Finset.univ_nonempty
    have h_loc_13434 : ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult = N := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, h_loc_13164, ← h_loc_20177]
      field_simp
    linarith [ideal_norm_le_product_exp hmem hx]
  have hcard : S.ncard ≤ (K + 1) ^ finrank ℚ F := by
    calc S.ncard ≤ (Set.univ : Set ((w : InfinitePlace F) → Fin w.mult → Fin (K + 1))).ncard :=
          Set.ncard_le_ncard_of_injOn idx (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
      _ = (K + 1) ^ finrank ℚ F := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hK : (K : ℝ) ≤ 4 * (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    have h1 : (K : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
    have h2 : (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) = μ⁻¹ := by
      rw [← inv_div, Real.inv_rpow (div_pos hN hP).le]
    rw [h2]
    calc (K : ℝ) ≤ 2 / t := h1
      _ = 4 * μ⁻¹ := by rw [h_arg_10601]; field_simp; ring
  calc (S.ncard : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ finrank ℚ F := by exact_mod_cast hcard
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

theorem number_field_ideal_result : ideal_box_count_bound_by_norm := number_field_ideal_criterion

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem finite_house_le (B : ℝ) : {s : 𝓞 F | house (s : F) ≤ B}.Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ B).preimage
    (fun _ _ _ _ h => RingOfIntegers.coe_injective h)).subset fun s hs => ?_
  exact ⟨s.isIntegral_coe, fun φ => (norm_embedding_le_house _ φ).trans hs⟩

private theorem house_sub_le_3 (x y : F) : house (x - y) ≤ house x + house y := by
  rw [sub_eq_add_neg]
  refine (house_add_le _ _).trans (le_of_eq ?_)
  simp only [house, map_neg, norm_neg]

private theorem integral_family_sub_1 {x y : F} (hx : integral_family_condition (id : 𝓞 F → 𝓞 F) x)
    (hy : integral_family_condition (id : 𝓞 F → 𝓞 F) y) : integral_family_condition (id : 𝓞 F → 𝓞 F) (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

theorem integer_ring_finiteness_condition : field_height_condition_2 := by
  intro F _ _ ι b T g R ε hT
  classical
  set L := {s : 𝓞 F | house (s : F) ≤ R ∧ integral_approximation_condition b ((s : F) * g) ε} with hL
  set M := {s : 𝓞 F | house (s : F) ≤ 2 * R ∧
    ∃ η, integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε} with hM
  have key : ∀ s : 𝓞 F, ∃ p : F × F, s ∈ L → integral_family_condition b p.1 ∧ house ((s : F) * g - p.1) ≤ ε ∧
      p.2 ∈ T ∧ integral_family_condition (id : 𝓞 F → 𝓞 F) (p.1 - p.2) := by
    intro s
    by_cases hs : s ∈ L
    · obtain ⟨l, hl, hle⟩ := hs.2
      obtain ⟨t, ht, hlt⟩ := hT l hl
      exact ⟨(l, t), fun _ => ⟨hl, hle, ht, hlt⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  choose P hP using key
  let rep : F → 𝓞 F := fun t => Classical.epsilon fun s => s ∈ L ∧ (P s).2 = t
  have hrep : ∀ s ∈ L, rep (P s).2 ∈ L ∧ (P (rep (P s).2)).2 = (P s).2 := fun s hs =>
    Classical.epsilon_spec (p := fun s' => s' ∈ L ∧ (P s').2 = (P s).2) ⟨s, hs, rfl⟩
  have hmaps : ∀ s ∈ L, ((P s).2, s - rep (P s).2) ∈ (T : Set F) ×ˢ M := by
    intro s hs
    obtain ⟨h0, h0t⟩ := hrep s hs
    obtain ⟨hl, hle, ht, hlt⟩ := hP s hs
    obtain ⟨hlo_200, h_le_5681, exc_101, h_loc_6654⟩ := hP _ h0
    refine ⟨ht, ?_, (P s).1 - (P (rep (P s).2)).1, ?_, ?_⟩
    · have h1 := hs.1
      have h2 := h0.1
      push_cast
      exact (house_sub_le_3 _ _).trans (by linarith)
    · convert integral_family_sub_1 hlt h_loc_6654 using 1
      rw [h0t]
      ring
    · have e : ((s - rep (P s).2 : 𝓞 F) : F) * g - ((P s).1 - (P (rep (P s).2)).1) =
          ((s : F) * g - (P s).1) - ((rep (P s).2 : F) * g - (P (rep (P s).2)).1) := by
        push_cast
        ring
      rw [e]
      exact (house_sub_le_3 _ _).trans (by linarith)
  have hinj : Set.InjOn (fun s => ((P s).2, s - rep (P s).2)) L := by
    intro s _ s' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact sub_left_injective h2
  have hfin : ((T : Set F) ×ˢ M).Finite :=
    T.finite_toSet.prod ((finite_house_le (2 * R)).subset fun s hs => hs.1)
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  rw [Set.ncard_prod, Set.ncard_coe_finset] at hle
  exact_mod_cast hle

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1

open Matrix

theorem finite_matrix_family_property : matrix_independence_condition_1 := by
  classical
  intro d N M y hy
  obtain ⟨r, w, ρ, -, h_loc_9004, h_arg_1133, -⟩ := exists_integral_kernel_parametrization M
  let e : Fin N → Fin N → ℤ := fun j => ρ (Pi.single j 1)
  have hint : ∀ j, ∃ m : ℤ, ∑ i, y i * (e j i : ℝ) = m := fun j => hy _ (h_loc_9004 _)
  choose m hm using hint
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k = ∑ j, k j • e j := by
    have h : ρ k = ∑ j, k j • e j := by
      conv_lhs => rw [← Finset.univ_sum_single k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin N → ℤ) by
        ext i; by_cases h : i = j <;> simp [h], map_zsmul]
    exact (h_arg_1133 k hk).symm.trans h
  have hki : ∀ i, (k i : ℝ) = ∑ j, (k j : ℝ) * (e j i : ℝ) := by
    intro i
    have h := congrFun hk' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  calc ∑ i, y i * (k i : ℝ) = ∑ i, y i * ∑ j, (k j : ℝ) * (e j i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← hki i]
    _ = ∑ j, (k j : ℝ) * ∑ i, y i * (e j i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ((m j * k j : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j]
        push_cast
        ring

end w_arith.AllDegreesForm_1
