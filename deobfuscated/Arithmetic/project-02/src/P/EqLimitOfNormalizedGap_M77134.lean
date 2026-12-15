import P.ValuativeRankOneBounds_M01964

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

namespace number_field_absolute_value_condition_7

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma abs_norm_maximal_ideal_le (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma factorial_exp_bound_le_log_sum (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    sum_sq_norm_inner_matrix_mul_vec_eq w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := abs_norm_maximal_ideal_le w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := abs_norm_maximal_ideal_le w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end number_field_absolute_value_condition_7

namespace number_field_absolute_value_condition_7

open Real IsDedekindDomain

lemma rpow_lt_one_iff_of_pos_1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_place_nonneg_2 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma valuation_aeval_lt_one_iff_mem_span (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma eq_limit_of_normalized_gap (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← valuation_aeval_lt_one_iff_mem_span, ← valuation_aeval_lt_one_iff_mem_span, h]

lemma sum_weighted_pos_log_le_degree_mul_height (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma factorial_exp_bound_le_finrank_mul {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : sum_sq_norm_inner_matrix_mul_vec_eq l ≤ finrank ℚ K * sum_sq_norm_inner_matrix_mul_vec_eq w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have level_ne_one : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end number_field_absolute_value_condition_7

theorem number_field_absolute_value_criterion_3 : number_field_absolute_value_condition_7 := by
  intro ValuationDegreeRules hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, h_le_1681, hFE, h_loc_16184, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := ValuationDegreeRules.finite_place_sum_bound F
  choose valuation_det_le_of_span hcb using h_loc_16184
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → base_field) := (algebraMap E base_field).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image valuation_det_le_of_span ∪
    (Finset.univ.filter (fun weighted_polynomial_degree : Fin s × Fin s => weighted_polynomial_degree.1 ≠ weighted_polynomial_degree.2)).image (fun weighted_polynomial_degree => valuation_det_le_of_span weighted_polynomial_degree.1 - valuation_det_le_of_span weighted_polynomial_degree.2)
    with h_loc_21112
  have h_loc_24386 : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [h_loc_21112, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have h_loc_18082 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image valuation_det_le_of_span)
      ((Finset.univ.filter (fun weighted_polynomial_degree : Fin s × Fin s => weighted_polynomial_degree.1 ≠ weighted_polynomial_degree.2)).image
        (fun weighted_polynomial_degree => valuation_det_le_of_span weighted_polynomial_degree.1 - valuation_det_le_of_span weighted_polynomial_degree.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := valuation_det_le_of_span))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun weighted_polynomial_degree : Fin s × Fin s => weighted_polynomial_degree.1 ≠ weighted_polynomial_degree.2))
      (f := fun weighted_polynomial_degree => valuation_det_le_of_span weighted_polynomial_degree.1 - valuation_det_le_of_span weighted_polynomial_degree.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun weighted_polynomial_degree : Fin s × Fin s => weighted_polynomial_degree.1 ≠ weighted_polynomial_degree.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [h_loc_21112]; omega
    exact_mod_cast this
  have shear_error_le_max := ValuationDegreeRules.part
  have h_le_6442 : 0 ≤ ht b := (shear_error_le_max.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have h_le_8385 : ∀ i, Height.logHeight₁ (valuation_det_le_of_span i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := shear_error_le_max.2 E (Fin 1) (fun _ => valuation_det_le_of_span i) 0
    have h2 := (shear_error_le_max.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (valuation_det_le_of_span i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have h_le_5824 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have exc_100 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_loc_1940 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [h_loc_21112, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := h_le_8385 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (valuation_det_le_of_span i) (valuation_det_le_of_span j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := h_le_8385 i
      have := h_le_8385 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with h_loc_14994
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [h_loc_14994, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (h_loc_24386 c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with h_loc_18331
  have h_loc_13549 : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    number_field_absolute_value_condition_7.eq_limit_of_normalized_gap l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have h_finite_95 : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => h_loc_13549 w l₁ l₂ h₁ h₂))
  refine ⟨h_finite_95.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ h_finite_95.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g h_mem_530 h_loc_23712 using hS'
    set G : h_finite_95.toFinset → FinitePlace E := fun x => g x.1 x.2 with h_loc_7129
    have hginj : Set.InjOn G (h_finite_95.toFinset.attach : Set h_finite_95.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := h_loc_23712 x₂.1 x₂.2
      have lie_bracket_eq_zero_of_ne : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← lie_bracket_eq_zero_of_ne] at h₂
      exact h_loc_13549 _ _ _ (h_loc_23712 x₁.1 x₁.2) h₂
    have h_loc_14716 : ∀ w : FinitePlace E, 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have h_loc_14307 : ∀ x ∈ h_finite_95.toFinset.attach, sum_sq_norm_inner_matrix_mul_vec_eq x.1 ≤ d * sum_sq_norm_inner_matrix_mul_vec_eq (G x) := by
      intro ⟨l, hl⟩ _
      have hR := h_loc_23712 l hl
      show sum_sq_norm_inner_matrix_mul_vec_eq l ≤ d * sum_sq_norm_inner_matrix_mul_vec_eq (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← number_field_absolute_value_condition_7.valuation_aeval_lt_one_iff_mem_span]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← number_field_absolute_value_condition_7.valuation_aeval_lt_one_iff_mem_span]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc sum_sq_norm_inner_matrix_mul_vec_eq l ≤ finrank ℚ F * sum_sq_norm_inner_matrix_mul_vec_eq (g l hl) := number_field_absolute_value_condition_7.factorial_exp_bound_le_finrank_mul l (g l hl) _ hp hl' hw'
        _ ≤ d * sum_sq_norm_inner_matrix_mul_vec_eq (g l hl) := by
          have := h_loc_14716 (g l hl)
          gcongr
    have h_lt_1185 : ∑ w ∈ hW.toFinset, sum_sq_norm_inner_matrix_mul_vec_eq w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, sum_sq_norm_inner_matrix_mul_vec_eq w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [h_loc_14994] using hw
            calc sum_sq_norm_inner_matrix_mul_vec_eq w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := number_field_absolute_value_condition_7.factorial_exp_bound_le_log_sum w (h_loc_24386 c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := number_field_absolute_value_condition_7.sum_weighted_pos_log_le_degree_mul_height hW.toFinset (h_loc_24386 c hc)
            have h2 := number_field_absolute_value_condition_7.sum_weighted_pos_log_le_degree_mul_height hW.toFinset (inv_ne_zero (h_loc_24386 c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have h_le_3732 : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ h_finite_95.toFinset, sum_sq_norm_inner_matrix_mul_vec_eq l = ∑ x ∈ h_finite_95.toFinset.attach, sum_sq_norm_inner_matrix_mul_vec_eq x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ h_finite_95.toFinset.attach, d * sum_sq_norm_inner_matrix_mul_vec_eq (G x) := Finset.sum_le_sum h_loc_14307
      _ = ∑ w ∈ h_finite_95.toFinset.attach.image G, d * sum_sq_norm_inner_matrix_mul_vec_eq w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * sum_sq_norm_inner_matrix_mul_vec_eq w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * sum_sq_norm_inner_matrix_mul_vec_eq w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using h_mem_530 l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (h_loc_14716 w)
      _ = d * ∑ w ∈ hW.toFinset, sum_sq_norm_inner_matrix_mul_vec_eq w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := h_le_5824 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v wed_100
    obtain ⟨h_loc_13272, t, ht, hvt⟩ := wed_100
    have hp := P.prime l
    have hvp : v (P.p l : base_field) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : base_field) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (number_field_absolute_value_condition_7.finite_place_nonneg_2 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := ValuationDegreeRules.restrict E v h_loc_13272 ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := number_field_absolute_value_condition_7.rpow_lt_one_iff_of_pos_1 (number_field_absolute_value_condition_7.finite_place_nonneg_2 l (x : F)) ht
      have e2 := number_field_absolute_value_condition_7.rpow_lt_one_iff_of_pos_1 (number_field_absolute_value_condition_7.finite_place_nonneg_2 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have h_loc_7434 : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have bounded_field_representation_one : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact h_loc_7434 ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact bounded_field_representation_one _ (Finset.mem_union_left _ (Finset.mem_image_of_mem valuation_det_le_of_span (Finset.mem_univ i)))
    · have h := bounded_field_representation_one (valuation_det_le_of_span i - valuation_det_le_of_span j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (valuation_det_le_of_span i - valuation_det_le_of_span j) = up (valuation_det_le_of_span i) - up (valuation_det_le_of_span j) from map_sub _ _ _, hcb, hcb] at h

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
