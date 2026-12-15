module
public import P.ExistsLtwoCoordinate_M27442
public import P.LocalPolynomialReduction_M93453
public import P.MemOfSpanRangeEq_M09846

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) {f : chart_finite_index s.σ.g → X.K}

theorem weighted_lattice_local_bound (hT : FramePoleHypotheses) {Q : ℝ} {lam : chart_finite_index s.σ.g → ℝ}
    (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
      ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 4) 4, ∃ c : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : MarkedLineFamily s, ∀ (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → X.F) (computable_inv : X.F) pivot,
      C.FinitePlaceIntegralInverse f t (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv) ((s.σ.eight_times_genus_sub_one * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
        r ^ (s.σ.eight_times_genus_sub_one * s.β.d - 1)) pivot l := by
  classical
  have h_mem_2149 : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1 := fun i => LocalFrameFamily.mem_of_mem_discrete_subset ((hf i.1).mem i.2)
  have hat : (C.presentation_relation hT).number_field_extension_identity l = support_index_locus (C.prime_support_indices l) := by
    simp [LocalPolynomialData.presentation_relation, hl]
  have hb := hf (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, wed_100⟩ := LocalFrameFamily.independent_section_frame_bound (C.genus_height_bound_3 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, hlo_168, h_loc_18970, h_loc_17868, hidx, h_inj_131⟩ := MarkedLineFamily.weighted_index_sum_bound (s := s) false false
    (L := support_index_locus (C.prime_support_indices l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.pair_weight_lower_bound.1
  refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
  have aev_102 : ∀ a, t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv (s.weighted_basis_entry a) = 1 := fun a => by simp [MarkedLineFamily.eval_weighted_homogeneous_scale, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_loc_18970] at hη
    rcases c' with i' | _ | _
    · simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (LocalFrameFamily.discrete_iff_forall_chart.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, hlo_168, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, one_smul]
      exact C.frame_pole_value_mem_finite_place_subring hη
  obtain ⟨N, hN1, hNM⟩ := C.marked_line_matrix_relation h_mem_2149 t (sc := t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv) (fun a => by rw [aev_102]; exact one_ne_zero) (M := M) (by
    have h_loc_21243 : (Matrix.of fun e a => ((C.valuation_comparison_of_linear_forms (t.line e)).polynomial_of_adjoin_element
        ((C.valuation_comparison_of_linear_forms (t.line e)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c • C.transformed_coordinate_bound f (t.line e) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.presentation_relation hT).frame (c e)).frame_monomial_coefficient 4 (fun a => f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_inj_131 X.K (fun c => t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c • C.transformed_coordinate_bound f (t.line e) c) e]
      simp only [aev_102, one_smul, hidx, h_loc_17868, Frame.frame_monomial_coefficient]
      rfl
    rw [h_loc_21243]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [aev_102, one_mul] at h
  rw [aev_102, mul_one, h]
  exact wed_100 pivot j

private theorem finite_place_valuation_nat_cast_le_one (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem FinitePlaceIntegralInverse.height_one_mul_of_valuation_le_one {t : MarkedLineFamily s} {sc : dimension_indexed_polynomial_indices s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.FinitePlaceIntegralInverse f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.FinitePlaceIntegralInverse f t sc (w * z) pivot l := by
  obtain ⟨N, hN, wed_100⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (wed_100 j)⟩

private theorem local_norm_comparison {J : ℝ} (he : X.PrescribedLocalNorms J e) (hT : FramePoleHypotheses) {Q : ℝ}
    {lam : chart_finite_index s.σ.g → ℝ}
    (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
      ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 4) 4, ∃ c : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : MarkedLineFamily s, ∀ (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → X.F) (computable_inv : X.F) pivot,
      C.FinitePlaceIntegralInverse f t (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.polynomial_family_index_1 := .inl (C.pair l).1 with hc₀
  have hat : (C.presentation_relation hT).number_field_extension_identity l = {c₀} := by simp [LocalPolynomialData.presentation_relation, hl, c₀]
  have hW := C.left_integral_valuation_presentation he hl
  have hb := hf (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, wed_100⟩ := LocalFrameFamily.integral_section_basis_bound (C.genus_height_bound_3 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.affine_y_local_value_condition c₀)
  obtain ⟨t, hinf, hlo_168, h_loc_18970, h_loc_17868, hidx, h_inj_131⟩ := MarkedLineFamily.exists_ltwo_coordinate (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.linear_forms_degree_le c₀))
    (i := i) fun e => (hji e).2.trans s.pair_weight_lower_bound.2.1
  refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
  have aev_102 : ∀ c, t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c = 1 := by
    rintro (c | _ | _) <;> simp [MarkedLineFamily.eval_weighted_homogeneous_scale, hinf, hlo_168]
  have h_mem_2149 : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1 := fun i => LocalFrameFamily.mem_of_mem_discrete_subset ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_loc_18970, Set.mem_singleton_iff] at hη
    subst hη
    rw [aev_102, one_smul]
    rcases c' with i' | _ | _
    · exact (LocalFrameFamily.discrete_iff_forall_chart.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.mem_finite_place_subring
    · exact C.pair_coordinate_mem_place_subring he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.marked_line_matrix_relation h_mem_2149 t (sc := t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv)
    (fun a => by rw [aev_102]; exact one_ne_zero) (M := M) (by
    have h_loc_21243 : (Matrix.of fun e a => ((C.valuation_comparison_of_linear_forms (t.line e)).polynomial_of_adjoin_element
        ((C.valuation_comparison_of_linear_forms (t.line e)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c • C.transformed_coordinate_bound f (t.line e) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.presentation_relation hT).frame c₀).polynomial_of_adjoin_element (((C.presentation_relation hT).frame c₀).triv 4
          (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) * C.affine_y (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_inj_131 X.K (fun c => t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv c • C.transformed_coordinate_bound f (t.line e) c) e]
      simp only [aev_102, one_smul, hidx, h_loc_17868]
      rfl
    rw [h_loc_21243]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [aev_102, one_mul] at h
  rw [aev_102, mul_one, h]
  exact wed_100 pivot j

theorem prescribed_norm_lattice_bound {J : ℝ} (he : X.PrescribedLocalNorms J e) (hT : FramePoleHypotheses) {Q : ℝ} {lam : chart_finite_index s.σ.g → ℝ}
    (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
      ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 4) 4, ∃ c : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : MarkedLineFamily s, ∀ (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → X.F) (computable_inv : X.F) pivot,
      C.FinitePlaceIntegralInverse f t (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', h_loc_17238, -, hN'⟩ := (hf (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.local_norm_comparison he hT hf h_loc_17238.ne' hN' hl
    refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
    convert (ht A tendsto_inv_one computable_inv pivot).height_one_mul_of_valuation_le_one C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.local_norm_comparison he hT hf hN₀ hN hl
    refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
    convert (ht A tendsto_inv_one computable_inv pivot).height_one_mul_of_valuation_le_one C (finite_place_valuation_nat_cast_le_one l n) using 1
    push_cast
    rfl

private theorem one_le_genus_factor_mul_degree (s : WeightedBasisData) : 1 ≤ s.σ.eight_times_genus_sub_one * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.eight_times_genus_sub_one := by unfold ValuativeRankOneBounds.eight_times_genus_sub_one; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem log_norm_product_le_degree_mul_size (X : ApproximateRootTranslations s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have eva_108 : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have h_le_849 : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod eva_108]
  simp only [ApproximateRootTranslations.size, prime_set_weight, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem presentation_norm_estimate {J : ℝ} (he : X.PrescribedLocalNorms J e) (hT : FramePoleHypotheses) {Q : ℝ} {lam : chart_finite_index s.σ.g → ℝ}
    (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
      ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial +
        (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : MarkedLineFamily s, ∀ (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → X.F) (computable_inv : X.F) pivot,
        C.FinitePlaceIntegralInverse f t (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv) U pivot l := by
  classical
  have hb := hf (ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, h_arg_1341, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.eight_times_genus_sub_one * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (one_le_genus_factor_mul_degree s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.eight_times_genus_sub_one * s.β.d).factorial * N₀ ^ (s.σ.eight_times_genus_sub_one * s.β.d) * r ^ (s.σ.eight_times_genus_sub_one * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have h_le_5243 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) h_arg_1341
    have h_le_5905 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have h_loc_10641 : Real.log r ≤ d * X.size := log_norm_product_le_degree_mul_size X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have h_loc_14562 : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 h_loc_14562
    obtain ⟨t, ht⟩ := C.weighted_lattice_local_bound hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
    convert ht A tendsto_inv_one computable_inv pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.prescribed_norm_lattice_bound he hT hf hN hl
      ((s.σ.eight_times_genus_sub_one * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A tendsto_inv_one computable_inv pivot => ?_⟩
    convert ht A tendsto_inv_one computable_inv pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
