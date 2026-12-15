import P.ContainsSpecialLinear_M35730

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100

open Set Filter Topology Metric
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

namespace analytic_differentiation

theorem norm_comparable_to_pow_near_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (eva_108 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (eva_108.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz coordinate_height_bound_one hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem coordinate_derivative_of_simple_root {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht exc_101 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at exc_101 ⊢
    rintro rfl
    exact exc_101 (zero_pow hN.ne')

theorem rpow_add_div_cancel {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem rpow_sub_div_mul_sq {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem ideal_height_bound_of_extension {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y m768693 sp : ℂ → ℂ} (commuting_matrix_polynomial_relation : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * m768693 s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖m768693 s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine coordinate_derivative_of_simple_root hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr h_ne_zero_1215
  rw [norm_pow, rpow_add_div_cancel hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖m768693 s‖) ^ k := by gcongr
    _ = ‖(sp s * m768693 s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, commuting_matrix_polynomial_relation s h_ne_zero_1215]; ring
    _ ≤ B := hs

end analytic_differentiation

theorem analytic_differentiation : analytic_map_regularity_condition := by
  intro hE h_loc_5647 g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, com_102, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have h_loc_11211 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have analytic_geometry : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have h_loc_19040 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have h_loc_17480 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).OrderedFamilyIso (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : ConePolynomialSystem.pair_decomposition_family_condition fun s => (M' s).toFixedPairDecomposition :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(com_102 s hs).1, (com_102 s hs).2.1⟩⟩
  have finite_set_condition_7 := fun j w => hE.number_field_polynomial_condition_220 g (fun s => (M (s ^ N)).toFixedPairDecomposition)
    (fun s => (M' s).toFixedPairDecomposition) μ j w hg hdisc (by
      filter_upwards [h_loc_19040] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (h_loc_17480 s hs.1 hs.2).1⟩
      simp only [analytic_geometry]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := finite_set_condition_7 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := analytic_differentiation.norm_comparable_to_pow_near_zero han (by
    obtain ⟨B, hB⟩ := (finite_set_condition_7 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [analytic_geometry] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have h_loc_23193 := fun i j => h_loc_5647 g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff com_102 (by
      filter_upwards [h_loc_19040] with s hs
      refine ⟨?_, Φ s, h_loc_17480 s hs.1 hs.2⟩
      simp only [analytic_geometry]; exact (hC _).1)
  have h_loc_8800 : ∀ s, row_100 (M' s).toFixedPairDecomposition (M (s ^ N)).toFixedPairDecomposition =
      row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition := by
    intro s; simp only [row_100, localized_indicator_weight_sub_eq, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, localized_indicator_weight_sub_eq (M (s ^ N)).toFixedPairDecomposition a = ∑ a, localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition a := by
    intro s; simp only [localized_indicator_weight_sub_eq, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).eval2_pderiv_sum_smul_map (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := finite_set_condition_7 j w'
        have hw' : (sta_100.weighted_norm_mul_le (Sum.inl (j, (w' : ℤ)) : sta_100 n)).toNat = w' := by
          simp [sta_100.weighted_norm_mul_le]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine analytic_differentiation.ideal_height_bound_of_extension hN ha (y := fun t => (M t).eval2_pderiv_sum_smul_map (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_loc_11211 ?_ hmi
        filter_upwards [hB] with s hs
        simp only [analytic_geometry] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := h_loc_23193 i j
      have hw' : (sta_100.weighted_norm_mul_le (Sum.inr (i, j) : sta_100 n)).toNat = j := by
        simp [sta_100.weighted_norm_mul_le]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine analytic_differentiation.ideal_height_bound_of_extension hN ha (y := fun t => (M t).eval2_pderiv_sum_smul_map (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_loc_11211 ?_ hmi
      filter_upwards [hB] with s hs
      simp only [analytic_geometry] at hs
      exact hs
  · obtain ⟨c, hc, h_mem_1800⟩ := hE.analytic_differential_condition_90 g (fun s => (M' s).toFixedPairDecomposition) hg hdisc
    refine ⟨c / b ^ 2, by positivity, analytic_differentiation.coordinate_derivative_of_simple_root hN ?_⟩
    obtain ⟨-, B, hB⟩ := finite_set_condition_7 0 0
    filter_upwards [hB, h_loc_19040, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_mem_1800]
      with s hs hs' hab' h_le_7681 H hH
    simp only [analytic_geometry] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := h_loc_17480 s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_le_7456⟩ := (hE.regularity_condition_1 g (M' s).toFixedPairDecomposition (com_102 s hsr).2.1 hint').1
    have heq := (hE.regularity_condition_1 g (M (s ^ N)).toFixedPairDecomposition hf.1 (hC _).2).2 (M' s).toFixedPairDecomposition (μ s) (Φ s)
      H H' hf.2.1 (com_102 s hsr).2.1 hiS.1 hH h_le_7456
    rw [h_loc_8800, hpos, h_loc_11211 s hs'.1] at heq
    have hc' := h_le_7681 H' h_le_7456
    have h_lt_203 : 0 < ‖row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition‖ := norm_pos_iff.mpr hs.1
    have key := analytic_differentiation.rpow_sub_div_mul_sq hq hN (∑ a, localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition a)
    set m768693 := ‖row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_le_1959 : m768693 ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_203 2)
    calc c / b ^ 2 * X * m768693 ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * m768693 ^ 2 := heq.symm

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
