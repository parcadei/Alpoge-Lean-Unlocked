module
public import P.Value_M15303

public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin

private def complex_radius_index (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def angular_weight (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (complex_radius_index R z - R) / 2

private def selected_weight_index (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (complex_radius_index R z, ⌊z.re / angular_weight R θ z + 6 / θ⌋₊, ⌊z.im / angular_weight R θ z + 6 / θ⌋₊)

private lemma complex_radial_bounds {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (complex_radius_index R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (complex_radius_index R z - R) ∧
      complex_radius_index R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (complex_radius_index R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < complex_radius_index R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (complex_radius_index R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (complex_radius_index R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (complex_radius_index R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (complex_radius_index R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (complex_radius_index R z - R) := mul_comm _ _

private lemma normalized_coordinate_bounds {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma abs_sub_lt_one_of_floor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have evr_100 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have blm_100 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_sub_lt_of_floor_eq_2 {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := abs_sub_lt_one_of_floor_eq hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma normalized_imaginary_bounds {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / angular_weight R θ z + 6 / θ ∧ z.re / angular_weight R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / angular_weight R θ z + 6 / θ ∧ z.im / angular_weight R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := complex_radial_bounds hz hR
  have hE := Real.exp_pos (complex_radius_index R z - R)
  exact ⟨normalized_coordinate_bounds hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    normalized_coordinate_bounds hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma norm_sub_le_of_same_weight_index {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (h_mem_1236 : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (h_loc_11357 : |Real.log ‖w‖| ≤ R) (h : selected_weight_index R θ z = selected_weight_index R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [selected_weight_index, Prod.mk.injEq] at h
  obtain ⟨hj, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := h
  have h_le_8100 : angular_weight R θ w = angular_weight R θ z := by simp only [angular_weight, hj]
  rw [h_le_8100] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  obtain ⟨⟨coordinate_height_bound_one, -⟩, hz2, -⟩ := normalized_imaginary_bounds (R := R) hθ hz h_mem_1236
  obtain ⟨⟨hw1, -⟩, exists_norm_reduction, -⟩ := normalized_imaginary_bounds (R := R) hθ hw h_loc_11357
  rw [h_le_8100] at hw1 exists_norm_reduction
  have hE := Real.exp_pos (complex_radius_index R z - R)
  have hs : 0 < angular_weight R θ z := by unfold angular_weight; positivity
  have has_deriv_at_re_mul_comp := abs_sub_lt_of_floor_eq_2 hs coordinate_height_bound_one hw1 twisted_real_part_cosine_bound
  have dim := abs_sub_lt_of_floor_eq_2 hs hz2 exists_norm_reduction has_fderiv_at_im_of_has_deriv_at
  have hei_109 := (complex_radial_bounds hz h_mem_1236).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * angular_weight R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (complex_radius_index R z - R) := by unfold angular_weight; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem eli_100 : CoreHypotheses := by
  intro α T f R θ M hR hθ h_le_5931 hT hM
  classical
  have h_loc_2541 : T.image (fun a => selected_weight_index R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨eva_108, exh_100⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := normalized_imaginary_bounds (R := R) hθ eva_108 exh_100
    simp only [selected_weight_index, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(complex_radial_bounds eva_108 exh_100).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => selected_weight_index R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨h_loc_10277, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨h_loc_2699, hbc⟩ := Finset.mem_filter.mp hb
          exact norm_sub_le_of_same_weight_index hθ (hT a h_loc_10277).1 (hT a h_loc_10277).2 (hT b h_loc_2699).1 (hT b h_loc_2699).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card h_loc_2541).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end Corollaries_1.PolynomialAdjoin
