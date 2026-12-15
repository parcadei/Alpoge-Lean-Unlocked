module

public import P.Core_M07917
public import P.AbsPairingSubLeDistMulDist_M98851
public import P.RadiusProductEstimate_M64875

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

def filtration_pair_bound (Y : Finset (Mri_100 𝔏)) (P : Finset (Mri_100 𝔏 × Mri_100 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, admissible_field_set y ∧ isi_100 y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ filtration_condition_1 p.2

def filtration_range_condition (Y : Finset (Mri_100 𝔏)) (r' κ : ℝ) (SmallRangeSequence : Set (Mri_100 𝔏)) : Prop :=
  ∀ z ∈ SmallRangeSequence, admissible_field_set z ∧ filtration_condition_1 z ∧ isi_100 z ≤ r' ∧ ∀ y ∈ Y, |matrix_family_bilinear_form y z| ≤ κ

namespace MetricApproximationData

structure UniformTestBounds (S : MetricApproximationData 𝔏 X) (SmallRangeSequence : Set (Mri_100 𝔏)) (Y : Finset (Mri_100 𝔏))
    (P : Finset (Mri_100 𝔏 × Mri_100 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  height_bound_of_local_bounds : ∀ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, ∀ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ ≤ e
  uniform_variation_le : ∀ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open ExtendedRiemannHypothesis_1.Sub_100.MetricApproximationData.MetricMonotonicity

variable (S : MetricApproximationData 𝔏 X)

variable {Y : Finset (Mri_100 𝔏)} {P : Finset (Mri_100 𝔏 × Mri_100 𝔏)} {SmallRangeSequence : Set (Mri_100 𝔏)} {r r' κ : ℝ}

theorem neg_le_weighted_lower_bound (hA : filtration_range_condition Y r' κ SmallRangeSequence) {n : X} (hn : n ∈ S.AnalyticParametrization) {y : Mri_100 𝔏} (hy : y ∈ Y)
    (hyc : admissible_field_set y) {z : Mri_100 𝔏} (hz : z ∈ SmallRangeSequence) : -κ ≤ S.local_exponent_sum_sub_correction n y (S.R n z) := by
  obtain ⟨bounded_integral_weighted_coeff, -, -, h_arg_14344⟩ := hA z hz
  have h1 := S.add_bilinear_le_transform n hn y z hyc bounded_integral_weighted_coeff
  have h2 := (abs_le.mp (h_arg_14344 y hy)).1
  simp only [local_exponent_sum_sub_correction]
  linarith

theorem weighted_lower_bound_ge_neg_twice (hL : filtration_pair_bound Y P r) (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.AnalyticParametrization) {μ : X} (hμ : μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2) {y : Mri_100 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.local_exponent_sum_sub_correction Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases small_range_cases S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [local_exponent_sum_sub_correction, sub_self]
    linarith
  · linarith [neg_le_weighted_lower_bound S hA hΛ hy hyc hz]
  · obtain ⟨bounded_integral_weighted_coeff, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ z bounded_integral_weighted_coeff a ha
    have h1 := neg_le_weighted_lower_bound S hA hΛ hy hyc hz
    have h2 := neg_le_weighted_lower_bound S hA hn1 hy hyc hw
    simp only [local_exponent_sum_sub_correction] at h1 h2 ⊢
    linarith

theorem reachable_distance_bound (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization)
    {μ : X} (hμ : μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases small_range_cases S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨bounded_integral_weighted_coeff, -, hzr, -⟩ := hA z hz
    rw [S.dist_transform_eq Λ hΛ z bounded_integral_weighted_coeff]
    linarith
  · obtain ⟨bounded_integral_weighted_coeff, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ z bounded_integral_weighted_coeff a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.dist_transform_eq _ hn1 w hwc, S.dist_transform_eq Λ hΛ z bounded_integral_weighted_coeff] at h
    linarith

theorem reachable_coordinate_variation (hL : filtration_pair_bound Y P r) (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization) {μ : X} (hμ : μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2) {p : Mri_100 𝔏 × Mri_100 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have h_loc_5708 : ∀ z ∈ SmallRangeSequence, admissible_field_set z ∧ filtration_condition_1 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.reachable_vertices_subset_chart h_loc_5708 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := abs_pairing_sub_le_dist_mul_dist S (S.maps_into_target μ hμB _ huc) (S.maps_into_target Λ hΛ _ huc) hyc
  have hd := (S.dist_le_dist μ hμB Λ hΛ _ huc).trans (reachable_distance_bound S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem residue_parameter_le_bilinear_bound (hL : filtration_pair_bound Y P r) (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.AnalyticParametrization) {p : Mri_100 𝔏 × Mri_100 𝔏} (hp : p ∈ P) {z : Mri_100 𝔏} (hz : z ∈ SmallRangeSequence) {e' : ℝ}
    (lie_bracket_eq_zero_of_ne : S.local_exponent_sum_sub_correction n p.2 (S.R n z) ≤ e') (h_arg_9131 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, valuation_polynomial_data⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨bounded_integral_weighted_coeff, hzb, hzr, h_arg_14344⟩ := hA z hz
  have hnz : S.R n z ∈ S.AnalyticParametrization := by
    obtain ⟨a, ha⟩ := hzb
    exact S.parametrization_closed n hn z bounded_integral_weighted_coeff a ha
  have h_loc_6260 : S.R n p.2 ∈ S.AnalyticParametrization := by
    obtain ⟨a, ha⟩ := valuation_polynomial_data
    exact S.parametrization_closed n hn _ huc a ha
  have hd := S.small_defect_step_bound hn huc bounded_integral_weighted_coeff valuation_polynomial_data hzb (h_arg_14344 _ hu) lie_bracket_eq_zero_of_ne h_arg_9131 hzr hr'
  have hl := abs_pairing_sub_le_dist_mul_dist S (S.maps_into_target _ hnz _ huc) (S.maps_into_target _ h_loc_6260 _ bounded_integral_weighted_coeff) hyc
  have h_mem_1178 := S.add_bilinear_le_transform _ h_loc_6260 p.1 z hyc bounded_integral_weighted_coeff
  have hip := (abs_le.mp (h_arg_14344 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem exists_reachable_approximation (hL : filtration_pair_bound Y P r) (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (h_le_3612 : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization)
    (hS1 : ∀ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, ∀ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2)
    {p : Mri_100 𝔏 × Mri_100 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have bounded_field_representation_one : ∀ z ∈ SmallRangeSequence, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := residue_parameter_le_bilinear_bound S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases small_range_cases S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [bounded_field_representation_one z hz]
  · obtain ⟨bounded_integral_weighted_coeff, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ z bounded_integral_weighted_coeff a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := neg_le_weighted_lower_bound S hA hΛ hu huc hz
    have hg : S.local_exponent_sum_sub_correction (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [local_exponent_sum_sub_correction] at h1 h2 ⊢
      linarith
    have h3 := residue_parameter_le_bilinear_bound S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [bounded_field_representation_one z hz]

def box_approximation_bound (Y : Finset (Mri_100 𝔏)) (P : Finset (Mri_100 𝔏 × Mri_100 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem box_approximation_upper_bound (hL : filtration_pair_bound Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.AnalyticParametrization) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    box_approximation_bound S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, nonvanishing_on_closed_ball_of_preconnected⟩ := hL.1 _ hu
          have hl := abs_pairing_sub_le_dist_mul_dist S (S.maps_into_target n hn _ huc) (S.parametrization_subset hn) hyc
          rw [S.dist_transform_eq n hn _ huc] at hl
          have hm := mul_le_mul hyr nonvanishing_on_closed_ball_of_preconnected (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have admissible_forms_criterion := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [box_approximation_bound]
  linarith

theorem box_approximation_lower_bound (hL : filtration_pair_bound Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.AnalyticParametrization) (analytic_polynomial_condition_of_special_linear : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ box_approximation_bound S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero analytic_polynomial_condition_of_special_linear
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, nonvanishing_on_closed_ball_of_preconnected⟩ := hL.1 _ hu
    have hl := abs_pairing_sub_le_dist_mul_dist S (S.maps_into_target o ho _ huc) (S.parametrization_subset ho) hyc
    rw [S.dist_transform_eq o ho _ huc, analytic_polynomial_condition_of_special_linear _ hy] at hl
    have hm := mul_le_mul hyr nonvanishing_on_closed_ball_of_preconnected (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [box_approximation_bound]
  rw [h1, mul_zero, zero_add]
  linarith

theorem small_parameter_error_bound (hL : filtration_pair_bound Y P r) (hA : filtration_range_condition Y r' κ SmallRangeSequence) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (h_le_3612 : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization) (hns : ¬ S.UniformTestBounds SmallRangeSequence Y P e ε Λ) :
    ∃ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, box_approximation_bound S Y P a Λ + ε / 2 ≤ box_approximation_bound S Y P a μ := by
  have hdiff : ∀ μ, box_approximation_bound S Y P a μ - box_approximation_bound S Y P a Λ =
      a * ∑ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [box_approximation_bound, local_exponent_sum_sub_correction, Finset.sum_sub_distrib]
    ring
  have h_le_1864 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have h_le_7065 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, ∀ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have hei_109 := fun p (hp : p ∈ P) => exists_reachable_approximation S hL hA hr hr' hκ he h_le_3612 hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have hle_103 : 2 * c ≤ 2 * N * c := by nlinarith
    have h_loc_15676 : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := hei_109 p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := hei_109 p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have h_loc_2516 : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ :=
      Finset.sum_le_sum fun y hy => weighted_lower_bound_ge_neg_twice S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at h_loc_2516
    have h_le_4758 := mul_le_mul_of_nonneg_left h_loc_2516 ha
    have h_loc_17806 := mul_le_mul_of_nonneg_left h_le_1864 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, frame_residual, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.local_exponent_sum_sub_correction Λ y μ + 2 * κ)
      (fun y hy => by have := weighted_lower_bound_ge_neg_twice S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (reachable_coordinate_variation S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have h_le_7967 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.local_exponent_sum_sub_correction Λ y μ := by linarith
    have h_le_4758 := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem filtration_pair_card_bound (S : MetricApproximationData 𝔏 X) (o : X) (Y : Finset (Mri_100 𝔏)) (P : Finset (Mri_100 𝔏 × Mri_100 𝔏))
    (SmallRangeSequence : Set (Mri_100 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.AnalyticParametrization) (hL : filtration_pair_bound Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : filtration_range_condition Y r' κ SmallRangeSequence) (hH : ∀ n ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (analytic_polynomial_condition_of_special_linear : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (h_ne_zero_173 : 0 ≤ H)
    (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (he : 0 < e) (h_le_6597 : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * K), S.UniformTestBounds SmallRangeSequence Y P e ε Λ := by
  obtain ⟨h_le_3612, h1, h2, h_loc_15676⟩ := RealPower.radius_product_estimate hN hr hr' h_ne_zero_173 hε congruent_one_pow he h_le_6597 hκ hK1 hK2
  have h_loc_5708 : ∀ z ∈ SmallRangeSequence, admissible_field_set z ∧ filtration_condition_1 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have exists_residue_derivation_bounds : ∀ k ≤ K, (∃ Λ ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * K), S.UniformTestBounds SmallRangeSequence Y P e ε Λ) ∨
      ∃ Λ ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * k), Choice.box_approximation_bound S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.box_approximation_bound S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ
        · exact Or.inl ⟨Λ, MetricMonotonicity.reachable_vertex_lift_mono S SmallRangeSequence o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, h_arg_5130⟩ := Choice.small_parameter_error_bound S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 h_le_3612 h1 h2 (S.reachable_vertices_subset_chart h_loc_5708 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := MetricMonotonicity.reachable_add_steps S SmallRangeSequence hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases exists_residue_derivation_bounds K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have height_linear_forms_le := Choice.box_approximation_upper_bound S hL hY hP h_ne_zero_173 ha0 hr0 (S.reachable_vertices_subset_chart h_loc_5708 ho _ hΛ) (hH Λ hΛ)
    have hei_109 := Choice.box_approximation_lower_bound S hL (a := 8 * N * r * r' / e) hP hr0 ho analytic_polynomial_condition_of_special_linear
    linarith

theorem exists_common_denominator_finset : ∃ C : ℝ, 0 < C ∧
    ∀ (S : MetricApproximationData 𝔏 X) (o : X) (Y : Finset (Mri_100 𝔏)) (P : Finset (Mri_100 𝔏 × Mri_100 𝔏))
      (SmallRangeSequence : Set (Mri_100 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.AnalyticParametrization →
      filtration_pair_bound Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → filtration_range_condition Y r' κ SmallRangeSequence →
      (∀ n ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.reachable_vertex_lift SmallRangeSequence o (2 * K), S.UniformTestBounds SmallRangeSequence Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P SmallRangeSequence N r r' H ε e κ K ho hL hY hP hA hH analytic_polynomial_condition_of_special_linear hN hr hr' h_ne_zero_173 hε congruent_one_pow he
    h_le_6597 hκ hK1 hK2 => filtration_pair_card_bound S o Y P SmallRangeSequence N r r' H ε e κ K ho hL hY hP hA hH analytic_polynomial_condition_of_special_linear hN hr hr' h_ne_zero_173
    hε congruent_one_pow he h_le_6597 hκ hK1 hK2⟩


end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100

