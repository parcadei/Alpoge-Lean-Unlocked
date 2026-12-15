module

public import P.UniformTestBounds_M52265

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricApproximationData

variable (S : MetricApproximationData 𝔏 X) {SmallRangeSequence : Set (Mri_100 𝔏)} {Y : Finset (Mri_100 𝔏)} {P : Finset (Mri_100 𝔏 × Mri_100 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem admissible_field_set_add {y z : Mri_100 𝔏} (hy : admissible_field_set y) (hz : admissible_field_set z) : admissible_field_set (y ⊞₂ z) := by
  unfold admissible_field_set at *
  rw [Mri_100.filtration_sum_projection, hy, hz, add_zero]

theorem zero_admissible_1 : admissible_field_set (0 : Mri_100 𝔏) := by
  unfold admissible_field_set
  have h : (0 : Mri_100 𝔏) = (0 : ℝ≥0) • (0 : Mri_100 𝔏) := (MetricCone.nnreal_zero_smul _).symm
  rw [h, Mri_100.residue_weight_eq_succ, NNReal.coe_zero, zero_mul]

theorem dist_zero_eq_filtration_norm (y : Mri_100 𝔏) : dist 0 y = isi_100 y := by
  have h := MetricCone.dist_add_right_1 (0 : Mri_100 𝔏) y
  rwa [MetricCone.zero_box_add_1] at h

theorem local_size_add_le (y z : Mri_100 𝔏) : isi_100 (y ⊞₂ z) ≤ isi_100 y + isi_100 z := by
  calc isi_100 (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (dist_zero_eq_filtration_norm _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = isi_100 y + isi_100 z := by rw [dist_zero_eq_filtration_norm, MetricCone.dist_add_right_1]

theorem abs_pairing_sub_le_dist_mul_dist {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Mri_100 𝔏} (hy : admissible_field_set y) :
    |S.b y m - S.b y m'| ≤ isi_100 y * dist m m' := by
  have h := S.abs_sub_le_mul_dist m hm m' hm' y 0 hy zero_admissible_1
  rwa [S.eq_zero_of_derivation_relation m hm, S.eq_zero_of_derivation_relation m' hm', sub_zero, sub_zero, dist_comm,
    dist_zero_eq_filtration_norm] at h

theorem mem_reachable_vertex_lift {z : Mri_100 𝔏} (hz : z ∈ SmallRangeSequence) : S.R Λ z ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem double_step_mem_reachable {w z : Mri_100 𝔏} (hw : w ∈ SmallRangeSequence) (hz : z ∈ SmallRangeSequence) :
    S.R (S.R Λ w) z ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem UniformTestBounds.translated_step_distance_le (hΛ : Λ ∈ S.AnalyticParametrization) (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r)
    (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {A : ℝ≥0} {y u w : Mri_100 𝔏} (hp : (y, A • u) ∈ P)
    (h_loc_2200 : A • w ∈ SmallRangeSequence) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have h_mem_359 : A • u ∈ Y := (hL.2 _ hp).2.1
  have h_loc_17009 : admissible_field_set (A • u) := (hL.1 _ h_mem_359).1
  obtain ⟨h_arg_7214, h_arg_790, -, hip⟩ := valuation_test_element _ h_loc_2200
  have h1 : S.local_exponent_sum_sub_correction Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.height_bound_of_local_bounds _ (S.mem_reachable_vertex_lift h_loc_2200) _ h_mem_359
  have h2 := hip _ h_mem_359
  have h3 := neg_abs_le (matrix_family_bilinear_form (A • u) (A • w))
  have hd : S.local_derivation_defect Λ (A • u) (A • w) ≤ e + κ := by
    unfold local_derivation_defect
    linarith
  have h4 := S.dist_sq_le_twice_derivation_defect hΛ h_loc_17009 h_arg_7214 h_arg_790
  rw [MetricCone.smul_metric_cone_box]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem UniformTestBounds.ana_100 (hΛ : Λ ∈ S.AnalyticParametrization) (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r)
    (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {y z : Mri_100 𝔏} (hy : y ∈ Y) (hz : admissible_field_set z) (hzb : filtration_condition_1 z)
    {t : ℝ≥0} (ht : 0 < t) (h_loc_7232 : t • z ∈ SmallRangeSequence) {m : X} (hm : m ∈ S.Z) :
    S.local_exponent_sum_sub_correction Λ y m + S.local_exponent_sum_sub_correction Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.local_exponent_sum_sub_correction Λ (y ⊞₂ z) m := by
  have hyc : admissible_field_set y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := valuation_test_element _ h_loc_7232
  have h := S.weighted_defect_lower_bound hΛ hyc hz hzb hm ht
  have hg : S.local_exponent_sum_sub_correction Λ y (S.R Λ (t • z)) ≤ e := hst.height_bound_of_local_bounds _ (S.mem_reachable_vertex_lift h_loc_7232) y hy
  have hi := neg_abs_le (matrix_family_bilinear_form y (t • z))
  have norm_inv_two_mul_i_le_one := hip y hy
  have h_loc_20176 : S.local_derivation_defect Λ y (t • z) ≤ e + κ := by
    unfold local_derivation_defect
    linarith
  linarith

theorem UniformTestBounds.uniform_test_estimate (hΛ : Λ ∈ S.AnalyticParametrization) (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r)
    (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {A : ℝ≥0} {y u w : Mri_100 𝔏} (hp : (y, A • u) ∈ P) (hu : admissible_field_set u)
    (hw : admissible_field_set w) (h_loc_2200 : A • w ∈ SmallRangeSequence) (hκ : 0 ≤ κ) :
    |S.local_exponent_sum_sub_correction Λ y (S.R Λ (A • (u ⊞₂ w))) - S.local_exponent_sum_sub_correction Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have h_loc_7960 : y ∈ Y := (hL.2 _ hp).1
  have h_mem_359 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_loc_7960
  have h_loc_17009 : admissible_field_set (A • u) := (hL.1 _ h_mem_359).1
  obtain ⟨h_arg_7214, ⟨a, ha⟩, -, -⟩ := valuation_test_element _ h_loc_2200
  have hμ : S.R Λ (A • w) ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ _ h_arg_7214 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.maps_into_target Λ hΛ _ (admissible_field_set_smul (admissible_field_set_add hu hw) A)
  have h_ne_zero_69 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.maps_into_target _ hμ _ h_loc_17009
  have hd := hst.translated_step_distance_le S hΛ hL valuation_test_element hp h_loc_2200
  have hlip := S.abs_pairing_sub_le_dist_mul_dist hn h_ne_zero_69 hyc
  have hr : 0 ≤ r := (MetricCone.matrix_norm_nonneg _).trans hyr
  have hm : isi_100 y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.uniform_variation_le _ (S.mem_reachable_vertex_lift h_loc_2200) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold local_exponent_sum_sub_correction
  rw [abs_le]
  constructor <;> linarith

theorem UniformTestBounds.fg_adjoin_and_is_transcendence_basis (hΛ : Λ ∈ S.AnalyticParametrization) (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r)
    (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {A : ℝ≥0} {ρ : ℝ} {y u z w : Mri_100 𝔏} (hp : (y, A • u) ∈ P)
    (hu : admissible_field_set u) (hz : admissible_field_set z) (hzb : filtration_condition_1 z) (hzρ : isi_100 z ≤ ρ) (hw : admissible_field_set w)
    (h_lt_517 : isi_100 w ≤ ρ) (h_loc_2200 : A • w ∈ SmallRangeSequence) {t : ℝ≥0} (ht : 0 < t) (h_loc_7232 : t • z ∈ SmallRangeSequence)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.local_exponent_sum_sub_correction Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.local_exponent_sum_sub_correction Λ y (S.R Λ (A • u)) + S.local_exponent_sum_sub_correction Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have h_loc_7960 : y ∈ Y := (hL.2 _ hp).1
  have h_mem_359 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : filtration_condition_1 (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ h_loc_7960
  obtain ⟨h_loc_17009, h_arg_7183⟩ := hL.1 _ h_mem_359
  obtain ⟨h_arg_7214, ⟨a, ha⟩, -, h_loc_1759⟩ := valuation_test_element _ h_loc_2200
  obtain ⟨h_arg_1499, ⟨c, hc⟩, h_arg_11327, h_arg_9896⟩ := valuation_test_element _ h_loc_7232
  have hμ : S.R Λ (A • w) ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ _ h_arg_7214 a ha
  have h_loc_20888 : S.R (S.R Λ (A • w)) (A • u) ∈ S.AnalyticParametrization := S.parametrization_closed _ hμ _ h_loc_17009 a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.AnalyticParametrization := S.parametrization_closed _ hμ _ h_arg_1499 c hc
  have h_mem_2220 : Λ ∈ S.Z := S.parametrization_subset hΛ
  have h_mem_34 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.parametrization_subset h_loc_20888
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.maps_into_target Λ hΛ _ (admissible_field_set_smul (admissible_field_set_add hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.maps_into_target _ hμ₂ _ h_loc_17009
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.maps_into_target _ h_loc_20888 _ h_arg_1499
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.uniform_variation_le _ (S.mem_reachable_vertex_lift h_loc_2200) _ hp)
  have hr : 0 ≤ r := (MetricCone.matrix_norm_nonneg _).trans hyr
  have hr' : 0 ≤ r' := (MetricCone.matrix_norm_nonneg _).trans h_arg_11327
  have hρ : 0 ≤ ρ := (MetricCone.matrix_norm_nonneg _).trans hzρ
  have h1 := S.weighted_defect_lower_bound h_loc_20888 hyc hz hzb h_mem_2220 ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = isi_100 (A • u) + A * isi_100 w := by
          rw [S.dist_transform_eq _ hμ _ h_loc_17009, S.dist_transform_eq Λ hΛ _ h_arg_7214, MetricCone.gauss_valuation_smul A w]
      _ ≤ r + A * ρ := add_le_add h_arg_7183 (mul_le_mul_of_nonneg_left h_lt_517 A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have h_le_2658 : S.local_exponent_sum_sub_correction (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.local_exponent_sum_sub_correction Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.height_bound_of_local_bounds _ (S.double_step_mem_reachable h_loc_2200 h_loc_7232) _ h_mem_359
    have g2 := S.add_bilinear_le_transform Λ hΛ (A • u) (A • w) h_loc_17009 h_arg_7214
    have lift_compatibility_of_intertwining := h_loc_1759 _ h_mem_359
    have level_subgroup_of_matrix_and_polynomial := neg_abs_le (matrix_family_bilinear_form (A • u) (A • w))
    unfold local_exponent_sum_sub_correction at g1 ⊢
    linarith
  have hlo_119 := S.small_defect_step_bound hμ h_loc_17009 h_arg_1499 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (h_arg_9896 _ h_mem_359) h_le_2658 (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at hlo_119
  have h_loc_20176 : S.local_derivation_defect (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.abs_pairing_sub_le_dist_mul_dist hq₂ hq₁ hyc)
    have exists_square_decomposition_of_quartic : isi_100 y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc isi_100 y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr hlo_119 dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have exi_119 : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.uniform_variation_le _ (S.double_step_mem_reachable h_loc_2200 h_loc_7232) _ hp
    have exists_affine_fourth_power_repr : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.uniform_variation_le _ (S.mem_reachable_vertex_lift h_loc_2200) _ hp
    have count_le_succ_height_mul_pi := neg_abs_le (matrix_family_bilinear_form y (t • z))
    have height_succ_le_pow_two := h_arg_9896 _ h_loc_7960
    have h_lt_204 := abs_le.mp exi_119
    have h_loc_15464 := abs_le.mp exists_affine_fourth_power_repr
    unfold local_derivation_defect local_exponent_sum_sub_correction
    linarith
  have hd := hst.translated_step_distance_le S hΛ hL valuation_test_element hp h_loc_2200
  have m1 := abs_le.mp (S.abs_pairing_sub_le_dist_mul_dist hn h_mem_34 (admissible_field_set_add hyc hz))
  have dot_product_singleton_words := abs_le.mp (S.abs_pairing_sub_le_dist_mul_dist hn h_mem_34 hz)
  have ad_cube_apply_eq_ad_apply : isi_100 (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((local_size_add_le y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have number_field_polynomial_data_2 : isi_100 z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have core_condition_22 : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have exists_affine_fourth_power_repr : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.uniform_variation_le _ (S.mem_reachable_vertex_lift h_loc_2200) _ hp
  have h_loc_15464 := abs_le.mp exists_affine_fourth_power_repr
  unfold local_exponent_sum_sub_correction at h1 ⊢
  linarith

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100
