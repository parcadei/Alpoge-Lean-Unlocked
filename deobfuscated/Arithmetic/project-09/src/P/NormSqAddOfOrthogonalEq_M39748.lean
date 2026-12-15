module

public import P.DisjointAverageNormDistBounds_M28661
import P.DistAddRight_M67763

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
open MetricCone Had_100
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

private theorem mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem mid_add_right {V u u' : X} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (eq_segment_point_of_dist_le mat_110 ?_ ?_).symm
  · rw [dist_add_right_2 h, ← dist_interpolate_1 u u' mat_110]
    exact (dist_translate_scaled_sum u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_add_right_2 h, ← dist_segment_right_1 u u' mat_110]
    exact (dist_translate_scaled_sum (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [MetricCone X] in
theorem mid_eq_mid_of_diagonal_bounds {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine eq_segment_point_of_dist_le mat_110 ?_ ?_
  · have := dist_geodesic_le a b a c mat_110
    rw [dist_self, dist_comm b c] at this
    change dist (exists_iterate_stable_prime_subset a b (1 / 2)) (exists_iterate_stable_prime_subset a c (1 / 2)) ≤ _
    linarith
  · have := dist_geodesic_le a c d c mat_110
    rw [dist_self] at this
    change dist (exists_iterate_stable_prime_subset a c (1 / 2)) (exists_iterate_stable_prime_subset d c (1 / 2)) ≤ _
    linarith

omit [MetricCone X] in
theorem quadrilateral_distance_inequality {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := mid_eq_mid_of_diagonal_bounds (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have norm_sq_mul_pow_le_sum_of_squares : mid b d = mid (mid a b) (mid d c) := by
    rw [mid_comm a b, mid_comm d c] at h₀ ⊢
    exact mid_eq_mid_of_diagonal_bounds ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := dist_midpoint_sq_le a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact dist_interpolate_1 _ _ mat_110
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact dist_interpolate_1 _ _ mat_110
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← norm_sq_mul_pow_le_sum_of_squares]; exact dist_interpolate_1 _ _ mat_110
  rw [e₀, e₁, e₂] at cn
  linarith

theorem bilinear_form_add_cancel (x y x' y' : X) : matrix_family_bilinear_form x x' + matrix_family_bilinear_form x y' + (matrix_family_bilinear_form y x' + matrix_family_bilinear_form y y') ≤ matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := pairing_box_add_of_opposite (x' ⊞₂ y') x y
  rw [matrix_family_pairing_comm _ x, matrix_family_pairing_comm _ y, matrix_family_pairing_comm _ (x ⊞₂ y)] at h
  linarith [pairing_box_add_of_opposite x x' y', pairing_box_add_of_opposite y x' y']

section Prod
variable {𝒦 h_arg_13369 : Set X} (h_loc_5357 : BoxCone 𝒦) (h_arg_3834 : BoxCone h_arg_13369) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_arg_13369, matrix_family_bilinear_form x y = 0)

include h in
theorem norm_sq_add_of_orthogonal_eq {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_arg_13369) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 := by
  rw [norm_add_sq_1, h x hx y hy, mul_zero, add_zero]

include h in
theorem dist_add_sq_le {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := bilinear_form_add_cancel x y x' y'
  rw [h x hx y' hy', matrix_family_pairing_comm y x', h x' hx' y hy] at this
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral x, dist_sq_eq_symm_integral y, norm_sq_add_of_orthogonal_eq h hx hy, norm_sq_add_of_orthogonal_eq h hx' hy']
  linarith

include h_arg_3834 h in
theorem dist_translate_left {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [binary_sum_comm x, binary_sum_comm x]
  exact dist_add_right_2 (by rw [h x hx _ (h_arg_3834.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include h_loc_5357 h_arg_3834 h
theorem dist_add_sq_eq {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ h_arg_13369, matrix_family_bilinear_form z (x ⊞₂ x') = matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' := fun z hz => by
    rw [matrix_family_pairing_comm z, matrix_family_pairing_comm z, matrix_family_pairing_comm z, h _ (h_loc_5357.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [midpoint_eq_half_smul_sum]; exact h_loc_5357.smul _ _ (h_loc_5357.box x hx x' hx')
  have low := quadrilateral_distance_inequality (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [mid_add_right (add y hy), mid_add_right (add y' hy'), dist_translate_left h_arg_3834 h mem hy hy'])
    (by rw [dist_translate_left h_arg_3834 h hx' hy' hy, dist_comm]) (dist_translate_left h_arg_3834 h hx hy hy')
  rw [dist_add_right_2 (add y hy)] at low
  have up := dist_add_sq_le h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_add_sq_le h hx hx' hy hy']

theorem bilinear_form_block_sum {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' := by
  rw [matrix_family_bilinear_form, dist_add_sq_eq h_loc_5357 h_arg_3834 h hx hx' hy hy', norm_sq_add_of_orthogonal_eq h hx hy, norm_sq_add_of_orthogonal_eq h hx' hy', matrix_family_bilinear_form, matrix_family_bilinear_form]
  ring

theorem add_interchange_on_symmetric_set {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := h_loc_5357.box x hx x' hx'
  have h_loc_7969 := h_arg_3834.box y hy y' hy'
  have sq : isi_100 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = isi_100 ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [norm_sq_add_of_orthogonal_eq h hxx h_loc_7969, norm_add_sq_1, norm_add_sq_1 x x', norm_add_sq_1 y y', norm_sq_add_of_orthogonal_eq h hx hy,
      norm_sq_add_of_orthogonal_eq h hx' hy', bilinear_form_block_sum h_loc_5357 h_arg_3834 h hx hx' hy hy']
    ring
  refine (add_of_eventual_residue_model ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 sq).ge ?_).symm
  rw [sq, bilinear_form_block_sum h_loc_5357 h_arg_3834 h hxx hx h_loc_7969 hy, bilinear_form_block_sum h_loc_5357 h_arg_3834 h hxx hx' h_loc_7969 hy', norm_sq_add_of_orthogonal_eq h hxx h_loc_7969,
    norm_add_sq_1 x x', norm_add_sq_1 y y']
  have h₁ := pairing_box_add_of_opposite x x x'
  have h₂ := pairing_box_add_of_opposite x' x x'
  have h₃ := pairing_box_add_of_opposite y y y'
  have h₄ := pairing_box_add_of_opposite y' y y'
  rw [pairing_self_eq_norm_sq, matrix_family_pairing_comm _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [matrix_family_pairing_comm x x', matrix_family_pairing_comm y y']

end Prod

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
