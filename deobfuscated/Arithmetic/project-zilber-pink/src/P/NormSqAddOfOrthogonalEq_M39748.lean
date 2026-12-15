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

section

omit [MetricCone X]

private theorem dist_left_mid (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (dist_interpolate_1 x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem mid_eq_mid_of_diagonal_bounds {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := dist_midpoint_sq_le (mid a b) (mid d c) (mid a c); have := dist_midpoint_sq_le a b (mid a c)
  have := dist_midpoint_sq_le d c (mid a c); have := dist_midpoint_sq_le a c a; have := dist_midpoint_sq_le a c c
  have := dist_midpoint_sq_le a c b; have := dist_midpoint_sq_le a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem quadrilateral_distance_inequality {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := mid_eq_mid_of_diagonal_bounds (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [mid_comm b a, mid_comm c d]; exact h₀
  have noe_100 : mid b d = mid (mid b a) (mid c d) :=
    mid_eq_mid_of_diagonal_bounds (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [mid_comm b a, mid_comm c d, ← hac] at noe_100
  have h := dist_midpoint_sq_le a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_left_mid, h₀, ← hac,
    dist_left_mid, ← noe_100, dist_left_mid] at h
  nlinarith

end

theorem mid_add_right {V u u' : X} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := dist_translate_scaled_sum u V (mid u u') V; have hr := dist_translate_scaled_sum (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (eq_segment_point_of_dist_le (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_add_right_2 h] <;>
    linarith [dist_left_mid u u', mid_comm u' u ▸ dist_left_mid u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem bilinear_form_add_cancel (x y x' y' : X) :
    matrix_family_bilinear_form x x' + matrix_family_bilinear_form x y' + (matrix_family_bilinear_form y x' + matrix_family_bilinear_form y y') ≤ matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [pairing_box_add_of_opposite (x ⊞₂ y) x' y', pairing_box_add_of_opposite x' x y, pairing_box_add_of_opposite y' x y, matrix_family_pairing_comm x x', matrix_family_pairing_comm y x',
    matrix_family_pairing_comm (x ⊞₂ y) x', matrix_family_pairing_comm x y', matrix_family_pairing_comm y y', matrix_family_pairing_comm (x ⊞₂ y) y']

section Prod

variable {𝒦 h_arg_13369 : Set X} (h_loc_5357 : BoxCone 𝒦) (h_arg_3834 : BoxCone h_arg_13369) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_arg_13369, matrix_family_bilinear_form x y = 0)

include h

theorem norm_sq_add_of_orthogonal_eq {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_arg_13369) :
    isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 := by
  linarith [norm_add_sq_1 x y, h x hx y hy]

theorem dist_add_sq_le {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [bilinear_form_add_cancel x y x' y', h x hx y' hy', matrix_family_pairing_comm y x', h x' hx' y hy,
    dist_sq_eq_symm_integral (x ⊞₂ y) (x' ⊞₂ y'), dist_sq_eq_symm_integral x x', dist_sq_eq_symm_integral y y',
    norm_sq_add_of_orthogonal_eq h hx hy, norm_sq_add_of_orthogonal_eq h hx' hy']

include h_arg_3834 in
theorem dist_translate_left {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [binary_sum_comm x y, binary_sum_comm x y']
  apply dist_add_right_2
  rw [h x hx _ (h_arg_3834.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include h_loc_5357 h_arg_3834

theorem dist_add_sq_eq {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ h_arg_13369, ∀ u ∈ 𝒦, matrix_family_bilinear_form v u = 0 := fun v wed_100 u hu => (matrix_family_pairing_comm v u).trans (h u hu v wed_100)
  have hmid : ∀ v ∈ h_arg_13369, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v wed_100 =>
    mid_add_right (by rw [ho v wed_100 _ (h_loc_5357.box x hx x' hx'), ho v wed_100 x hx, ho v wed_100 x' hx', add_zero])
  have h_loc_2946 : mid x x' ∈ 𝒦 := by rw [midpoint_eq_half_smul_sum]; exact h_loc_5357.smul _ _ (h_loc_5357.box x hx x' hx')
  have hsum :=
    quadrilateral_distance_inequality (by rw [hmid y hy, hmid y' hy']; exact dist_translate_left h_arg_3834 h h_loc_2946 hy hy')
    (by rw [dist_translate_left h_arg_3834 h hx' hy' hy, dist_comm]) (dist_translate_left h_arg_3834 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [binary_sum_comm x, binary_sum_comm x']; exact dist_translate_left h_loc_5357 ho hy hx hx'] at hsum
  linarith [dist_add_sq_le h hx hx' hy hy', dist_comm x' x ▸ dist_add_sq_le h hx' hx hy hy']

theorem bilinear_form_block_sum {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' := by
  simp only [matrix_family_bilinear_form]
  linarith [dist_add_sq_eq h_loc_5357 h_arg_3834 h hx hx' hy hy', norm_sq_add_of_orthogonal_eq h hx hy,
    norm_sq_add_of_orthogonal_eq h hx' hy']

theorem add_interchange_on_symmetric_set {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [norm_add_sq_1 (x ⊞₂ y) (x' ⊞₂ y'), norm_sq_add_of_orthogonal_eq h hx hy,
    norm_sq_add_of_orthogonal_eq h hx' hy', bilinear_form_block_sum h_loc_5357 h_arg_3834 h hx hx' hy hy', norm_add_sq_1 x x', norm_add_sq_1 y y',
    norm_sq_add_of_orthogonal_eq h (h_loc_5357.box x hx x' hx') (h_arg_3834.box y hy y' hy'),
    bilinear_form_add_cancel (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    matrix_family_bilinear_form.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', matrix_family_pairing_comm y x, matrix_family_pairing_comm y' x, matrix_family_pairing_comm y x', matrix_family_pairing_comm y' x',
    matrix_family_pairing_comm x' x, matrix_family_pairing_comm y' y, bilinear_form_add_cancel x y x x', bilinear_form_add_cancel x y y y', bilinear_form_add_cancel x' y' x x',
    bilinear_form_add_cancel x' y' y y', pairing_self_eq_norm_sq x, pairing_self_eq_norm_sq y, pairing_self_eq_norm_sq x', pairing_self_eq_norm_sq y']

end Prod

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
