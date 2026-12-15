module

public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x y z : X}
theorem norm_pairing_dist_of_sum_eq_zero (h : n ⊞₂ n' = 0) : isi_100 n' = isi_100 n ∧ matrix_family_bilinear_form n n' = -isi_100 n ^ 2 ∧ dist n n' = 2 * isi_100 n := by
  have h₁ : isi_100 n' = isi_100 n := by rw [← dist_add_right_1 n n', h, isi_100]
  have h₂ : matrix_family_bilinear_form n n' = -isi_100 n ^ 2 := by
    have := norm_add_sq_1 n n'
    rw [h, h₁, prime_local_map_zero] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (matrix_norm_nonneg n)) two_ne_zero, dist_sq_eq_symm_integral, h₁, h₂]
  ring
theorem sum_eq_zero_of_pairing_le_neg_sq (h : isi_100 n' = isi_100 n) (h' : matrix_family_bilinear_form n n' ≤ -isi_100 n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : isi_100 (n ⊞₂ n') ^ 2 ≤ 0 := by rw [norm_add_sq_1, h]; linarith
  exact gauge_eq_zero_iff.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem compatible_pair_smul_1 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_metric_cone_box, h, smul_zero_1]
theorem bilinear_add_nonpos_of_sum_zero (h : n ⊞₂ n' = 0) (z : X) : matrix_family_bilinear_form z n + matrix_family_bilinear_form z n' ≤ 0 := by simpa [h] using pairing_box_add_of_opposite z n n'
theorem HomogeneousEliminationData.symm (h : HomogeneousEliminationData n n' z) : HomogeneousEliminationData n' n z := (add_comm _ _).trans h
theorem vanishes_iff_of_homogeneous_elimination (n n' : X) : HomogeneousEliminationData n n' 0 := by simp [HomogeneousEliminationData]
theorem elimination_data_of_sum_eq_zero (h : n ⊞₂ n' = 0) : HomogeneousEliminationData n n' n := by simp [HomogeneousEliminationData, pairing_self_eq_norm_sq, (norm_pairing_dist_of_sum_eq_zero h).2.1]
theorem HomogeneousEliminationData.smul (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) : HomogeneousEliminationData n n' (a • z) := by
  rw [HomogeneousEliminationData, bilinear_form_smul_left, bilinear_form_smul_left, ← mul_add, hz, mul_zero]
theorem HomogeneousEliminationData.bilinear_rat_smul_left (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) : HomogeneousEliminationData (a • n) (a • n') z := by
  rw [HomogeneousEliminationData, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, hz, mul_zero]
theorem HomogeneousEliminationData.box (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) : HomogeneousEliminationData n n' (x ⊞₂ y) := by
  have h₁ := pairing_box_add_of_opposite n x y
  have h₂ := pairing_box_add_of_opposite n' x y
  rw [matrix_family_pairing_comm n, matrix_family_pairing_comm n, matrix_family_pairing_comm n] at h₁
  rw [matrix_family_pairing_comm n', matrix_family_pairing_comm n', matrix_family_pairing_comm n'] at h₂
  exact le_antisymm (bilinear_add_nonpos_of_sum_zero h _) (by linarith [hx.ge, hy.ge])
theorem is_closed_homogeneous_elimination_locus (n n' : X) : IsClosed {z | HomogeneousEliminationData n n' z} :=
  isClosed_eq ((continuous_bilinear_form_1.comp (.prodMk_left n)).add (continuous_bilinear_form_1.comp (.prodMk_left n'))) continuous_const
theorem nonempty_closed_convex_elimination_locus (h : n ⊞₂ n' = 0) : Had_100.NonemptyClosedConvexSet {z | HomogeneousEliminationData n n' z} :=
  ⟨is_closed_homogeneous_elimination_locus n n', admissible_of_smul_and_midpoint (fun a _ hx => HomogeneousEliminationData.smul hx a) fun _ hx _ hy => HomogeneousEliminationData.box h hx hy, 0, vanishes_iff_of_homogeneous_elimination n n'⟩
theorem HomogeneousEliminationData.pairing_add_of_complementary (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    matrix_family_bilinear_form n (x ⊞₂ y) = matrix_family_bilinear_form n x + matrix_family_bilinear_form n y := by
  have h₁ := pairing_box_add_of_opposite n' x y
  have h₂ := bilinear_add_nonpos_of_sum_zero h (x ⊞₂ y)
  rw [matrix_family_pairing_comm n', matrix_family_pairing_comm n', matrix_family_pairing_comm n'] at h₁
  refine le_antisymm ?_ (pairing_box_add_of_opposite n x y)
  rw [matrix_family_pairing_comm n, matrix_family_pairing_comm n, matrix_family_pairing_comm n]
  linarith [hx.ge, hy.ge]
theorem HomogeneousEliminationData.presentation_support_restriction (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  have h₁ : isi_100 (x ⊞₂ n ⊞₂ n') ^ 2 = isi_100 x ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm _ n', HomogeneousEliminationData.pairing_add_of_complementary ((binary_sum_comm n' n).trans h) hx.symm (elimination_data_of_sum_eq_zero h).symm,
      matrix_family_pairing_comm n', matrix_family_pairing_comm n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := pairing_box_add_of_opposite x (x ⊞₂ n) n'
  have h₃ := pairing_box_add_of_opposite x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [pairing_self_eq_norm_sq] at h₃
    rw [dist_sq_eq_symm_integral, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem HomogeneousEliminationData.pairing_box_add_of_opposite (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hz : HomogeneousEliminationData n n' z) :
    matrix_family_bilinear_form z (x ⊞₂ n) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z n := by
  have h₁ := MetricCone.pairing_box_add_of_opposite z (x ⊞₂ n) n'
  rw [hx.presentation_support_restriction h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (MetricCone.pairing_box_add_of_opposite z x n)
theorem HomogeneousEliminationData.dist_translate_scaled_sum (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := MetricCone.dist_translate_scaled_sum x n y n
  have h₂ := MetricCone.dist_translate_scaled_sum (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.presentation_support_restriction h, hy.presentation_support_restriction h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem HomogeneousEliminationData.indep_pair_reassoc (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : isi_100 (x ⊞₂ y ⊞₂ n) ^ 2 = isi_100 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm _ n, hx.pairing_add_of_complementary h hy, hy.pairing_box_add_of_opposite h hx,
      matrix_family_pairing_comm n, matrix_family_pairing_comm n]
    ring
  refine add_of_eventual_residue_model (le_of_sq_le_sq hn.le (matrix_norm_nonneg _)) ?_
  have h₁ := MetricCone.pairing_box_add_of_opposite (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, matrix_family_bilinear_form z x + matrix_family_bilinear_form z y + matrix_family_bilinear_form z n ≤ matrix_family_bilinear_form (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [matrix_family_pairing_comm _ z]
    linarith [MetricCone.pairing_box_add_of_opposite z (x ⊞₂ y) n, MetricCone.pairing_box_add_of_opposite z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [pairing_self_eq_norm_sq] at hx' hy' hn'
  rw [matrix_family_pairing_comm y x] at hy'
  rw [matrix_family_pairing_comm n x, matrix_family_pairing_comm n y] at hn'
  rw [norm_add_sq_1, norm_add_sq_1, hy.pairing_box_add_of_opposite h hx]
  linarith
theorem HomogeneousEliminationData.opposite_translations_cancel (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (elimination_data_of_sum_eq_zero h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.bilinear_rat_smul_left b).indep_pair_reassoc (compatible_pair_smul_1 h b) (ha.bilinear_rat_smul_left b), smul_add_smul_same]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).bilinear_rat_smul_left b).presentation_support_restriction (compatible_pair_smul_1 h b)]⟩
theorem orthogonal_sum_compatibility {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : HomogeneousEliminationData n n' m) (h₂ : HomogeneousEliminationData n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, HomogeneousEliminationData n n' z → HomogeneousEliminationData m m' z → HomogeneousEliminationData (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (binary_sum_comm n' n).trans h
  obtain ⟨hn, hi, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  obtain ⟨hn', hi', -⟩ := norm_pairing_dist_of_sum_eq_zero hm
  have h₃ : matrix_family_bilinear_form m n + matrix_family_bilinear_form m' n = 0 := by
    rw [matrix_family_pairing_comm m, matrix_family_pairing_comm m', ← h₁.pairing_add_of_complementary h h₂, hm, bilinear_form_zero_right]
  have e₁ : matrix_family_bilinear_form m n + matrix_family_bilinear_form m n' = 0 := h₁
  have e₂ : matrix_family_bilinear_form m' n + matrix_family_bilinear_form m' n' = 0 := h₂
  have hsq : isi_100 (m' ⊞₂ n') ^ 2 = isi_100 (m ⊞₂ n) ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, hn, hn']
    linarith
  refine ⟨sum_eq_zero_of_pairing_le_neg_sq ((pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.pairing_box_add_of_opposite h' (h₁.box h (elimination_data_of_sum_eq_zero h)).symm, matrix_family_pairing_comm _ m', matrix_family_pairing_comm _ n', h₁.pairing_box_add_of_opposite h h₂,
      h₁.symm.pairing_add_of_complementary h' (elimination_data_of_sum_eq_zero h).symm, norm_add_sq_1, matrix_family_pairing_comm m' m, matrix_family_pairing_comm n' m, matrix_family_pairing_comm n' n, hi, hi']
    linarith
  · rw [HomogeneousEliminationData, h₁.pairing_box_add_of_opposite h hz, h₂.symm.pairing_box_add_of_opposite h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end MetricCone

end Ari_102
