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

private theorem bilinear_form_superadditive_left (z x y : X) : matrix_family_bilinear_form x z + matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form (x ⊞₂ y) z := by
  simpa only [matrix_family_pairing_comm _ z] using MetricCone.pairing_box_add_of_opposite z x y

private theorem local_integral_norm_congr {x y : X} (h : isi_100 x ^ 2 = isi_100 y ^ 2) : isi_100 x = isi_100 y :=
  (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h

theorem norm_pairing_dist_of_sum_eq_zero (h : n ⊞₂ n' = 0) :
    isi_100 n' = isi_100 n ∧ matrix_family_bilinear_form n n' = -isi_100 n ^ 2 ∧ dist n n' = 2 * isi_100 n := by
  have h1 : isi_100 n' = isi_100 n := by rw [← dist_add_right_1 n n', h]; rfl
  have h2 : matrix_family_bilinear_form n n' = -isi_100 n ^ 2 := by
    have e := norm_add_sq_1 n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [matrix_norm_nonneg n]) two_ne_zero).1 ?_⟩
  rw [dist_sq_eq_symm_integral, h1, h2]; ring

theorem sum_eq_zero_of_pairing_le_neg_sq (h : isi_100 n' = isi_100 n) (h' : matrix_family_bilinear_form n n' ≤ -isi_100 n ^ 2) : n ⊞₂ n' = 0 := by
  refine (add_of_eventual_residue_model (w := 0) (by simp [matrix_norm_nonneg]) ?_).symm
  rw [bilinear_form_zero_left, bilinear_form_zero_left, norm_add_sq_1, h]; linarith

theorem compatible_pair_smul_1 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← smul_metric_cone_box, h, smul_zero_1]

theorem bilinear_add_nonpos_of_sum_zero (h : n ⊞₂ n' = 0) (z : X) : matrix_family_bilinear_form z n + matrix_family_bilinear_form z n' ≤ 0 := by
  simpa [h] using MetricCone.pairing_box_add_of_opposite z n n'

theorem HomogeneousEliminationData.symm (h : HomogeneousEliminationData n n' z) : HomogeneousEliminationData n' n z := (add_comm _ _).trans h

theorem vanishes_iff_of_homogeneous_elimination (n n' : X) : HomogeneousEliminationData n n' 0 := by simp [HomogeneousEliminationData]

theorem elimination_data_of_sum_eq_zero (h : n ⊞₂ n' = 0) : HomogeneousEliminationData n n' n := by
  simp [HomogeneousEliminationData, pairing_self_eq_norm_sq, (norm_pairing_dist_of_sum_eq_zero h).2.1]

theorem HomogeneousEliminationData.smul (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) : HomogeneousEliminationData n n' (a • z) := by
  simp_all [HomogeneousEliminationData, bilinear_form_smul_left, ← mul_add]

theorem HomogeneousEliminationData.bilinear_rat_smul_left (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) : HomogeneousEliminationData (a • n) (a • n') z := by
  simp_all [HomogeneousEliminationData, matrix_family_bilinear_form_smul_right, ← mul_add]

theorem HomogeneousEliminationData.box (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) : HomogeneousEliminationData n n' (x ⊞₂ y) := by
  unfold HomogeneousEliminationData at *
  linarith [bilinear_form_superadditive_left n x y, bilinear_form_superadditive_left n' x y, bilinear_add_nonpos_of_sum_zero h (x ⊞₂ y)]

theorem is_closed_homogeneous_elimination_locus (n n' : X) : IsClosed {z | HomogeneousEliminationData n n' z} :=
  isClosed_eq ((continuous_bilinear_form_1.comp (.prodMk_left n)).add (continuous_bilinear_form_1.comp (.prodMk_left n')))
    continuous_const

theorem nonempty_closed_convex_elimination_locus (h : n ⊞₂ n' = 0) : Had_100.NonemptyClosedConvexSet {z | HomogeneousEliminationData n n' z} :=
  ⟨is_closed_homogeneous_elimination_locus n n',
    admissible_of_smul_and_midpoint (fun a _ hz => HomogeneousEliminationData.smul hz a) (fun _ hx _ hy => HomogeneousEliminationData.box h hx hy),
    ⟨0, vanishes_iff_of_homogeneous_elimination n n'⟩⟩

theorem HomogeneousEliminationData.pairing_add_of_complementary (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    matrix_family_bilinear_form n (x ⊞₂ y) = matrix_family_bilinear_form n x + matrix_family_bilinear_form n y := by
  have h_ne_zero_765 := hx.box h hy
  unfold HomogeneousEliminationData at *
  rw [matrix_family_pairing_comm n (x ⊞₂ y), matrix_family_pairing_comm n x, matrix_family_pairing_comm n y]
  linarith [bilinear_form_superadditive_left n x y, bilinear_form_superadditive_left n' x y]

theorem HomogeneousEliminationData.presentation_support_restriction (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := binary_sum_comm n n' ▸ h
  obtain ⟨h_loc_6445, hnn, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  have e := HomogeneousEliminationData.pairing_add_of_complementary h' hx.symm (elimination_data_of_sum_eq_zero h).symm
  unfold HomogeneousEliminationData at hx
  have sq : isi_100 (x ⊞₂ n ⊞₂ n') ^ 2 = isi_100 x ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, h_loc_6445]; linarith [matrix_family_pairing_comm (x ⊞₂ n) n', matrix_family_pairing_comm n' x, matrix_family_pairing_comm n' n]
  refine (add_of_eventual_residue_model (local_integral_norm_congr sq).ge ?_).symm
  rw [sq]; linarith [MetricCone.pairing_box_add_of_opposite x x n, pairing_self_eq_norm_sq x]

theorem HomogeneousEliminationData.pairing_box_add_of_opposite (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hz : HomogeneousEliminationData n n' z) :
    matrix_family_bilinear_form z (x ⊞₂ n) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z n := by
  have c := MetricCone.pairing_box_add_of_opposite z (x ⊞₂ n) n'
  rw [hx.presentation_support_restriction h] at c
  unfold HomogeneousEliminationData at hz
  linarith [MetricCone.pairing_box_add_of_opposite z x n]

theorem HomogeneousEliminationData.dist_translate_scaled_sum (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using MetricCone.dist_translate_scaled_sum x n y n) ?_
  simpa [hx.presentation_support_restriction h, hy.presentation_support_restriction h] using MetricCone.dist_translate_scaled_sum (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem HomogeneousEliminationData.indep_pair_reassoc (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := HomogeneousEliminationData.pairing_add_of_complementary h hx hy
  have e2 := HomogeneousEliminationData.pairing_box_add_of_opposite h hy hx
  have := norm_add_sq_1 (x ⊞₂ y) n
  have := norm_add_sq_1 x y
  have := matrix_family_pairing_comm (x ⊞₂ y) n
  have := matrix_family_pairing_comm n x
  have := matrix_family_pairing_comm n y
  have sq : isi_100 (x ⊞₂ y ⊞₂ n) ^ 2 = isi_100 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [norm_add_sq_1 x (y ⊞₂ n), norm_add_sq_1 y n]
  refine add_of_eventual_residue_model (local_integral_norm_congr sq).le ?_
  rw [← sq]
  linarith [matrix_family_pairing_comm (x ⊞₂ y ⊞₂ n) x, MetricCone.pairing_box_add_of_opposite x (x ⊞₂ y) n, MetricCone.pairing_box_add_of_opposite x x y, pairing_self_eq_norm_sq x,
    matrix_family_pairing_comm (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), MetricCone.pairing_box_add_of_opposite (y ⊞₂ n) (x ⊞₂ y) n, MetricCone.pairing_box_add_of_opposite (y ⊞₂ n) x y,
    matrix_family_pairing_comm (y ⊞₂ n) x, matrix_family_pairing_comm (y ⊞₂ n) y, MetricCone.pairing_box_add_of_opposite y y n, pairing_self_eq_norm_sq y,
    matrix_family_pairing_comm (y ⊞₂ n) n, MetricCone.pairing_box_add_of_opposite n y n, pairing_self_eq_norm_sq n]

theorem HomogeneousEliminationData.opposite_translations_cancel (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := compatible_pair_smul_1 h b
  have hxb : HomogeneousEliminationData (b • n) (b • n') x := hx.bilinear_rat_smul_left b
  have hab : HomogeneousEliminationData (b • n) (b • n') (a • n) := ((elimination_data_of_sum_eq_zero h).smul a).bilinear_rat_smul_left b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.indep_pair_reassoc hb hab, smul_add_smul_same]
  exact ⟨first, first ▸ (hxb.box hb hab).presentation_support_restriction hb⟩

theorem orthogonal_sum_compatibility {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : HomogeneousEliminationData n n' m)
    (h₂ : HomogeneousEliminationData n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, HomogeneousEliminationData n n' z → HomogeneousEliminationData m m' z → HomogeneousEliminationData (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := binary_sum_comm n n' ▸ h
  have hn := elimination_data_of_sum_eq_zero h
  obtain ⟨nn, star_dot_self_ne_zero, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  obtain ⟨mm, h_arg_12609, -⟩ := norm_pairing_dist_of_sum_eq_zero hm
  have k : matrix_family_bilinear_form n m + matrix_family_bilinear_form n m' = 0 := by rw [← HomogeneousEliminationData.pairing_add_of_complementary h h₁ h₂, hm, bilinear_form_zero_right]
  have e₁ : matrix_family_bilinear_form m n + matrix_family_bilinear_form m n' = 0 := h₁
  have e₂ : matrix_family_bilinear_form m' n + matrix_family_bilinear_form m' n' = 0 := h₂
  have sq : isi_100 (m' ⊞₂ n') ^ 2 = isi_100 (m ⊞₂ n) ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, nn, mm]; linarith [matrix_family_pairing_comm m' n, matrix_family_pairing_comm n m]
  have f1 := HomogeneousEliminationData.pairing_box_add_of_opposite h h₁ h₂
  have f2 := HomogeneousEliminationData.pairing_box_add_of_opposite h' h₂.symm (h₁.box h hn).symm
  have map_ring_bifiltration_exp_mul_exp := HomogeneousEliminationData.pairing_add_of_complementary h' h₁.symm hn.symm
  refine ⟨sum_eq_zero_of_pairing_le_neg_sq (local_integral_norm_congr sq) ?_, ?_⟩
  · linarith [norm_add_sq_1 m n, matrix_family_pairing_comm (m ⊞₂ n) m', matrix_family_pairing_comm (m ⊞₂ n) n', matrix_family_pairing_comm m' m,
      matrix_family_pairing_comm n' n, matrix_family_pairing_comm n' m, matrix_family_pairing_comm n m, matrix_family_pairing_comm n m']
  · intro z hz hz'
    rw [HomogeneousEliminationData, HomogeneousEliminationData.pairing_box_add_of_opposite h h₁ hz, HomogeneousEliminationData.pairing_box_add_of_opposite h' h₂.symm hz.symm]
    unfold HomogeneousEliminationData at hz hz'
    linarith
end MetricCone

end Ari_102
