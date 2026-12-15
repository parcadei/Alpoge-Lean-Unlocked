module
public import P.ExistsResidueSpecialization_M99512
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100 weighted_atlas_transform

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {x y z : X} {n : ℝ}
theorem le_pairing_add_of_orthogonal (hx : isi_100 x ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0) : n ≤ matrix_family_bilinear_form x (x ⊞₂ y) := by
  have h := pairing_box_add_of_opposite x x y; rw [pairing_self_eq_norm_sq, hx, hxy] at h; linarith
theorem norm_sq_add_of_orthogonal_eq (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0) :
    isi_100 (x ⊞₂ y) ^ 2 = 2 * n := by rw [norm_add_sq_1, hx, hy, hxy]; ring
theorem norm_add_eq_of_pairing (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0)
    (hxz : matrix_family_bilinear_form x z = 0) : isi_100 (x ⊞₂ y) = isi_100 (x ⊞₂ z) :=
  (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 <|
    (norm_sq_add_of_orthogonal_eq hx hy hxy).trans (norm_sq_add_of_orthogonal_eq hx hz hxz).symm
theorem pairing_sum_le_of_orthogonal (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n)
    (hxy : matrix_family_bilinear_form x y = 0) (hxz : matrix_family_bilinear_form x z = 0) : matrix_family_bilinear_form (x ⊞₂ y) z ≤ n := by
  have h := pairing_sub_le_dist_mul_norm z (x ⊞₂ y) x
  rw [dist_comm, dist_add_right_1, matrix_family_pairing_comm z x, hxz, sub_zero] at h
  rw [matrix_family_pairing_comm]
  nlinarith [sq_nonneg (isi_100 z - isi_100 y)]
theorem sum_eq_of_pairing_lower_bound (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n)
    (hxy : matrix_family_bilinear_form x y = 0) (hxz : matrix_family_bilinear_form x z = 0) (h : n ≤ matrix_family_bilinear_form (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  add_of_eventual_residue_model (norm_add_eq_of_pairing hx hy hz hxy hxz).le <| by
    linarith [norm_sq_add_of_orthogonal_eq hx hz hxz, matrix_family_pairing_comm x (x ⊞₂ y), le_pairing_add_of_orthogonal hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K}
theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem exists_eventual_residue_bound (z : OnePoint (ZMod p) → M.F) : ∃ h : scalar_extension_condition_1 p M, h.transcendental_parameter_condition ∧ isi_100 h = projective_family_weight_2 z ∧
    projective_family_weight_2 z ^ 2 = ∑ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) h - h.coefficient_bound_of_algebraic_independence := by
  have H := transcendental_submodule_condition p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
  refine ⟨_, H.fin, (projective_weight_reindex z).symm, ?_⟩
  rw [projective_weight_reindex, ← H.eq, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map]
  simp only [inv_fun_apply_projective_lift]
theorem projective_weight_quadratic_estimate [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (projective_family_weight_2 z ^ 2 - projective_family_weight_2 z * isi_100 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := exists_eventual_residue_bound (K := K) z
  set V := z a ⊞₂ z b
  have h_loc_5629 : ∀ s, matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ V) h + c * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) h ≤
      projective_family_weight_2 z * isi_100 (V ⊞₂ c • z s) := fun s => by
    have h2 := TranscendentalParameter.estimate_add_limit_le_translate h (exists_intermediate_field_with_indep_generators p s) 0 V
    rw [TranscendentalParameter.estimate_zero, zero_add, zero_box_add_1] at h2
    have h4 := pairing_box_add_of_opposite (h.exi_113 (exists_intermediate_field_with_indep_generators p s)) V (c • z s)
    rw [matrix_family_pairing_comm _ V, matrix_family_pairing_comm _ (c • z s), bilinear_form_smul_left] at h4
    have h5 := abs_bilinear_form_le_1 (V ⊞₂ c • z s) (h.exi_113 (exists_intermediate_field_with_indep_generators p s))
    rw [TranscendentalParameter.integrality_invariant_under_modification_1, hn, matrix_family_pairing_comm (V ⊞₂ c • z s)] at h5
    have h3 : TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) V h ≤ matrix_family_bilinear_form V (h.exi_113 (exists_intermediate_field_with_indep_generators p s)) := TranscendentalParameter.depth_weight_le_pairing h (exists_intermediate_field_with_indep_generators p s) V
    linarith [le_abs_self (matrix_family_bilinear_form (h.exi_113 (exists_intermediate_field_with_indep_generators p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (TranscendentalParameter.depth_weight_le_pairing h (exists_intermediate_field_with_indep_generators p s) (z s)) c.coe_nonneg]
  have htwo := marked_fiber_dichotomy_of_val_le_two p ((exists_intermediate_field_with_indep_generators (K := K) p).injective.ne hab) (z a) (z b) hfin
  have h_subset_15 : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h_subset_15] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem h_subset_15, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, card_one_point_triple, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => h_loc_5629 s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [matrix_family_pairing_comm] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : projective_family_weight_2 z ^ 2 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) h) c.coe_nonneg]
theorem projective_line_distinct_points (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, isi_100 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → matrix_family_bilinear_form (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ projective_family_weight_2 z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (is_unit_of_invertible_change : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := projective_weight_quadratic_estimate (K := K) z hab hc
  have hS0 : 0 ≤ projective_family_weight_2 z := matrix_norm_nonneg _
  have hV := norm_sq_add_of_orthogonal_eq (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, isi_100 (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * matrix_family_bilinear_form V (z t) :=
    fun t => by
    rw [norm_add_sq_1, hV, gauss_valuation_smul, mul_pow, hn t, matrix_family_bilinear_form_smul_right, hc]
    ring
  have hle : ∀ t, t ≠ a → isi_100 (V ⊞₂ c • z t) ≤ projective_family_weight_2 z := fun t global_bound_of_local_estimates => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, matrix_norm_nonneg (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (pairing_sum_le_of_orthogonal (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t global_bound_of_local_estimates.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have house_nonneg_1 : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ projective_family_weight_2 z ^ 2 - projective_family_weight_2 z * isi_100 (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have house_zero_2 := (Finset.sum_eq_zero_iff_of_nonneg house_nonneg_1).1
    (le_antisymm hsum (Finset.sum_nonneg house_nonneg_1)) s (by simp [is_unit_of_invertible_change.symm, hbs.symm])
  rcases hS0.eq_or_lt with h_loc_8459 | h_lt_1189
  · have hz : ∀ t, z t = 0 := fun t => gauge_eq_zero_iff.1 <| by
      rw [← h_loc_8459] at hS
      nlinarith [hn t, matrix_norm_nonneg (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ h_lt_1189.ne'
      (show projective_family_weight_2 z * isi_100 (V ⊞₂ c • z s) = projective_family_weight_2 z * projective_family_weight_2 z by linarith [sq (projective_family_weight_2 z)])
    have hb := hsq s
    rw [heq] at hb
    refine sum_eq_of_pairing_lower_bound (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s is_unit_of_invertible_change) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
