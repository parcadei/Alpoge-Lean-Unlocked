module
public import P.DegreeConstantLeIterate_M65490
public import P.UniformBasisBound_M24525
public import P.EvalWeightedHomogeneousScale_M70646
public import P.GradedFrameLatticeTransfer_M00559

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {i b : ℕ} {s : WeightedBasisData}

private theorem parameter_power_le_iterate (hG : Num_100 G) (h : s.UniformBasisBound (G^[i] b)) :
    2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) ≤ G^[i + 15] b := by
  have hn : s.σ.eight_times_genus_sub_one * s.β.d ≤ G^[i + 4] b :=
    hG.mat_101 (h.model.genus_expression_le_iterate_add_three hG) (hG.up h.branch.degree (by omega))
  have rea_104 : s.β.r + 2 ≤ G^[i + 2] b := hG.step_succ_le_step (hG.step_succ_le_step h.branch.values)
  have ten_101 : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.pow_le_span_bounded_monomials rea_104 (hG.up h.branch.values (by omega))
  have hF : Fintype.card (dimension_indexed_polynomial_indices s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_polynomial_index_le hG h.model.prime_matrix_condition_of_siegel_geometry
  have hE : s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ ≤ G^[i + 13] b :=
    hG.lev_100 (hG.up hn (by omega)) (hG.mat_101 hF (hG.up (h.degree_bound_le_iterate_1 hG) (by omega)))
  exact hG.mat_101 (hG.up (hG.two_pow_succ_le_of_scale_separation hn) (by omega)) (hG.pow_le_span_bounded_monomials (hG.up ten_101 (by omega)) hE)

theorem WeightedBasisData.UniformBasisBound.family_size_le_iterate (hG : Num_100 G) (h : s.UniformBasisBound (G^[i] b)) :
    s.weighted_basis_size_1 ≤ (G^[i + 40] b : ℕ) := by
  have hC : degree_constant_1 s.unimodular_tuple_pair_height_weight ≤ (G^[i + 30] b : ℕ) := by
    have := degree_constant_le_iterate hG (h.pair_weight_le_iterate hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.succ_le_pow_of_two_le (i := i + 30) (hG.up (parameter_power_le_iterate hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.succ_le_pow_of_two_le (hG.up (hG.step_succ_le_step (hG.step_succ_le_step h.branch.values)) (by omega))
  have heq : s.weighted_basis_size_1 = degree_constant_1 s.unimodular_tuple_pair_height_weight * ((2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [WeightedBasisData.weighted_basis_size_1]; push_cast; ring
  rw [heq]
  exact hG.real_comp_embedding (hG.add_le_iterate_succ_of_le_of_le (hG.mul_le_next_iterate hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem invariant_height_factor_le_iterate (hG : Num_100 G) (h : s.UniformBasisBound (G^[i] b)) :
    (s.σ.eight_times_genus_sub_one * s.β.d) ^ 2 * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) * ((s.σ.eight_times_genus_sub_one * s.β.d * (4 * s.j_invariant_height_bound) + 1) *
      (2 * (two_mul_sub_one_mul_pred s.σ.g 4 + 1)) ^ (s.σ.eight_times_genus_sub_one * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.eight_times_genus_sub_one * s.β.d ≤ G^[i + 4] b :=
    hG.mat_101 (h.model.genus_expression_le_iterate_add_three hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.eight_times_genus_sub_one * s.β.d) ^ 2 * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) ≤ G^[i + 6] b :=
    hG.mat_101 (hG.pow_le_span_bounded_monomials hn (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num))) (hG.two_pow_succ_le_of_scale_separation hn)
  have hP : 4 * s.j_invariant_height_bound ≤ G^[i + 13] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 10) (by norm_num)) (h.j_invariant_height_le_iterate hG)
  have hB : s.σ.eight_times_genus_sub_one * s.β.d * (4 * s.j_invariant_height_bound) + 1 ≤ G^[i + 15] b :=
    hG.step_succ_le_step (hG.mat_101 (hG.up hn (by omega)) hP)
  have hS : two_mul_sub_one_mul_pred s.σ.g 4 ≤ G^[i + 6] b :=
    polynomial_index_le_iterate hG (i := i + 2) (hG.up h.model.prime_matrix_condition_of_siegel_geometry (by omega)) (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num))
  have hS2 : 2 * (two_mul_sub_one_mul_pred s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 5) (by norm_num)) (hG.step_succ_le_step hS)
  have root_relations : (2 * (two_mul_sub_one_mul_pred s.σ.g 4 + 1)) ^ (s.σ.eight_times_genus_sub_one * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.pow_le_span_bounded_monomials hS2 (hG.up (hG.functional_sub_le_of_replacement hn) (by omega))
  exact hG.mat_101 (hG.up hA (by omega)) (hG.mat_101 (hG.up hB (by omega)) (hG.up root_relations (by omega)))

theorem WeightedBasisData.UniformBasisBound.graded_frame_lattice_transfer_le_exp (hG : Num_100 G) (h : s.UniformBasisBound (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.graded_frame_lattice_transfer Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.eight_times_genus_sub_one * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.j_invariant_height_bound) + 1) *
      (2 * (two_mul_sub_one_mul_pred s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have h_le_1590 : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.succ_le_pow_of_two_le (hG.up (by rw [hK, hn]; exact invariant_height_factor_le_iterate hG h) (by omega))
  have heq : s.graded_frame_lattice_transfer Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [WeightedBasisData.graded_frame_lattice_transfer, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.mat_101 (h.model.genus_expression_le_iterate_add_three hG) (hG.up h.branch.degree (by omega))
    exact hG.step_succ_le_step (hG.functional_sub_le_of_replacement this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.real_comp_embedding (max_le hc (Nat.cast_nonneg _)) (by omega)
  have commute_adjoin_of_commute_pow : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.mul_le_next_iterate hc' (hG.succ_le_pow_of_two_le (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.real_comp_embedding (hG.add_le_iterate_succ_of_le_of_le h_le_1590 commute_adjoin_of_commute_pow) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end w_arith.scalar_extension_condition_1
