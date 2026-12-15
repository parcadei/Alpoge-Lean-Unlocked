module
public import P.IterateJumpAbsorbsIterate_M78659
public import P.ExistsLocalHeightFamily_M41380
public import P.BoundedBasisOfLargeGap_M11319
public import P.SeparatedBasisCoordinateBound_M90460
public import P.WeightedBasisChangeBound_M68620

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b m : ℕ}

private theorem twice_product_le_cube {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem LocalHeightFamily.separated_basis_size_estimate (hΓ : polynomial_system_local_height_estimate Γ) (hs : s.SeparatedBasisData)
    (hb : s.UniformBasisBound b) (hd : d ≤ b) {V : LocalHeightFamily hT s d Unit} (hV : V.UniformBasisBound b) (hm : 0 < m)
    (hmb : m ≤ b) (blo_104 : (jump_1^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (h_le_3117 : ((2 * V.local_log_height * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).period_subring_compatibility (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).one_le_prod_max_abs_1.trans (V.size_le ()))
  refine V.unit_chart_weight_estimate () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.discr_pow_le_exp ()).trans (Real.exp_le_exp.2 ?_))
    (hV.bounded_basis_of_large_gap hΓ hs hb hd hm hmb blo_104) (hV.separated_basis_coordinate_bound hΓ hs hb hd hm hmb blo_104)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at h_le_3117
  linarith

theorem finite_index_bound_of_frame_poles {Γ : ℕ → ℕ} (hΓ : polynomial_system_local_height_estimate Γ) (hT : FramePoleHypotheses) :
    polynomial_growth_condition_7 (jump_1^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he blo_104
  have hG := hΓ.1
  set K := jump_1^[8] Γ
  have hK : Num_100 K := hG.prime_power_window_iterate_jump_1 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.one_le_prod_max_abs_1
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (jump_1^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.prime_power_window_iterate_jump_1 9).weight_lt_of_boundary_bound b).pos
    nlinarith
  refine X.prescribed_local_norm_bound hG hg hgb hdb hX hJ₀ he fun s hs qua_113 V hV h_mem_788 h_le_6203 => ?_
  set b₁ := jump_1^[6] Γ b
  have h_le_5941 : b ≤ b₁ := hG.le_iterate_jump 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.exists_local_height_family hG hT qua_113 (hdb.trans h_le_5941)
  set b₂ := jump_1^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.le_iterate_jump 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.le_jump_iterate_of_le (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.le_jump_iterate_of_le (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have h_le_475 : K b₂ ≤ jump_1^[9] Γ b := by exact hG.le_jump_succ_of_le_iterate (k := 8) (n := 3) (by norm_num) h₃
  have h_le_3117 : 2 * W.local_log_height * m ≤ jump_1^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (twice_product_le_cube hW.local_log_height (hmb.trans (h_le_5941.trans hb₁₂))).trans (h2.trans h_le_475)
  have eval_weighted_homogeneous_smul_1 : ∀ n : ℕ, n ≤ jump_1^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [h_mem_788, h_le_6203]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans blo_104
  have := LocalHeightFamily.separated_basis_size_estimate hΓ hs (qua_113.mono hb₁₂) (hdb.trans (h_le_5941.trans hb₁₂)) hW hm
    (hmb.trans (h_le_5941.trans hb₁₂)) (eval_weighted_homogeneous_smul_1 _ h_le_475) (eval_weighted_homogeneous_smul_1 _ h_le_3117)
  rwa [h_mem_788] at this

end w_arith.scalar_extension_condition_1
