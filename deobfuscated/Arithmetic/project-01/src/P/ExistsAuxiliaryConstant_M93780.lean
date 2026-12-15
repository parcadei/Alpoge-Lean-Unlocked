import P.RelationCountingBound_M57774
import P.PeriodMatrixNormBound_M82744

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open NumberFieldEmbeddings_1 ComplexArithmetic.K Matrix Complex w_arith.V.EffectiveForm_1

def matrix_index_bound_2 (g : ℕ) : ℕ := 2 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g + 64 * g ^ 3

namespace period_rank_relation_count_bound

variable {g : ℕ}

def exists_auxiliary_constant {N : ℕ} (b : Der_100 g N) : rank_condition_space g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem theta_partial_derivative_double_level {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : Der_100 g N) : theta_partial_derivative s (2 * N) Ω z (exists_auxiliary_constant b).1 = theta_partial_derivative s N Ω z b := by
  simp [theta_partial_derivative, exists_auxiliary_constant, mul_div_mul_left]

theorem theta_phase_eq_series_term (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    theta_phase_1 Ω s u = theta_series_lattice_term Ω (complex_of_rooted_direction_system s) u := by
  rw [theta_phase_1, theta_series_lattice_term, ex]
  congr 1
  have e : complex_of_rooted_direction_system u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem theta_partial_derivative_origin {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) N) (j : Fin g) :
    plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) (fun x => (x j : ℂ)) = ex (-(complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2)) * theta_partial_derivative {j} N Ω 0 b := by
  rw [plane_curve_coordinates, period_matrix_sum, theta_partial_derivative, theta_multiderivative_term]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (field_range_le_of_ratios_generate b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [field_range_le_of_ratios_generate, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2 := by
    funext i
    simp [field_range_le_of_ratios_generate, complex_of_rooted_direction_system]
  rw [hu, hz, theta_phase_eq_series_term]
  congr 1
  simp [weighted_degree_1]

theorem norm_ex_neg_dot_product (a b : Fin g → ℝ) : ‖ex (-(complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system b))‖ = 1 := by
  have : complex_of_rooted_direction_system a ⬝ᵥ complex_of_rooted_direction_system b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, complex_of_rooted_direction_system]
  rw [this, ex, Complex.norm_exp]
  simp

theorem exists_theta_det_lower_bound {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : Med_100 Ω) (hN : NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ N) :
    ∃ I : Fin g → FiniteRelationWitnesses (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * NumberFieldEmbeddings_1.period_matrix_bound Ω)) ≤
        ‖(of fun k j => plane_curve_coordinates Ω (field_range_le_of_ratios_generate (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [NumberFieldEmbeddings_1.matrix_dimension_bound_1, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have wed_100 : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, analytic_weight_condition_2 fun x : Fin g → ℝ => (x j : ℂ) := fun j => analytic_weight_option (some j)
  choose c hc hc' using fun k => coordinate_sum_eq_period_sum (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (FiniteRelationWitnesses (Fin g) N) (Fin g) ℂ := of fun b j => plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → FiniteRelationWitnesses (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => theta_phase_1 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => ex_ne_zero_2 _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := norm_det_sub_le (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (wed_100 k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.period_sum_error_le hN (wed_100 k) (hp j) 0
      rw [← hc' k Ω _ _ h.exists_field_extension_of_integral (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := factorial_exponential_bound_le_one hN
    have h_loc_19305 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ h_loc_19305]
      nlinarith [mul_le_mul_of_nonneg_right f₄ h_loc_19305.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * NumberFieldEmbeddings_1.period_matrix_bound Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_theta_phase, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.period_quadratic_value_le (wed_100 k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := norm_det_mul_le_of_row_sums (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem norm_det_eq_norm_theta_matrix {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → FiniteRelationWitnesses (Fin g) N) :
    ‖(of fun k j => plane_curve_coordinates Ω (field_range_le_of_ratios_generate (I k)) fun x => (x j : ℂ)).det‖ = ‖theta_matrix_value N Ω I‖ := by
  have e : (of fun k j => plane_curve_coordinates Ω (field_range_le_of_ratios_generate (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(complex_of_rooted_direction_system (field_range_le_of_ratios_generate (I k)).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate (I k)).2)) * (of fun k j => theta_partial_derivative {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, theta_partial_derivative_origin]
  rw [e, det_mul_column, norm_mul, norm_prod, theta_matrix_value]
  simp [norm_ex_neg_dot_product]

end period_rank_relation_count_bound

theorem matrix_degree_le_iterate {G : ℕ → ℕ} (h : Num_100 G) (g : ℕ) : matrix_index_bound_2 g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.le_iterate_of_growth 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have h_le_83 : 64 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have a₁ : g + 4 ≤ G^[3] g := h.lev_100 h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.two_pow_succ_le_of_scale_separation a₁
  have b₁ : g + 2 ≤ G^[3] g := h.lev_100 h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.factorial_mul_exp_pow_le b₁
  have c₁ : NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ G^[5] g := h.mat_101 a₂ b₂
  have c₂ : 2 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ G^[6] g := h.mat_101 (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.pow_le_span_bounded_monomials h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.mat_101 (h.up h_le_83 (by norm_num)) d₁
  have e₁ : matrix_index_bound_2 g ≤ G^[7] g := h.lev_100 c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open period_rank_relation_count_bound in
theorem matrix_polynomial_degree_le : period_rank_relation_count_bound matrix_index_bound_2 := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ N := by
    have : 2 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < NumberFieldEmbeddings_1.matrix_dimension_bound_1 g := by unfold NumberFieldEmbeddings_1.matrix_dimension_bound_1; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω h_mem_2487 => ?_⟩
  obtain ⟨I, hI⟩ := exists_theta_det_lower_bound h_mem_2487 hN
  refine ⟨fun k => exists_auxiliary_constant (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ NumberFieldEmbeddings_1.period_matrix_bound Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (h_mem_2487.half_add_le_of_le i)
    have hl : (64 : ℝ) * g ^ 3 ≤ matrix_index_bound_2 g := by
      unfold matrix_index_bound_2
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (NumberFieldEmbeddings_1.matrix_dimension_bound_1 g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (matrix_index_bound_2 g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [norm_det_eq_norm_theta_matrix]
    simp only [period_rank_value, theta_matrix_value, Function.comp_apply, theta_partial_derivative_double_level]

end w_arith.AbelianHeights_1.GradedOperatorExpansion
