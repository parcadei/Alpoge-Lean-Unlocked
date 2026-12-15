import P.Bounded_M82706
import P.ExistsUniformValuationBoundOfIsAlgebra_M03190

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open scoped ENNReal NNReal

namespace matrix_bound_of_pos
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma norm_bound_eq_iinf_det_one : norm_bound m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ k) := rfl

lemma norm_bound_pos (hm : 0 < m) (hN : InvariantBoundaryPotential m N) : 0 < norm_bound m N := by
  obtain ⟨κ, hκ, hle⟩ := exists_ultrafilter_diagonal_minorant (exists_uniform_valuation_bound_of_is_algebraic m N) (continuous_auxiliary_norm m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (span_power_bound_scales m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ norm_bound m N := by
    rw [norm_bound_eq_iinf_det_one]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := enorm_det_le_factorial_mul_prod (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma norm_bound_lt_top (hN : InvariantBoundaryPotential m N) : norm_bound m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma norm_bound_mul_det_le (hm : 0 < m) (aeval_smul_of_homogeneous_2 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    norm_bound m N * ‖γ.det‖ₑ ≤ ∏ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ k) := by
  obtain _ | n := n
  · have h1 : norm_bound m N = 1 := by
      rw [norm_bound_eq_iinf_det_one]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have dif_105 : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : norm_bound m N ≤ ∏ j, exists_uniform_valuation_bound_of_is_algebraic m N (γ' j) := iInf₂_le γ' dif_105
    have h2 : ∏ j, exists_uniform_valuation_bound_of_is_algebraic m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, exists_uniform_valuation_bound_of_is_algebraic m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => exists_uniform_valuation_bound_of_is_algebraic m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have eval_sum_smul_basis : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, eval_sum_smul_basis, span_power_bound_scales m hm N aeval_smul_of_homogeneous_2, mul_assoc]
    calc norm_bound m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, exists_uniform_valuation_bound_of_is_algebraic m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, exists_uniform_valuation_bound_of_is_algebraic m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma norm_bound_const_mul (a : ℝ≥0) (ha : 0 < a) :
    norm_bound m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * norm_bound m N := by
  have height_bound_prod : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold norm_bound
  simp_rw [height_bound_prod, ENNReal.mul_iInf_of_ne h0 ht]

lemma norm_bound_le_star (N' : (Fin n → ℂ) → ℝ≥0∞) : norm_bound m N' ≤ norm_bound m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma norm_bound_star : norm_bound m (fun c => N (star c)) = norm_bound m N := by
  apply le_antisymm
  · have h := norm_bound_le_star (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact norm_bound_le_star N

lemma finite_place_rank_one_det_bound (hm : 0 < m) (hN : InvariantBoundaryPotential m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (norm_bound m N).toReal := by
  have hI0 := norm_bound_pos hm hN
  have h_loc_24784 := norm_bound_lt_top hN
  have h := (norm_bound_mul_det_le hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => auxiliary_norm_le_one (h1 k))
  have hr : (norm_bound m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have h_le_8767 : 0 < (norm_bound m N).toReal := ENNReal.toReal_pos hI0.ne' h_loc_24784.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul h_le_8767.ne' hd.ne'] at this
  linarith

lemma exists_nonzero_generic_point (hm : 0 < m) (hN : InvariantBoundaryPotential m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (norm_bound m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := norm_bound_pos hm hN
  have h_loc_24784 := norm_bound_lt_top hN
  have h_le_8767 : 0 < (norm_bound m N).toReal := ENNReal.toReal_pos hI0.ne' h_loc_24784.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : norm_bound m N < norm_bound m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc norm_bound m N = 1 * norm_bound m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * norm_bound m N := ENNReal.mul_lt_mul_left hI0.ne' h_loc_24784.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, h_loc_18427⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ k)) < _ from hc)
  obtain ⟨dif_105, hP⟩ := iInf_lt_iff.1 h_loc_18427
  set P := ∏ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k) with h_loc_20177
  have height_bihomogeneous_le : ∀ k, 0 < exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [dif_105] at this; exact one_ne_zero this
  have h_lt_657 : ∀ k, exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have h_lt_405 : ∀ k, 0 < (exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (height_bihomogeneous_le k).ne' (h_lt_657 k).ne
  have h_loc_11712 : P < ⊤ := ENNReal.prod_lt_top fun k _ => h_lt_657 k
  have h_le_7967 : P.toReal = ∏ k, (exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have h_lt_117 : 0 < P.toReal := by rw [h_le_7967]; exact Finset.prod_pos fun k _ => h_lt_405 k
  have h_lt_430 : P.toReal < (norm_bound m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal h_loc_11712.ne (ENNReal.mul_ne_top h_loc_24784.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have h_ne_zero_1249 : 0 < θ := Real.exp_pos _
  have h_le_5931 : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have h_lt_798 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (exists_uniform_valuation_bound_of_is_algebraic m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos h_ne_zero_1249 (h_lt_405 k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have hlo_148 : exists_uniform_valuation_bound_of_is_algebraic m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [span_power_bound_scales m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (h_lt_657 k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (h_lt_405 k).ne'
    rw [← rpow_two_div_eq m hm N, hlo_148]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 h_le_5931) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, dif_105, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have height_bound_prod : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h_le_7967]
    rw [height_bound_prod, lt_div_iff₀ h_lt_117, Real.exp_sub, Real.exp_neg, Real.exp_log h_le_8767]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (norm_bound m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (norm_bound m N).toReal⁻¹ / Real.exp ε * ((norm_bound m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := h_le_8767.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := h_lt_798

end matrix_bound_of_pos

open matrix_bound_of_pos in
theorem matrix_bound_of_pos : arithmetic_divisor_condition_2 := by
  intro m n N hm hN
  refine ⟨norm_bound_pos hm hN, norm_bound_lt_top hN, fun a ha => norm_bound_const_mul a ha, norm_bound_star,
    fun γ hγ h1 => finite_place_rank_one_det_bound hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, h_loc_6434, hxd⟩ := exists_nonzero_generic_point hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (norm_bound m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (dense_matrices_of_dense_range τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 h_loc_6434, hxd⟩
  choose g hg using hy
  have dif_105 : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [dif_105]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [dif_105]; exact hyU.2)
    linarith

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
