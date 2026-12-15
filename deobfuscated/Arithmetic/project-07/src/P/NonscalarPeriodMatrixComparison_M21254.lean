module

public import P.EllipticMatrixNotScalarModPrime_M32260
public import P.AdjugateProductOfIntertwining_M86625
public import P.ExistsIntertwinerOfTraceDetEq_M59679
public import P.LowerLeftNeZeroAndTraceSqLtFourDet_M45965
public import P.PrescribedLocalFactorsSmul_M71293
public import P.ModularMatrixBoundOfLargePrime_M48951
public import P.CoeInvMulEqOne_M20169
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace finite_measure_condition_2

private lemma int_cast_zmod_ne_zero_of_pos_lt {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma three_mul_product_le_of_sq_bounds {D x y L : ℤ} (hD : 0 < D) (h_arg_12347 : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [h_arg_12347]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem nonscalar_period_matrix_comparison {p : ℕ} (hp : p.Prime) {l : ℕ}
    (mul_map_div_of_fixed : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : PrescribedLocalFactors A₁ τ₁ τ₁) (hτ₂ : PrescribedLocalFactors A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_loc_23242 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → is_matrix_lift ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have h_loc_16046 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have h_lt_1347 : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ mul_map_div_of_fixed (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have residue_matrix_finset_property : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have h_loc_13317 : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast h_lt_1347
  have h_lt_43 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have h_le_7641 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have h_lt_14 : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (lower_left_ne_zero_and_trace_sq_lt_four_det hs₁ hτ₁).2
  have hd₂ := (lower_left_ne_zero_and_trace_sq_lt_four_det hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have trace_bound_of_entry_bounds : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h_loc_23242, e2] at e1
    have orbit_height : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp orbit_height
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, h_le_4127⟩ := exists_reduced_conjugate_of_fixed_point hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, h_arg_1072⟩ := exists_reduced_conjugate_of_fixed_point hs₂ hτ₂
  obtain ⟨B₁, h_arg_5459⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, h_arg_10746⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, h_loc_6297⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, h_lt_1193⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← h_arg_5459, ← h_loc_6297] at hB₁
  rw [← h_arg_5459] at hc₁ h_le_4127
  rw [← h_arg_10746, ← h_lt_1193] at hB₂
  rw [← h_arg_10746] at hc₂ h_arg_1072
  rw [hA₁] at h_le_4127
  rw [hA₂] at h_arg_1072
  have h_loc_15801 : B₁.det = l := by
    rw [h_arg_5459, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have h_loc_12202 : B₂.det = l := by
    rw [h_arg_10746, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have h_loc_15845 : B₁.trace = A₁.trace := by
    rw [h_arg_5459, Matrix.trace_mul_cycle, coe_inv_mul_eq_one, Matrix.one_mul]
  have h_loc_19164 : B₂.trace = A₂.trace := by
    rw [h_arg_10746, Matrix.trace_mul_cycle, coe_inv_mul_eq_one, Matrix.one_mul]
  have hG₁ : PrescribedLocalFactors (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [h_loc_6297]
    exact prescribed_local_factors_smul_1 g₁ τ₁
  have hH₂ : PrescribedLocalFactors ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [h_lt_1193]
    have h := prescribed_local_factors_smul_1 g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have h_exists_7 : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, PrescribedLocalFactors Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      conjugation_eq_of_matrix_relation g₁ g₂ (by rw [h_arg_5459] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact PrescribedLocalFactors.mul hH₂ (PrescribedLocalFactors.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, PrescribedLocalFactors B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have h_loc_3367 : B₁.trace = B₂.trace := h_loc_15845.trans (trace_bound_of_entry_bounds.trans h_loc_19164.symm)
  have h_loc_11401 : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := h_loc_3367
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have h_loc_14991 : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := h_loc_15801.trans h_loc_12202.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have height_bound_prod : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * h_loc_11401 - h_loc_14991
  rcases mul_eq_zero.mp height_bound_prod with h | h
  ·
    have exi_115 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', h_arg_150, h_arg_3445, h_arg_822⟩ :=
      exists_intertwiner_of_trace_det_eq (h_loc_15801.trans h_loc_12202.symm) h_loc_3367 exi_115 hc₁
    obtain ⟨Y, h_le_2627, h_mem_956, h_loc_6356⟩ := h_exists_7 (M := A₂) h_arg_3445 (by rw [← h_arg_10746]; exact h_arg_150)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_loc_6356]
      exact three_mul_product_le_of_sq_bounds h_arg_3445.1 h_arg_822 h_le_4127 h_arg_1072
    obtain ⟨X₀, h_arg_13200, ⟨c, -, hc⟩, h_arg_11642⟩ :=
      period_matrix_intertwining hp h_lt_14 hA₁ hd₁ hτ₁ h_le_2627 h3 h_mem_956 hψ h_loc_23242
    exact ⟨X₀, h_arg_13200, fun k val_151 hk =>
      modular_matrix_bound_of_large_prime hp hl val_151 (residue_matrix_finset_property k hk) h_arg_13200.1 (Or.inr ⟨⟨c, hc⟩, h_arg_11642⟩)⟩
  ·
    have exi_115 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have h_loc_3613 : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, h_loc_15801, h_loc_12202]
      norm_num
    have h_loc_2228 : B₁.trace = B₂.adjugate.trace := by
      rw [h_loc_3367, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', h_arg_150, h_arg_3445, h_arg_822⟩ := exists_intertwiner_of_trace_det_eq h_loc_3613 h_loc_2228 exi_115 hc₁
    obtain ⟨Y, h_le_2627, h_mem_956, h_loc_6356⟩ := h_exists_7 (M := A₂.adjugate) h_arg_3445
      (by rw [← adjugate_conjugation, ← h_arg_10746]; exact h_arg_150)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_loc_6356]
      refine three_mul_product_le_of_sq_bounds h_arg_3445.1 h_arg_822 h_le_4127 ?_
      simpa [Matrix.adjugate_fin_two] using h_arg_1072
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := int_cast_zmod_ne_zero_of_pos_lt (by norm_num) (by linarith)
      exact_mod_cast this
    have h_loc_983 : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix h_mem_956
      rw [map_mul, map_mul, RingHom.map_adjugate, adjugate_eq_trace_smul_sub] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [det_twice_sub_trace_smul]
      have h_loc_6688 : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have h_loc_17044 : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [h_loc_6688, h_loc_17044, hA₂]
      have := int_cast_zmod_ne_zero_of_pos_lt (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have h_loc_2977 := Matrix.adjugate_product_of_intertwining h2 hψ h_loc_23242 h_loc_983 hB
    exact ⟨Y, h_le_2627, fun k val_151 hk =>
      modular_matrix_bound_of_large_prime hp hl val_151 (residue_matrix_finset_property k hk) h_le_2627.1 (Or.inl ⟨h_loc_2977, h3⟩)⟩

end finite_measure_condition_2
