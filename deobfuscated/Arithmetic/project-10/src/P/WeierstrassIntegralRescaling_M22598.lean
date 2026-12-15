module

public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma exists_integer_mod_prime_six (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p]) ^ 6} :=
  ⟨PadicInt.appr x 6, by simpa using PadicInt.appr_spec 6 x⟩

private lemma pow_dvd_of_padic_congruence {x : ℤ_[p]} {y : ℤ} {i : ℕ} (hi : i ≤ 6)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6}) x = Ideal.Quotient.mk _ (y : ℤ_[p]))
    (hx : (p : ℤ_[p]) ^ i ∣ x) : (p : ℤ) ^ i ∣ y := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  have hxy := (pow_dvd_pow _ hi).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  simpa using dvd_sub hx hxy

private lemma exists_integral_change_with_weighted_divisibility {W : WeierstrassCurve ℤ}
    {r s t : ℤ_[p]} (h : HasCoefficientOrders_1
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧ (p : ℤ) ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧ (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨r₀, hr⟩ := exists_integer_mod_prime_six r
  obtain ⟨s₀, hs⟩ := exists_integer_mod_prime_six s
  obtain ⟨t₀, ht⟩ := exists_integer_mod_prime_six t
  have is_unit_of_matrix_base_change :
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) =
      (((⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W).baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) := by
    simp only [baseChange, ← map_variableChange]
    congr 1
    ext
    · simp
    · exact Ideal.Quotient.eq.mpr (by simpa using hr)
    · exact Ideal.Quotient.eq.mpr (by simpa using hs)
    · exact Ideal.Quotient.eq.mpr (by simpa using ht)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ⟨⟨1, r₀, s₀, t₀⟩, rfl,
    by simpa using pow_dvd_of_padic_congruence (by norm_num) (congrArg a₁ is_unit_of_matrix_base_change) h₁,
    pow_dvd_of_padic_congruence (by norm_num) (congrArg a₂ is_unit_of_matrix_base_change) h₂,
    pow_dvd_of_padic_congruence (by norm_num) (congrArg a₃ is_unit_of_matrix_base_change) h₃,
    pow_dvd_of_padic_congruence (by norm_num) (congrArg a₄ is_unit_of_matrix_base_change) h₄,
    pow_dvd_of_padic_congruence le_rfl (congrArg a₆ is_unit_of_matrix_base_change) h₆⟩

private lemma exists_rescaled_integral_model {W : WeierstrassCurve ℤ} (h₁ : (p : ℤ) ∣ W.a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ W.a₂) (h₃ : (p : ℤ) ^ 3 ∣ W.a₃) (h₄ : (p : ℤ) ^ 4 ∣ W.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ W.a₆) :
    ∃ (W₁ : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W₁.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = (p : ℤ) ^ 12 * W₁.Δ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, h_loc_21644⟩ := h₆
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨Units.mk0 (p : ℚ) hp, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;> simp [variableChange_def, baseChange, hc₁, hc₂, hc₃, hc₄, h_loc_21644] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, hc₁, hc₂, hc₃, hc₄, h_loc_21644]
    ring

private lemma integral_rescaling_of_variable_change {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℤ) (hu : C.u = 1) (h₁ : (p : ℤ) ∣ (C • W).a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ (C • W).a₂) (h₃ : (p : ℤ) ^ 3 ∣ (C • W).a₃)
    (h₄ : (p : ℤ) ^ 4 ∣ (C • W).a₄) (h₆ : (p : ℤ) ^ 6 ∣ (C • W).a₆) : ¬ IsGloballyMinimal_1 W := by
  obtain ⟨W₁, C₁, hW₁, hΔ₁⟩ := exists_rescaled_integral_model h₁ h₂ h₃ h₄ h₆
  have h_loc_12832 : (C • W).Δ = W.Δ := by simp [variableChange_Δ, hu]
  rw [h_loc_12832] at hΔ₁
  intro stable_subspace_of_commuting_span
  have hle := stable_subspace_of_commuting_span (C₁ * C.baseChange ℚ) W₁ (by
    rw [hW₁, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange])
  have eva_108 : W₁.Δ ≠ 0 := by
    rintro h0
    exact hΔ (by rw [hΔ₁, h0, mul_zero])
  have hp1 : (1 : ℤ) < |(p : ℤ) ^ 12| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  rw [hΔ₁, abs_mul] at hle
  exact absurd hle (not_le.2 (lt_mul_of_one_lt_left (abs_pos.2 eva_108) hp1))

theorem weierstrass_integral_rescaling : integral_rescaling_condition := by
  intro h_loc_19368 W p _ hΔ stable_subspace_of_commuting_span
  have h_loc_22085 : (W.baseChange ℤ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  obtain ⟨W', ⟨r, s, t, rfl⟩, ⟨κ, hκ⟩ | h_loc_11950⟩ := h_loc_19368 p _ h_loc_22085
  · exact ⟨⟨1, r, s, t⟩, κ, rfl, hκ⟩
  · obtain ⟨C, hu, h₁, h₂, h₃, h₄, h₆⟩ := exists_integral_change_with_weighted_divisibility h_loc_11950
    exact absurd stable_subspace_of_commuting_span (integral_rescaling_of_variable_change hΔ C hu h₁ h₂ h₃ h₄ h₆)

end Corollaries_1
