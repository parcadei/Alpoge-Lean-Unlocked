module
public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma padic_dvd_int_cast_iff {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma valuation_eq_of_exact_divisibility_1 {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma prime_dvd_of_one_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma is_model_of_integral_variable_change (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOf_1 (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem weierstrass_integral_model_criterion : integral_model_condition_4 := by
  intro h_arg_3653 formHeight_1 hAdd W p _ hΔ stable_subspace_of_commuting_span f hf
  obtain ⟨C, κ, hu, hκ⟩ := formHeight_1 W p hΔ stable_subspace_of_commuting_span
  have h_loc_21985 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have h_ne_zero_64 : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_loc_17820 := h_arg_3653 p _ hE _ κ (is_model_of_integral_variable_change W C) hκ
  rw [← hf] at h_loc_17820
  have h_loc_22085 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [h_loc_21985, padic_dvd_int_cast_iff]
  have h_loc_13618 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [h_ne_zero_64, padic_dvd_int_cast_iff]
  by_cases hI : ∃ n, κ = .h_arg_4673 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have wed_100 := valuation_eq_of_exact_divisibility_1 h₁ h₂
    simp only [SzpiroCase.reduction_multiplicity] at h_loc_17820
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_loc_1467 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using h_loc_22085.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h h_loc_1467, fun h ↦ absurd h h_loc_1467⟩
    · have h_loc_1467 : (p : ℤ) ∣ W.Δ := h_loc_22085.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (h_loc_13618.2 h)
      exact ⟨fun h ↦ absurd h_loc_1467 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have h_loc_10200 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [h_loc_21985]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ h_loc_10200 hκ hI
    have h_loc_1467 : (p : ℤ) ∣ W.Δ := h_loc_22085.1 (prime_dvd_of_one_le_valuation h_loc_10200 (by omega))
    exact ⟨fun h ↦ absurd h_loc_1467 h, fun _ h ↦ absurd (h_loc_13618.1 hc) h, fun _ _ ↦ by omega⟩

end Corollaries_1
