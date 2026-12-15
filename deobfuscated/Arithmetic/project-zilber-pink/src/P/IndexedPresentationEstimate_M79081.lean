module
public import P.RationalUltrascale_M24752
public import P.ExistsPrimeRichInterval_M99208

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

theorem indexed_polynomial_family_parameter_condition.complex_realization_condition.indexed_presentation_estimate {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.complex_realization_condition Y ζ) (hζ : ζ ≤ ζ') :
    ω.complex_realization_condition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

theorem exists_bounded_prime_filtration_1 :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → 4 / ζ + 8 ≤ x →
      ∃ (ω : indexed_polynomial_family_parameter_condition) (lo : ℕ), x - 1 ≤ lo ∧ (lo : ℝ) ≤ 4 * x ∧ ω.complex_realization_condition lo ζ ∧
        ω.BoundedFiltration lo (2 * lo) ∧ ζ * x / 40 ≤ ω.Λ := by
  classical
  obtain ⟨x₁, hx₁⟩ := exists_prime_rich_interval
  refine ⟨x₁, fun x hx ζ prime_measure_eq_1 hζ1 h_loc_21660 => ?_⟩
  have h_lt_696 : 0 < 4 / ζ := div_pos (by norm_num) prime_measure_eq_1
  have h_le_3716 : 8 ≤ x := by linarith
  obtain ⟨Y, h_mem_1802, h_loc_18941⟩ := hx₁ x hx (ζ / 2) (half_pos prime_measure_eq_1) (by linarith) ∅
    (by simp only [Finset.filter_empty, Finset.sum_empty]; linarith)
  obtain ⟨h_loc_9271, h_lt_904⟩ := h_mem_1802
  set I := Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + ζ / 2)⌋₊ with hI
  set S : Finset Nat.Primes := I.subtype Nat.Prime with hS
  set Λ : ℝ := ∑ P ∈ S, Real.log ((P : ℕ) : ℝ) with hΛ
  have h_loc_2605 : ∑ p ∈ I with (p.Prime ∧ p ∉ (∅ : Finset ℕ)), Real.log p = Λ := by
    have hsub := Finset.sum_subtype_eq_sum_filter (s := I) (fun p : ℕ => Real.log (p : ℝ)) (p := Nat.Prime)
    have hf : (I.filter fun p => p.Prime ∧ p ∉ (∅ : Finset ℕ)) = I.filter Nat.Prime :=
      Finset.filter_congr (fun p _ => by simp)
    rw [hf, hΛ, hS]
    exact hsub.symm
  have h_lt_1291 : 0 < Λ := by
    have : 0 < ζ / 2 * x / 20 := div_pos (mul_pos (half_pos prime_measure_eq_1) (by linarith)) (by norm_num)
    linarith
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  have h_mem_2308 : ∀ P ∈ S, ⌈Y⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊Y * (1 + ζ / 2)⌋₊ := by
    intro P hP
    rw [hS] at hP
    have h1 : (P : ℕ) ∈ I := (Finset.mem_subtype (p := Nat.Prime) (s := I) (a := P)).1 hP
    exact Finset.mem_Icc.1 h1
  have h_mem_1528 : 0 ≤ Y := by linarith
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have h_loc_8890 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one h_mem_1528
  have hc1 : 1 ≤ ⌈Y⌉₊ := by
    have : (0 : ℝ) < ⌈Y⌉₊ := by linarith
    exact_mod_cast this
  have hlo : (((⌈Y⌉₊ - 1 : ℕ)) : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  let ω : indexed_polynomial_family_parameter_condition :=
    { S := S
      w := fun P => if P ∈ S then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      lambda_pos := h_lt_1291
      seven_le_mem := by
        intro P hP
        have h1 : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (h_mem_2308 P hP).1
        have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h7
      nonneg := by
        intro P
        by_cases hP : P ∈ S
        · simp only [hP, if_true]
          exact div_nonneg (exh_100 P) h_lt_1291.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      sum_fiber_eq_sum_sigma := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lt_1291.ne']
      weighted_value_le_log_bound := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  refine ⟨ω, ⌈Y⌉₊ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]; linarith
  · rw [hlo]; linarith
  · intro P hP
    have hP' := h_mem_2308 P hP
    refine ⟨by omega, ?_⟩
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg h_mem_1528 (by linarith))
    have hle_118 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have h_le_1243 : 4 + 8 * ζ ≤ Y * ζ := by
      have h1 : (4 / ζ + 8) * ζ ≤ Y * ζ := mul_le_mul_of_nonneg_right (by linarith) prime_measure_eq_1.le
      have h2 : (4 / ζ + 8) * ζ = 4 + 8 * ζ := by field_simp
      linarith
    rw [hlo]
    nlinarith [mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ 1 + ζ)]
  · intro P hP
    have hP' := h_mem_2308 P hP
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg h_mem_1528 (by linarith))
    have hle_118 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have h_loc_5595 : (⌈Y⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP'.1
    rw [hlo]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hζ1 h_mem_1528]
  · show ζ * x / 40 ≤ Λ
    linarith

end com_125
