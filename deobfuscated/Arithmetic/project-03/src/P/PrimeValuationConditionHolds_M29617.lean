module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

namespace Corollaries_1.SumProduct_1
open Finset NumberField IsDedekindDomain MvPolynomial w_arith.V.EffectiveForm_1

private lemma valuation_eq_one_of_exponent_zero {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) (h : valuation_pow_degree_le_of_total_degree_le p x = 0) : p.valuation K x = 1 := by
  have h0 : p.valuation K x ≠ 0 := by simpa using hx
  have hl : WithZero.log (p.valuation K x) = 0 := by
    unfold valuation_pow_degree_le_of_total_degree_le at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem prime_valuation_condition_holds_3 : prime_valuation_condition_7 := by
  intro hB G hF g k hg K _ _ hK s t hs ht hex Q hQ
  have hf : Bounded_1 g (X 1 - 1 : MvPolynomial (Fin 2) ℤ) := by
    have h1 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.1 1
    have h2 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.2.1 (-1) (by norm_num)
    have h3 := (hB (Fin 2) (Fin 2) 1 g (X 1) (C (-1))).2.2.2.2.2.1 h1 h2
    have h4 := (hB (Fin 2) (Fin 2) 2 g (X 1 + C (-1)) 0).1 (by omega) h3
    simpa [sub_eq_add_neg] using h4
  rcases hF g k (X 1 - 1) hg hf K hK s 1 t (by simp) (by simp) hs one_ne_zero
    (fun j => ⟨(ht j).1, (ht j).2, by simpa using (ht j).2⟩) with h | h
  · exact absurd h hex
  have hQ' : ∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1 := fun p hp =>
    ⟨valuation_eq_one_of_exponent_zero p hs (hQ p hp).1,
      fun j => valuation_eq_one_of_exponent_zero p (ht j).1 ((hQ p hp).2 j)⟩
  have hE := h Q hQ'
  have hc : ∀ (p : HeightOneSpectrum (𝓞 K)) j,
      Corollaries_1.ArithmeticBasis_1.submodule_le_of_prime_scale (p.valuation K) (t j) (1 * t j) = max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) := by
    intro p j
    simp [Corollaries_1.ArithmeticBasis_1.submodule_le_of_prime_scale, max_self]
    rfl
  simp only [hc] at hE
  have hH : Corollaries_1.ArithmeticBasis_1.number_field_tuple_height s 1 t =
      Height.logHeight₁ s + ∑ j, (Height.logHeight₁ (t j) + 2 * Height.logHeight₁ (t j - 1)) := by
    simp only [Corollaries_1.ArithmeticBasis_1.number_field_tuple_height, Height.logHeight₁_one, one_mul, add_zero]
    congr 1; refine sum_congr rfl fun j _ => by ring
  rw [hH] at hE
  have exists_square_parameter_configuration : ∀ p ∈ Q, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) : ℝ) * log_residue_norm p ≤
      ((∑ j, max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries_1.ArithmeticBasis_1.log_residue_norm p + log_residue_norm p := by
    intro p _
    have hn : (0 : ℝ) ≤ log_residue_norm p := Real.log_natCast_nonneg _
    have hi : ((if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
    have : Corollaries_1.ArithmeticBasis_1.log_residue_norm p = log_residue_norm p := rfl
    rw [this, ← sum_mul]; push_cast at hi ⊢; nlinarith
  calc ∑ p ∈ Q, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) : ℝ) * log_residue_norm p
      ≤ ∑ p ∈ Q, (((∑ j, max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuation_pow_degree_le_of_total_degree_le p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries_1.ArithmeticBasis_1.log_residue_norm p + log_residue_norm p) :=
        sum_le_sum exists_square_parameter_configuration
    _ ≤ _ := by rw [sum_add_distrib]; linarith

end Corollaries_1.SumProduct_1
