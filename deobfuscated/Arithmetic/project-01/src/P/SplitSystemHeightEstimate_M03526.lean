import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open Fintype (card)

namespace polynomial_divisibility_condition_2

theorem card_polynomial_variables_le {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (polynomial_variable_type_1 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [polynomial_variable_type_1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem split_system_height_estimate (hL : bombieri_lang_height_conjecture_1) (hF : bounded_mul_prod_pow_sub) (hU : quadratic_polynomial_bound)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : SplitIndexSystem s r φ} {𝓛 : PointedFieldExtension (Fin s) r}
    (hP : split_system_bounds D W T θ e t g P 𝓛) (k : polynomial_variable_type_1 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded_1 b a) : Bounded_1 (b + 9 * (g + 2) ^ 7) (exists_affine_germ_fraction P 𝓛 g k a) := by
  have hc : card (polynomial_variable_type_1 s r φ) ≤ (g + 2) ^ 3 :=
    card_polynomial_variables_le (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (split_index_polynomial P 𝓛) a (place_degree_bound g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (polynomial_variable_type_1 s r φ) * (place_degree_bound g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (place_degree_bound g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_loc_14860 : (g + 2) ^ 3 * (place_degree_bound g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [place_degree_bound]; ring
  omega

theorem ten_mul_seventh_pow_le (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end polynomial_divisibility_condition_2

open polynomial_divisibility_condition_2 in
theorem polynomial_divisibility_1 : polynomial_divisibility_condition_2 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlo_156 := ten_mul_seventh_pow_le g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded_1 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ polynomial_index_family s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := split_system_height_estimate hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : exists_affine_germ_fraction P 𝓛 g (fun _ => 0) 1 = exists_denominator_of_polynomial_relation P 𝓛 g := by
      simp [exists_affine_germ_fraction, exists_denominator_of_polynomial_relation]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := split_system_height_estimate hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end w_arith.FixedDegree_1
