import P.ValuationPowDegreeLeOfTotalDegreeLe_M85510

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Defs
variable (p : ℕ) [Fact p.Prime]
def compare_local_sections : MvPolynomial (Fin 2) (padic_matrix_set_transform p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
def linear_independence_of_constants_field (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def hypersurface_of_finite_trdeg (B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * linear_independence_of_constants_field x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def monodromy_valuation_condition_1 (B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def filtered_moments {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (padic_matrix_set_transform p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_filtration_1 p _ _ 1 D ⊓ weight_filtration_1 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev AdmissiblePolynomialFamily (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev SevenIndexConstraint (r : ℕ) : Type := Fin 2 ⊕ AdmissiblePolynomialFamily r × Fin 5
namespace AdmissiblePolynomialFamily
variable {r : ℕ} (f : AdmissiblePolynomialFamily r)
def valuation_comparison_of_linear_forms : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def weighted_norm_mul_le : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def thr_101 (i : Fin 5) : MvPolynomial (SevenIndexConstraint r) ℤ := X (.inr (f, i))
def exists_level_three_translate : MvPolynomial (SevenIndexConstraint r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.valuation_comparison_of_linear_forms
def snd : MvPolynomial (SevenIndexConstraint r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.valuation_comparison_of_linear_forms
def exists_adjoin_coeffs_of_valuation_cover : MvPolynomial (SevenIndexConstraint r) ℤ := if f.shift then f.thr_101 3 else 1
def top : MvPolynomial (SevenIndexConstraint r) ℤ := if f.shift then f.thr_101 3 * f.exists_level_three_translate - f.thr_101 4 * f.snd else f.exists_level_three_translate
def rational_shadow_estimate : MvPolynomial (SevenIndexConstraint r) ℤ :=
  (f.thr_101 2 * f.top) ^ f.e - f.thr_101 0 ^ f.k * (f.thr_101 1 * (f.exists_adjoin_coeffs_of_valuation_cover * f.snd)) ^ f.e
def gram_form_eq_quadratic_of_sum : Fin 6 → MvPolynomial (SevenIndexConstraint r) ℤ := ![f.exists_level_three_translate, f.snd, f.top, f.thr_101 0, f.thr_101 1, f.thr_101 2]
def coordinate_growth_bound : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.weighted_norm_mul_le 0, f.weighted_norm_mul_le 1, f.weighted_norm_mul_le 2]
def lead : MvPolynomial (SevenIndexConstraint r) ℤ := f.exists_adjoin_coeffs_of_valuation_cover ^ 2 * f.thr_101 2 ^ f.e * f.top ^ (f.e - 1)
def weighted_norm_degree_bound : ℕ := (if f.shift then 14 else 0) + f.e * f.weighted_norm_mul_le 2 + (f.e - 1) * f.coordinate_growth_bound 2
def six_coordinate_weight (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure WeightedOrderConstraints (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  local_exponent_sum_sub_correction : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end AdmissiblePolynomialFamily
def weighted_norm_mul_le (r : ℕ) : SevenIndexConstraint r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.weighted_norm_mul_le x.2
def iterated_square_bound (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def polynomial_relation_condition_84 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (compare_local_sections p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (compare_local_sections p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def multivariate_polynomial_bound_9 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (c : padic_matrix_set_transform p), c ≠ 0 ∧
  (∀ i, monodromy_valuation_condition_1 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * compare_local_sections p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def The_100 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (padic_matrix_set_transform p),
  (∀ i v, monodromy_valuation_condition_1 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (a b : WittVector p S) i v,
    hypersurface_of_finite_trdeg (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = hypersurface_of_finite_trdeg (B i 0) (A i 0) a b) ∧
  ∀ a b : witt_vector_ring p, IsUnit (a * b * (a + b)) → ∃ i, hypersurface_of_finite_trdeg (B i 0) (A i 0) a b ≠ 0
def is_squarefree_specialization : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : NormalizedMomentBounds p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → padic_polynomial_hom p 2 Λ * P ∈ weight_filtration_1 p _ _ 1 D →
  padic_polynomial_hom p 2 Λ * P ∈ filtered_moments p w g m o D E V ⊔ witt_coordinate_span_1 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  weighted_moment_condition p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def logarithmic_height_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : AdmissiblePolynomialFamily r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)), p ≠ 2 → f.e < p → monodromy_valuation_condition_1 B A → (∀ v, f.WeightedOrderConstraints (o v) (G v)) →
  hypersurface_of_finite_trdeg B A (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 3 ∧
  padic_polynomial_hom p 2 f.lead * hypersurface_of_finite_trdeg B A (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (iterated_square_bound r) ⊓
    (filtered_moments p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o (iterated_square_bound r) (f.weighted_norm_degree_bound + 5 / 2 + 1 / (2 * p))
      (fun v => f.six_coordinate_weight (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ witt_coordinate_span_1 p 2 (iterated_square_bound r) AdmissiblePolynomialFamily.rational_shadow_estimate)
def exists_bounded_singular_etale_chart : Prop := ∀ (r T k : ℕ) (f : AdmissiblePolynomialFamily r), 0 < T → 50 * T * iterated_square_bound r ≤ k →
  (∀ l, 0 < weighted_norm_mul_le r l ∧ weighted_norm_mul_le r l ≤ k) ∧ (∃ D, IsForm_1 k (weighted_norm_mul_le r) f.rational_shadow_estimate D) ∧
  IsForm_1 k (weighted_norm_mul_le r) (f.lead ^ T) (T * f.weighted_norm_degree_bound) ∧
  (∀ s, (f.gram_form_eq_quadratic_of_sum s).totalDegree ≤ 2 ∧ (f.gram_form_eq_quadratic_of_sum s).IsWeightedHomogeneous (weighted_norm_mul_le r) (f.coordinate_growth_bound s)) ∧
  ∀ ψ : Fin 6 → Fin (T * iterated_square_bound r + 1),
    IsForm_1 k (weighted_norm_mul_le r) (∏ s, f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.coordinate_growth_bound s)

def polynomial_evaluation_condition_8 : Prop := polynomial_relation_condition_84 → multivariate_polynomial_bound_9
def substitution_of_integral_polynomial_tests : Prop := polynomial_relation_condition_84 → multivariate_polynomial_bound_9 → The_100
def fixed_degree_log_reduction : Prop := polynomial_relation_condition_84 → logarithmic_height_condition

end w_arith.Flat.LieFactorIsomorphism
