import P.BoundedIntegralFrame_M67895

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

def witt_root_ceiling_bounds (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def weighted_polynomial_height {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def mutual_substitution_inverse_mod_order {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, polynomial_congruence m (aeval Φ (aeval G η)) η ∧ polynomial_congruence m (aeval G (aeval Φ η)) η

def repeated_integral_tuple_data_nonempty : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, ring_element_condition_1 m x → ∃ P, polynomial_congruence m (taylor_hom_subst s P) (C x) ∧ integral_polynomial_growth_condition ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (AdaptedUnimodularMatrix (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def exists_bounded_divisible_integral_family : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * degree_exponential_bound F * house (Δ : F) ≤ G → ∃ b, integral_basis_bound b G ∧ ∀ i, Δ ∣ b i
def bounded_integral_family_avoiding_small_integers : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * matrix_height_constant F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * inp_100 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    BoundedIntegralFrame s ℓ (2 * 10 ^ 6 * inp_100 F ^ 2 * (matrix_height_constant F + Real.log (K + 1)))

def polynomial_criterion_of_matrix_derivation_degree : Prop := exists_house_bounded_integral_lifts → derivation_condition_3 → bounded_integral_lifts_of_frame_change → bounded_integral_family_avoiding_small_integers
def arithmetic_polynomial_of_height_specialization : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → arithmetic_polynomial_hypothesis_1
def arithmetic_polynomial_lifting : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → bounded_taylor_linear_coordinate_lift
def arithmetic_polynomial_specialization : Prop := maximal_ideal_generators_of_mem_prime → arithmetic_polynomial_bound_28
def arithmetic_matrix_of_polynomial_conditions : Prop := arithmetic_polynomial_bound_28 → arithmetic_polynomial_reduction_2
def arithmetic_polynomial_approximation : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → arithmetic_polynomial_hypothesis_1 → bounded_taylor_linear_coordinate_lift → arithmetic_polynomial_reduction_2 → bounded_taylor_congruent_replacement
def arithmetic_polynomial_interpolation : Prop := number_field_polynomial_height_condition_5 → arithmetic_polynomial_compatibility_1
def polynomial_conclusion_of_elimination_compat : Prop := number_field_polynomial_height_condition_5 → bounded_taylor_congruent_replacement → arithmetic_polynomial_compatibility_1 → arithmetic_polynomial_conclusion
def glued_residue_number_field_polynomial_hypothesis : Prop := bounded_integral_family_avoiding_small_integers → number_field_polynomial_height_condition_5 → arithmetic_polynomial_conclusion → repeated_integral_tuple_data_nonempty → arithmetic_matrix_condition_4
def arithmetic_polynomial_condition_89 : Prop := different_smul_kaehler_d_eq_zero → exists_taylor_substitution_congruent → dedekind_specialization_condition_2
def number_field_polynomial_condition_23 : Prop := different_smul_kaehler_d_eq_zero → has_prime_decomposition

end w_arith.AllDegreesForm_1
