import P.AdmissibleVertexLabels_M47063
import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

section
variable {ι κ : Type} {s : ℕ}

def indexed_variable_family (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def augmented_variable_weight_1 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : augmented_variable_index ι Unit s → ℝ := augmented_variable_weight n k τ (indexed_variable_family u)

def block_coordinate_index_1 (s : ℕ) (j : ℕ) : augmented_variable_index ι Unit s := determinant_equations_of_special_linear s j ()

def weighted_homogenization {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (augmented_variable_index ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeight_1 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    base_or_paired_fiber_index κ Unit s → MvPolynomial (augmented_variable_index ι Unit s) R
  | Sum.inl i => weighted_homogenization (exists_integral_lift_of_integer n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (augmented_variable j f 0) * X (augmented_variable j f 1),
      X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1] : Fin 2 → MvPolynomial (augmented_variable_index ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def exists_polynomial_gl_curve_of_nilpotent (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def indexed_integral_expression (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def augmented_coordinates (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : augmented_variable_index ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ exists_polynomial_gl_curve_of_nilpotent q (z (u j)),
      (q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def augmented_exponents (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : augmented_variable_index ι Unit s → ℕ
  | Sum.inl l => polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => polynomial_size_bound_of_real_parameter n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![exists_polynomial_gl_curve_of_nilpotent q (z (u j)), polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j), exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1,
      polynomial_size_bound_of_real_parameter n k q J + 1] : Fin 4 → ℕ) a

def weighted_polynomial_index (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a
end Field

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
