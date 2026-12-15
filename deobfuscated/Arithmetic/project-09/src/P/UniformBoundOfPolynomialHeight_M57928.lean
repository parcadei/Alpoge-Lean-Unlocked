import P.AllDegreesForm_M06600
import P.ExplicitInequalities_M68327
import P.CosetPolynomialFamily_M87410

namespace w_arith.NumberFieldProjectiveHeights
def genus_degree_bound_5 (g : ℕ) : ℕ := ack 12 (g + 5)
def genus_degree_scaled_bound (n : ℕ) : ℕ := n * witt_homogeneous_certificate.finsum_over_fiber_eq_base_add_ite genus_degree_bound_5 n
def degree_mul_lifted_genus_bound (n d : ℕ) : ℕ := n * witt_homogeneous_certificate.lift genus_degree_bound_5 (fun g d => genus_degree_bound_5 (g + d)) n d
end w_arith.NumberFieldProjectiveHeights

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open NumberField Height MvPolynomial Module AmpleCotangent_1

def degree_family_bound (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : CosetPolynomialFamily ρ), s.coset_polynomial_condition g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (witt_homogeneous_certificate.coeffHeight_1 ρ + c * witt_homogeneous_certificate.coeffHeight_1 fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def number_field_polynomial_height_condition_3 : Prop := ∀ evaluation_at_injective_places 𝒟 A B C,
  (witt_homogeneous_certificate.evaluation_bound_condition evaluation_at_injective_places 𝒟 A B C → degree_family_bound 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (NumberFieldTower_5.derivation_scalar_integrality evaluation_at_injective_places 𝒟 A B C → degree_family_bound 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def number_field_polynomial_property_23 : Prop := ∀ c A B C, degree_family_bound c A B C Set.univ → effective_faltings_cosets_2

def number_field_parameter_condition_1 : Prop := Computable genus_degree_scaled_bound ∧ Computable₂ degree_mul_lifted_genus_bound ∧
  degree_family_bound 1 genus_degree_scaled_bound degree_mul_lifted_genus_bound degree_mul_lifted_genus_bound Set.univ

theorem uniform_bound_of_polynomial_height (of : number_field_polynomial_height_condition_3) (named : witt_homogeneous_certificate.ExplicitInequalities_1) (bound : witt_homogeneous_certificate.universal_parameter_bound)
    (h : NumberFieldPolynomials_2.degree_coefficient_bounds genus_degree_bound_5 fun g d => genus_degree_bound_5 (g + d)) :
    degree_family_bound 1 genus_degree_scaled_bound degree_mul_lifted_genus_bound degree_mul_lifted_genus_bound Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end w_arith.NumberFieldProjectiveHeights
