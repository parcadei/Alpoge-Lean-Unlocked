module
public import P.EffectiveCosetBound_M43313

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial

def multivariate_polynomial_condition_16 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : CosetPolynomialFamily ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (coset_coordinate_polynomial s z y b a).IsHomogeneous s.m

def multiindex_polynomial_bound : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : CosetPolynomialFamily ρ), s.coset_polynomial_condition g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, Tangent_1 ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → augmented_minor z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def multivariate_degree_condition_15 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : CosetPolynomialFamily ρ), s.coset_polynomial_condition g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    projective_monomial_coordinate_var r j * rename Sum.inl g * sum_variables_witt_coordinate_lift n b * augmented_minor (sum_variables_witt_coordinate_lift n) universal_witt_coordinates I ∈
      (indexed_equation_ideal s n b).radical

def multivariate_polynomial_principle_3 : Prop := multiindex_polynomial_bound → multivariate_degree_condition_15

def sharp_mordell_count_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : CosetPolynomialFamily ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      projective_monomial_coordinate_var r j * rename Sum.inl g * sum_variables_witt_coordinate_lift n b * augmented_minor (sum_variables_witt_coordinate_lift n) universal_witt_coordinates I ∈
        (indexed_equation_ideal s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent_1 ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → augmented_minor z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (coset_coordinate_polynomial s z y b))

def local_absolute_value_bound_5 : Prop := polynomial_filtration_condition_6 → sharp_mordell_count_condition_1

def multivariate_coefficient_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : CosetPolynomialFamily ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, Tangent_1 ρ z (y j)) →
    (∀ a, coset_coordinate_polynomial s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (coset_coordinate_polynomial s z y b a)) ∧
      ∀ p, coordinate_minor_polynomial_1 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (coordinate_minor_polynomial_1 z y p)

end w_arith.AmpleCotangent_1.PolynomialHeights
