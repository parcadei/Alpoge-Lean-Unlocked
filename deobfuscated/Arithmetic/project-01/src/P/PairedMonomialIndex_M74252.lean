module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

abbrev paired_monomial_index (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) : Type :=
  Σ x : Der_100 g M ⊕ Der_100 g M, Fin (m x)

def underlying_derivation_index {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (s : paired_monomial_index m) : Der_100 g M :=
  Sum.elim id id s.1

def rational_lattice_coordinate {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) (s : paired_monomial_index m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((underlying_derivation_index s).1 j : ℕ) : ℚ) / M

def rational_matrix_of_vectors {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => rational_lattice_coordinate n s j * rational_lattice_coordinate n s k

def theta_frequency {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then rational_lattice_coordinate n s else 0

def paired_monomial_phase {m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ}
    (n : paired_monomial_index m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, rational_lattice_coordinate n s j * (((underlying_derivation_index s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def paired_monomial_value (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : paired_monomial_index m → Fin g → ℤ // rational_matrix_of_vectors n = A ∧ theta_frequency n = v},
    paired_monomial_phase n.1

def period_matrix_value_1 (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * paired_monomial_value m A v

def period_quadratic_phase (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def level_coordinate_values (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (theta_value_at_level M τ) fun c => the_102 M τ z c

def left_multi_degree (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def right_multi_degree (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def paired_polynomial_transform (d e : ℕ) (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => left_multi_degree m = d ∧ right_multi_degree m = e),
    monomial m (P.coeff m)

def uniform_polynomial_condition_8 (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ,
    P ∈ rank_relation_ideal g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      Siegel_1 τ → eval (level_coordinate_values M τ z) (paired_polynomial_transform d e P) = 0

def bounded_polynomial_condition_1 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : paired_monomial_index m → Fin g → ℤ | rational_matrix_of_vectors n = A}

def level_monomial_series_expansion (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel_1 τ →
    Summable (fun n : paired_monomial_index m → Fin g → ℤ =>
        ‖paired_monomial_phase n * period_quadratic_phase (rational_matrix_of_vectors n) (theta_frequency n) τ z‖) ∧
      HasSum (fun n : paired_monomial_index m → Fin g → ℤ =>
          paired_monomial_phase n * period_quadratic_phase (rational_matrix_of_vectors n) (theta_frequency n) τ z)
        (eval (level_coordinate_values M τ z) (monomial m 1))

def uniform_dimension_condition (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel_1 τ →
    Summable (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖period_matrix_value_1 P TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z‖) ∧
      HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          period_matrix_value_1 P TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z)
        (eval (level_coordinate_values M τ z) P)

def uniform_dimension_of_bounded_and_level : Prop :=
  ∀ g M : ℕ, bounded_polynomial_condition_1 g M → level_monomial_series_expansion g M → uniform_dimension_condition g M

def polynomial_degree_condition_111 : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def genus_polynomial_condition (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ TorsionActionCompatibility, c TorsionActionCompatibility ≠ 0 → TorsionActionCompatibility.1.IsSymm ∧ (∀ j k, ((D : ℚ) * TorsionActionCompatibility.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * TorsionActionCompatibility.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel_1 τ →
      Summable (fun TorsionActionCompatibility => ‖c TorsionActionCompatibility * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z‖) ∧
        HasSum (fun TorsionActionCompatibility => c TorsionActionCompatibility * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z) 0) →
    c = 0

def genus_polynomial_of_degree_condition : Prop :=
  polynomial_degree_condition_111 → ∀ g : ℕ, genus_polynomial_condition g

def polynomial_family_hypothesis : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def nat_pair_condition_1 (g M : ℕ) : Prop :=
  bounded_polynomial_condition_1 g M → 0 < M →
    ∀ (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), paired_monomial_value m A v ∈ coefficient_field M ∧
      (paired_monomial_value m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def positive_level_polynomial_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  bounded_polynomial_condition_1 g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (paired_monomial_value m A v) =
        (∏ x ∈ m.support, Sum.elim (rank_condition_coefficient M k) (rank_condition_coefficient M k) x ^ m x) *
          paired_monomial_value (m.mapDomain (Sum.map σ σ)) A v

def polynomial_condition_at_level (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      period_matrix_value_1 (theta_polynomial_hom σ (rank_condition_coefficient M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (period_matrix_value_1 P A v)

def uniform_level_condition_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), bounded_polynomial_condition_1 g M → positive_level_polynomial_condition g M hM →
    polynomial_condition_at_level g M hM

def polynomial_dimension_condition_5 (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
    paired_polynomial_transform d e (theta_polynomial_hom σ ε (P.map (φ : ℂ →+* ℂ))) =
      theta_polynomial_hom σ ε ((paired_polynomial_transform d e P).map (φ : ℂ →+* ℂ))

def positive_level_of_polynomial_dimension : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), uniform_polynomial_condition_8 g M → bounded_polynomial_condition_1 g M →
    uniform_dimension_condition g M → genus_polynomial_condition g → nat_pair_condition_1 g M →
    polynomial_condition_at_level g M hM → polynomial_dimension_condition_5 g M → positive_level_condition_3 g M hM

def genus_level_of_polynomial_family : Prop :=
  ∀ g M : ℕ, uniform_polynomial_condition_8 g M → bounded_polynomial_condition_1 g M →
    uniform_dimension_condition g M → genus_polynomial_condition g → nat_pair_condition_1 g M →
    polynomial_family_hypothesis → genus_level_condition_1 g M

end w_arith.AbelianHeights_1
