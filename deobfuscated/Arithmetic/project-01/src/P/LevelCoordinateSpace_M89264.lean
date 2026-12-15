module
public import P.ThetaCoordinatePair_M33885
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

abbrev level_coordinate_space (g M : ℕ) : Type :=
  (Der_100 g M ⊕ Der_100 g M) ⊕ (Der_100 g M × Fin g)

def theta_coordinate_derivative (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => the_102 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def level_theta_coordinates (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    level_coordinate_space g M → ℂ :=
  Sum.elim (theta_coordinate_pair_1 M τ z) fun p => theta_coordinate_derivative M τ z p.1 p.2

def level_coordinate_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (z : Fin g → ℂ) :
    level_coordinate_space g M → ℂ :=
  Sum.elim (theta_coordinate_pair M τ σ ε z) fun p => ε p.1 * theta_coordinate_derivative M τ z (σ p.1) p.2

def positive_level_polynomial_condition_1 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ Q : MvPolynomial (level_coordinate_space g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z, eval (level_theta_coordinates M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ' → ∀ z : Fin g → ℂ,
        eval (level_coordinate_function M τ' σ (rank_condition_coefficient M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def frame_vanishing_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), positive_level_polynomial_condition_1 g M hM → intermediate_field_level_condition g M hM

def to_rank_index : level_coordinate_space g M → Der_100 g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def level_coordinate_flag : level_coordinate_space g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev monomial_index_type (m : level_coordinate_space g M →₀ ℕ) : Type :=
  Σ x : level_coordinate_space g M, Fin (m x)

def rational_lattice_shift {m : level_coordinate_space g M →₀ ℕ} (n : monomial_index_type m → Fin g → ℤ) (s : monomial_index_type m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((to_rank_index s.1).1 j : ℕ) : ℚ) / M

def rational_gram_matrix {m : level_coordinate_space g M →₀ ℕ} (n : monomial_index_type m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => rational_lattice_shift n s j * rational_lattice_shift n s k

def monomial_frequency {m : level_coordinate_space g M →₀ ℕ} (n : monomial_index_type m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if level_coordinate_flag s.1 then rational_lattice_shift n s else 0

def monomial_lattice_weight {m : level_coordinate_space g M →₀ ℕ} (n : monomial_index_type m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : Der_100 g M × Fin g => rational_lattice_shift n s p.2) s.1

def theta_monomial_term {m : level_coordinate_space g M →₀ ℕ} (n : monomial_index_type m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, rational_lattice_shift n s j * (((to_rank_index s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def theta_monomial_value (m : level_coordinate_space g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : monomial_index_type m → Fin g → ℤ // rational_gram_matrix n = A ∧ monomial_frequency n = v},
    (monomial_lattice_weight n.1 : ℂ) * theta_monomial_term n.1

def evaluate_level_polynomial (Q : MvPolynomial (level_coordinate_space g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * theta_monomial_value m A v

def level_theta_polynomial_expansion (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (level_coordinate_space g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel_1 τ →
    Summable (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z‖) ∧
      HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z)
        (eval (level_theta_coordinates M τ z) Q)

def polynomial_size_condition (g M : ℕ) : Prop :=
  0 < M → ∀ (m : level_coordinate_space g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    theta_monomial_value m A v ∈ coefficient_field M ∧
      (theta_monomial_value m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def bounded_polynomial_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ (Q : MvPolynomial (level_coordinate_space g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), Siegel_1 τ' →
      HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2) * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ' z)
        (eval (level_coordinate_function M τ' σ (rank_condition_coefficient M k) z) (Q.map (φ : ℂ →+* ℂ)))

def theta_transformation_condition_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), level_theta_polynomial_expansion g M → polynomial_size_condition g M →
    genus_polynomial_condition g → bounded_polynomial_condition g M hM → positive_level_polynomial_condition_1 g M hM

end w_arith.AbelianHeights_1
