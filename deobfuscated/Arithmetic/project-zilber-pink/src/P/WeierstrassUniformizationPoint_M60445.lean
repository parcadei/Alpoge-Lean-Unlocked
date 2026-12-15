module
public import P.SiegelActionOfPeriodRelation_M13323

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Complex

variable {g : ℕ}

def theta_coordinates (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Der_100 g N → ℂ :=
  fun c => the_102 N τ z c

def weierstrass_uniformization_point (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def scaled_period_vector (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • weierstrass_uniformization_point τ p q

def theta_data_equivalent (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ theta_coordinates N τ' z' = κ • theta_coordinates N τ z

def chart_compatible (M N : ℕ) (c c' : Der_100 g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def differential_continuity_condition_9 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Der_100 g N), τ.IsSymm →
    the_102 N τ (z + weierstrass_uniformization_point τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        the_102 N τ z c

def differential_continuity_condition_8 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → period_matrix_relation_2 M τ τ' →
      theta_data_equivalent N τ τ' (scaled_period_vector τ M p q) (scaled_period_vector τ' M p q)

def theta_coordinates_ne_zero : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel_1 τ →
    theta_coordinates N τ z ≠ 0

def theta_equiv_implies_scaled_period_shift : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → Siegel_1 τ →
    theta_data_equivalent N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • weierstrass_uniformization_point τ p q

def differentiable_family_condition_5 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel_1 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (theta_coordinates N τ z) fun j c =>
        fderiv ℂ (fun w => the_102 N τ w c) z (Pi.single j 1)

def uniformization_differentiability_condition : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel_1 τ →
    theta_coordinates N τ z ≠ 0

def smooth_extension_condition : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel_1 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (theta_coordinates N τ z) fun j c =>
        fderiv ℂ (fun w => the_102 N τ w c) z (Pi.single j 1)

def differential_continuity_hypothesis_3 : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Der_100 g N) ℂ), Siegel_1 τ →
      G.IsHomogeneous k → (∀ p q, eval (theta_coordinates N τ (scaled_period_vector τ m p q)) G = 0) →
        ∀ z, eval (theta_coordinates N τ z) G = 0

def differentiable_family_condition_2 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Der_100 g N) ℂ), Siegel_1 τ →
      G.IsHomogeneous k → (∀ p q, eval (theta_coordinates N τ (scaled_period_vector τ m p q)) G = 0) →
        ∀ z, eval (theta_coordinates N τ z) G = 0

def differential_comparison_condition_3 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ y : Der_100 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_coordinates N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_coordinates N τ z

def differential_continuity_condition_23 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' →
      (∀ p q, theta_data_equivalent N τ τ' (scaled_period_vector τ M p q) (scaled_period_vector τ' M p q)) →
        ∀ z, ∃ z', theta_data_equivalent N τ τ' z z'

def continuous_derivative_condition_8 : Prop :=
  differentiable_family_condition_2 → theta_coordinates_ne_zero → differential_comparison_condition_3 → differential_continuity_condition_23

def exists_differentiable_theta_data_lift : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → Siegel_1 τ → Siegel_1 τ' →
    (∀ z, ∃ z', theta_data_equivalent N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, theta_data_equivalent N τ τ' z (F z)

def differential_regularity_of_compatibility : Prop :=
  theta_equiv_implies_scaled_period_shift → differentiable_family_condition_5 → theta_coordinates_ne_zero → exists_differentiable_theta_data_lift

def theta_lift_period_increment_constant : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    Siegel_1 τ → Siegel_1 τ' → Continuous F → (∀ z, theta_data_equivalent N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • weierstrass_uniformization_point τ p q) = F z + μ

def smooth_extension_condition_2 : Prop :=
  differential_continuity_condition_9 → theta_equiv_implies_scaled_period_shift → theta_lift_period_increment_constant

def affine_of_constant_period_increments : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → Siegel_1 τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • weierstrass_uniformization_point τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def differential_approximation : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → Siegel_1 τ → Siegel_1 τ' →
    (∀ z, theta_data_equivalent N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaled_period_vector τ M p q + b = scaled_period_vector τ' M p q + (N : ℂ) • weierstrass_uniformization_point τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      matrix_congruence_condition_2 (M * N) γ ∧ τ' = siegel_action γ τ

def continuous_extension_condition_4 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel_1 τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, theta_value_at_level M (siegel_action γ τ) c = κ * ε c * theta_value_at_level M τ c

def exists_compatible_nonzero_theta_value : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M), 2 ≤ N → 0 < M →
    N ∣ M → Siegel_1 τ → ∃ c', chart_compatible M N c c' ∧ theta_value_at_level M τ c' ≠ 0

def differentiability_condition_30 : Prop :=
  theta_coordinates_ne_zero → exists_compatible_nonzero_theta_value

end w_arith.AbelianHeights_1
