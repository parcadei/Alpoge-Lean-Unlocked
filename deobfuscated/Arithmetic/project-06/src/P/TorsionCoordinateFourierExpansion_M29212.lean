module
public import P.ModularTorsionCoordinate_M25666
public import P.CompatibleReductionLift_M11383

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def modular_torsion_coordinate_invariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = modular_torsion_coordinate k p v τ

def torsion_coordinate_fourier_expansion : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ prime_complex_subring p) ∧
      has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p v τ) β

def torsion_fourier_coeff_galois_action : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (prime_complex_parameter p) = prime_complex_parameter p ^ s.val →
    has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p v τ) β →
    has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def modular_torsion_square_and_cube : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_coordinate 0 p v τ ^ 2 = (modular_discriminant τ - 1728) * modular_torsion_coordinate 1 p v τ ∧
      modular_torsion_coordinate 0 p v τ ^ 3 = modular_discriminant τ * (modular_discriminant τ - 1728) * modular_torsion_coordinate 2 p v τ

def torsion_separation_and_pair_fourier_expansions : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, modular_torsion_value p a τ ≠ modular_torsion_value p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ prime_complex_subring p ∧ β' n ∈ prime_complex_subring p) ∧
      has_fourier_expansion_2 p A (fun τ => p ^ m * residue_pair_modular_value p a b τ) β ∧
      has_fourier_expansion_2 p A (fun τ => p ^ m / residue_pair_modular_value p a b τ) β'

def polynomial_evaluation_valuation_condition : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → analytic_matrix_family_condition μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def modular_coeff_expansion_prime_multiples : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), torsion_coordinate_polynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (torsion_coordinate_polynomial k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ prime_complex_subring p, β n = l * c) ∧
      has_fourier_expansion_2 p A (fun τ => (torsion_coordinate_polynomial k p l (g • τ)).coeff m) β

def modular_torsion_transformation_law : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_value p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * modular_torsion_value p v τ

def torsion_expansion_initial_coefficients : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p ![s, -1] τ) β →
      has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (prime_complex_parameter p ^ s.val - prime_complex_parameter p ^ s'.val)

end Corollaries_1.IterateUpperBound
