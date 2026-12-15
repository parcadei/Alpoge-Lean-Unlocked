module
public import P.DifferentialGenericPoint_M19796

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial

variable {R : Type*} [CommRing R]

def truncated_coefficient_vector (c : R[X]) (d : ℕ) (h : R[X]) : Fin d → R := fun i => (h %ₘ c).coeff i

def polynomial_multiplication_matrix (c : R[X]) (d : ℕ) (h : R[X]) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => truncated_coefficient_vector c d (X ^ (j : ℕ) * h) i

def weighted_coeff (c : R[X]) (d : ℕ) (h : R[X]) : R := (polynomial_multiplication_matrix c d h).det

variable (ι₀ : Type) (d : ℕ)

abbrev single_or_indexed_coeff_index := Fin d ⊕ ι₀ × Fin d

def universal_parameter_polynomial : (MvPolynomial (single_or_indexed_coeff_index ι₀ d) ℤ)[X] :=
  X ^ d + ∑ k : Fin d, C (MvPolynomial.X (Sum.inl k)) * X ^ (k : ℕ)

def coordinate_parameter_polynomial (v : ι₀) : (MvPolynomial (single_or_indexed_coeff_index ι₀ d) ℤ)[X] :=
  ∑ k : Fin d, C (MvPolynomial.X (Sum.inr (v, k))) * X ^ (k : ℕ)

variable {ι₀ d}

def substitute_parameter_polynomials (G : MvPolynomial ι₀ ℤ) : (MvPolynomial (single_or_indexed_coeff_index ι₀ d) ℤ)[X] :=
  MvPolynomial.aeval (coordinate_parameter_polynomial ι₀ d) G

def coordinate_polynomials_4 (G : MvPolynomial ι₀ ℤ) : Fin d → MvPolynomial (single_or_indexed_coeff_index ι₀ d) ℤ :=
  truncated_coefficient_vector (universal_parameter_polynomial ι₀ d) d (substitute_parameter_polynomials G)


def JacobianSystem.tuple_scalar_condition {ι : Type} [DecidableEq ι] (V : JacobianSystem ι) : Prop :=
  ∃ e : Fin V.dependent.card ≃ V.dependent, ∀ i : Fin V.dependent.card, ∀ v ∈ (V.eqn (e i)).vars,
    v ∉ V.dependent ∨ ∃ j : Fin V.dependent.card, j ≤ i ∧ v = (e j : ι)

def power_series_lifting_condition : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ),
    ∃ (m : ℕ) (V : Fin m → JacobianSystem ι), (∀ s, (V s).tuple_scalar_condition) ∧
      (∀ s j, (V s).Δ * ρ j ∈ Ideal.span (Set.range (V s).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, MvPolynomial.aeval x (ρ j) = 0) →
        ∃ s, (∀ i, MvPolynomial.aeval x ((V s).eqn i) = 0) ∧ MvPolynomial.aeval x (V s).Δ ≠ 0

def polynomial_projection_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [CharP S p] [IsAlgClosed S] (d : ℕ)
    (c : (WittVector p S)[X]), c.Monic → c.natDegree = d →
    (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable →
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : (WittVector p S)[X], weighted_coeff c d h = ∏ σ, h.eval (ρ σ)

def coordinate_polynomial_condition_8 : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin d ⊕ Fin d) ⊕ Unit) ℤ,
    F.totalDegree ≤ p * (d + 2) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (c : (WittVector p S)[X])
      (θ : WittVector p S), c.Monic → c.natDegree = d → c.eval θ = 0 →
      ((derivative c).eval θ).coeff 0 ^ p * θ.coeff 1 =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin d => (c.coeff k).coeff 0)
          (fun k : Fin d => (c.coeff k).coeff 1)) fun _ => θ.coeff 0) F

def parameter_polynomial_condition_1 : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ,
    F.IsWeightedHomogeneous
      (Sum.elim (Sum.elim (fun k : Fin (d + 1) => d - (k : ℕ)) (fun k : Fin (d + 1) => p * (d - (k : ℕ))))
        fun _ => 1) (p * d) ∧
    (∀ m ∈ F.support, ∑ k : Fin (d + 1), m (Sum.inl (Sum.inr k)) ≤ 1) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (h : (WittVector p S)[X]) (θ : WittVector p S),
      h.natDegree ≤ d →
      (h.eval θ).coeff 1 = ((derivative h).eval θ).coeff 0 ^ p * θ.coeff 1 +
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d + 1) => (h.coeff k).coeff 0)
          (fun k : Fin (d + 1) => (h.coeff k).coeff 1)) fun _ => θ.coeff 0) F

end w_arith.AbelianHeights_1
