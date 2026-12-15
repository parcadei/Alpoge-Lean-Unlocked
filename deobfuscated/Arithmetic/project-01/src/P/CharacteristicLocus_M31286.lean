import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ExistsRingMapsWithNilpotentImages_M34819

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial

noncomputable section

variable {n : ℕ}

def is_bounded_polynomial_ideal (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def complex_set_ideal_degree_condition (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = polynomial_ideal_complexity q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def complex_locus_condition_1 (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, complex_polynomial_relation N (x a) (x i)

def polynomial_ideal_invariant (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | complex_locus_condition_1 (complex_zero_locus_of_ideal q) r} : ℕ) : ℤ) - (polynomial_ideal_complexity q : ℤ)

def ideal_rank_relation (transfer_definable_iff_from_distinguished_model : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → transfer_definable_iff_from_distinguished_model q < transfer_definable_iff_from_distinguished_model q'

def ex (n : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images 3 (n + 8)

def nat_function_growth_condition_3 : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → is_bounded_polynomial_ideal Set.univ δ p → ideal_rank_relation polynomial_ideal_invariant p q →
    complex_set_ideal_degree_condition Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_zero_locus_of_ideal q, ∃ y ∈ complex_zero_locus_of_ideal q, x i ≠ y i) →
      (∀ x ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (x i) (x k)) → N ≤ δ ^ ex n

def characteristic_locus (n δ A B D : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def subgroup_growth_condition (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | ideal_rank_relation local_derivation_defect p q}.Finite ∧ {q | ideal_rank_relation local_derivation_defect p q}.ncard ≤ ω ∧ ∀ q, ideal_rank_relation local_derivation_defect p q → complex_set_ideal_degree_condition K ω q ∧
    (∀ i c, IsCM_1 c → (∀ x ∈ complex_zero_locus_of_ideal q, x i = c) → complex_size_condition ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_zero_locus_of_ideal q, ¬ IsCM_1 (x i)) → (∀ x ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (x i) (x k)) → N ≤ ω

def characteristic_locus_subgroup_growth : Prop :=
  ∀ A B : ℕ, 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (EllipticFunctionArithmetic.C.NoetherianSetSystem t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ → Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ ≤ D →
      is_bounded_polynomial_ideal K₀ δ p → subgroup_growth_condition K₀ (characteristic_locus n δ A B D) p

end

end AnalyticFieldExtensions_2
