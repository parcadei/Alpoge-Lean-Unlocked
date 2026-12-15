module
public import P.NotIndependentOfSingleGenerator_M33002

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ)

def commuting_span_involution_bound (i j : Fin 2) : RelationTerm not_independent_of_single_generator := ⟨(i, (j : ℕ)), j.isLt⟩

def bivariate_transform (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def mem_span_bounded_kernel_vectors (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def iterated_twisted_derivation (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev preserves_product_and_polynomial : Type := PrimeLocalAnalysis.padic_matrix_set_transform p
abbrev local_pair_relation : Type := MvPolynomial (Fin 2) (preserves_product_and_polynomial p)
abbrev auxiliary_coefficient_polynomial : Type := Polynomial (local_pair_relation p)

def local_pair_of_polynomial (Φ : MvPolynomial (Fin 2) ℤ) : local_pair_relation p := map (Int.castRingHom (preserves_product_and_polynomial p)) Φ

def local_relation_of_bivariate (Φ : MvPolynomial (Fin 2) ℤ) : local_pair_relation p := map (Int.castRingHom (preserves_product_and_polynomial p)) (bivariate_transform p Φ)

def bivariate_degree_condition (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (local_pair_of_polynomial p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : local_pair_relation p) ∣ local_pair_of_polynomial p Φ ∧ ¬ (X 1 : local_pair_relation p) ∣ local_pair_of_polynomial p Φ))

def lo : local_pair_relation p →ₐ[preserves_product_and_polynomial p] Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator := rename fun i => commuting_span_involution_bound i 0

def matrix_pair_compatible_1 (a b : ℕ) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator :=
  C (b : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 0) ^ p * X (commuting_span_involution_bound 0 1) - C (a : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 0) ^ p * X (commuting_span_involution_bound 1 1)

def exists_map_of_aeval_eq_zero_iff (a b : ℕ) : auxiliary_coefficient_polynomial p →+* Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator := Polynomial.eval₂RingHom (lo p).toRingHom (matrix_pair_compatible_1 p a b)

def aeval_mem_and_val_eq (a b : ℕ) (x : Fin 2 → ℤ) (f : auxiliary_coefficient_polynomial p) : preserves_product_and_polynomial p := ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) (exists_map_of_aeval_eq_zero_iff p a b f)

def auxiliary_polynomial_transform_3 (b : ℕ) (f : auxiliary_coefficient_polynomial p) : auxiliary_coefficient_polynomial p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def auxiliary_coeff_poly (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : auxiliary_coefficient_polynomial p :=
  Polynomial.C (pderiv 0 (local_pair_of_polynomial p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Ψ)

def auxiliary_polynomial_coefficient (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : auxiliary_coefficient_polynomial p :=
  -(Polynomial.C (pderiv 1 (local_pair_of_polynomial p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Ψ)

def polynomial_pair_relation (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : local_pair_relation p :=
  C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Ψ) + C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Ψ)

def residue_auxiliary_polynomial_1 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : auxiliary_coefficient_polynomial p :=
  Polynomial.C (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l)) * auxiliary_coeff_poly p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m)) * auxiliary_polynomial_coefficient p a Ψ

def auxiliary_degree_condition (a b E : ℕ) (f : auxiliary_coefficient_polynomial p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def auxiliary_polynomial_relation (a b : ℕ) (h : local_pair_relation p) (om : auxiliary_coefficient_polynomial p) (r : ℕ) (Q : auxiliary_coefficient_polynomial p) : Prop :=
  ∃ (s : local_pair_relation p) (w n : ℕ) (c : ℕ → local_pair_relation p), s.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def local_pair_polynomial_condition (a b : ℕ) (h : local_pair_relation p) (om : auxiliary_coefficient_polynomial p) : Prop :=
  ∃ (u v g : local_pair_relation p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w ∧ IsRelPrime u h ∧ auxiliary_polynomial_transform_3 p b om = Polynomial.C (h ^ (p - 1) * g)

def exists_auxiliary_polynomial_degree_bound (b T : ℕ) (Q : auxiliary_coefficient_polynomial p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (local_pair_relation p) := fun k j => ((auxiliary_polynomial_transform_3 p b)^[k] Q).coeff j

end

end w_arith.Roth_1.NaturalScalarFamilyCondition
