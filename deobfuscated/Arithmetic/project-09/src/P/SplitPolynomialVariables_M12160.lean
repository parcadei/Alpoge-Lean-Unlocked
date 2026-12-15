module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Pol_100

variable {ι : Type} [DecidableEq ι]

def split_variable_index (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def split_polynomial_variables_1 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (split_variable_index T) W)

def complementary_jacobian (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Pol_100

def polynomial_support_condition_8 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), polynomial_coordinate_family_condition T ρ x → aeval x (complementary_jacobian T ρ).det ≠ 0

def polynomial_degree_condition_6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (complementary_jacobian T ρ).det else 0

def polynomial_elimination_condition_2 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def polynomial_coefficient_condition_3 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → Bounded_1 g W → ∃ β : {i // i ∉ T} →₀ ℕ, (split_polynomial_variables_1 T W).coeff β ≠ 0 ∧ Bounded_1 g ((split_polynomial_variables_1 T W).coeff β) ∧
    ∀ β' ∈ (split_polynomial_variables_1 T W).support, β.degree ≤ β'.degree

def univariate_specialization_condition_2 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (split_polynomial_variables_1 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def auxiliary_polynomial_hypothesis : Prop := polynomial_support_condition_8 → polynomial_degree_condition_6 → polynomial_elimination_condition_2 → polynomial_coefficient_condition_3 →
  univariate_specialization_condition_2 → polynomial_elimination_condition_51

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
