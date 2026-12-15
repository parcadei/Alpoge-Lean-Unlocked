import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open MvPolynomial

structure HomogeneousBinaryMap (K : Type) [Field K] (de : ℕ) where
  F : MvPolynomial (Fin 2) K
  G : MvPolynomial (Fin 2) K
  first_coordinate_spec : F.IsHomogeneous de
  second_coordinate_spec : G.IsHomogeneous de
  eq_zero_of_residue_pairings : ∀ v : Fin 2 → AlgebraicClosure K, v ≠ 0 →
    MvPolynomial.aeval v F ≠ 0 ∨ MvPolynomial.aeval v G ≠ 0

variable {K : Type} [Field K] {de : ℕ}

noncomputable def HomogeneousBinaryMap.arithmeticAction_1 (f : HomogeneousBinaryMap K de) (v : Fin 2 → K) : Fin 2 → K :=
  ![MvPolynomial.eval v f.F, MvPolynomial.eval v f.G]

def derivation_embedding_entry_1 : Option K → Fin 2 → K
  | some a => ![a, 1]
  | none => ![1, 0]

noncomputable def matrix_substitution_1 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  ∑ j, C (M i j) * X j

noncomputable def transform_binary_pair_1 (u : GL (Fin 2) K) (F G : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  C ((u : Matrix (Fin 2) (Fin 2) K) i 0) *
      bind₁ (matrix_substitution_1 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) F +
    C ((u : Matrix (Fin 2) (Fin 2) K) i 1) *
      bind₁ (matrix_substitution_1 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) G

noncomputable def indexed_coefficients (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) :
    Fin 2 × Fin (de + 1) → K :=
  fun p => (P p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (de - (p.2 : ℕ)))

section NumberField

variable [NumberField K]

noncomputable def binary_pair_height (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) : ℝ :=
  Height.logHeight (indexed_coefficients de P)

noncomputable def binary_map_height (f : HomogeneousBinaryMap K de) (x : Option K) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Height.logHeight (f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x)) / (de : ℝ) ^ n)

noncomputable def size (f : HomogeneousBinaryMap K de) : ℝ :=
  (Module.finrank ℚ K : ℝ) + ⨅ u : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 u f.F f.G)

end NumberField

def ContainsSpecialLinear_1 (de : ℕ) : Prop :=
  ∃ B C η : ℝ, 0 < B ∧ 0 < C ∧ 0 < η ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de),
      (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, binary_map_height f x ≤ η * size f) →
      size f ≤ C * (Module.finrank ℚ K : ℝ) *
        (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)|)

def submodule_growth_condition (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear_1 de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
        (∀ x ∈ T, binary_map_height f x ≤
            size f / ((c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ))) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end NumberFieldPolynomials_1
