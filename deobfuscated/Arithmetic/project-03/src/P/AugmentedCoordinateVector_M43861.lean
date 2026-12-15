module
public import P.RecursiveIndependenceBound_M48537
public import P.LogHeightLinearFamily_M41196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def augmented_coordinate_vector (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def finite_set_height_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, supported_at_places T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      integer_exponent_condition (augmented_coordinate_vector a x) ∧
      coordinate_height_2 (augmented_coordinate_vector a x) ≤ Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight_1 a ∧
      formHeight_1 x ≤ affineHeight_1 (augmented_coordinate_vector a x) + n * formHeight_1 a

def finite_set_log_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → formHeight_1 x ≤ formHeight_1 a

def finite_field_family_hypothesis : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    affineHeight_1 (fun i => (a i : ℚ)) = Real.log (integer_vector_height a) ∧
    coordinate_height_2 (fun i => (a i : ℚ)) ≤ Real.log (abc_exponent_bound (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ abc_exponent_bound (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ integer_vector_height a

def finite_field_family_conclusion : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def finite_family_degree_bound (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def augmented_coordinate_pair_bound (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end w_arith.Roth_1.Subspace_1
