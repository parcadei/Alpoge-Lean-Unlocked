import P.DerivationEmbeddingInvariance_M77914
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

def integral_field_condition_1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      affineHeight_1 (μ • x) = affineHeight_1 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T h_loc_6440 arithmetic_parameter_bound_3 (μ • x) = lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight_1 x ∧ 0 ≤ affineHeight_1 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affineHeight_1 (fun i => x (e i)) ≤ affineHeight_1 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affineHeight_1 x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affineHeight_1 (L r) ≤ formHeight_1 (L r) ∧ formHeight_1 (L r) ≤ listHeight_1 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (finite_place_finset_weight T) ∧
      0 ≤ listHeight_1 L ∧ 1 ≤ transfer_derivation_bounds L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ExplicitBounds_1.EffectiveSubspace_1
