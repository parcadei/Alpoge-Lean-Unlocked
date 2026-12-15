import P.WittOperatorEval_M00535

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open translated_modular_norm

def paired_variable_data_finite : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : PairedCoordinateIndices ι Unit s k),
  finite_variable_condition (paired_variable_data ι κ Unit n s k x)

def integral_eval_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → integral_polynomial_height_condition k Q J ρ →
  lie_hom_of_commutator (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def polynomial_height_bounds_of_size_constraints : Prop := integral_eval_height_bound → encoding_polynomial_degree_hypothesis → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : PairedCoordinateIndices ι Unit s k),
    (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ log_residue_norm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) * (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J) →
    (∀ i, integral_polynomial_height_condition k ((Q + 1) * constantSizeC_1 k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → paired_weight_condition x (fun j _ => g j) τ γ →
    AdmissibleVertexLabels (paired_variable_data ι κ Unit n s k x) Q J q M (level_operator_entry_1 (s := s) (k := k) n y ρ pl)
      (level_exponent (s := s) (k := k) n e pl)

def frobenius_level_entries_and_common_zero : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → witt_vector_ring p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : witt_vector_ring p) ^ level_exponent (s := s) (k := k) n e pl v l *
      witt_operator_eval (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[n - summand_degree ι κ Unit n s l]
        (σ (level_operator_entry_1 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end w_arith.AllDegreesForm_1.DifferentialHypotheses
