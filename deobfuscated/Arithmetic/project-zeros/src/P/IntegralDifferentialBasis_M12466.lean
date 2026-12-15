module

public import P.LieWeightRatioFormula_M64368
public import P.LieWeightConditionOfIntegralEigenvalue_M71116
public import P.ExistsRelationWithNonzeroConstant_M11504
public import P.WittVectorRing_M12580
public import P.PartialAddInterchange_M65867

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open Ari_102.Pri_101 (RelatedMatrixImages ResidueMeasureFamily SquareCornerBounds unit_action_hom)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def local_measure_index (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → characteristic_locus → ZMod (p ^ n)) → Matrix σ A (witt_vector_ring p) → (σ × Fin n → ℝ≥0) → W.M.F

def IntegralDifferentialBasis {A σ : Type} (w : Matrix σ A (witt_vector_ring p)) : Prop :=
  LinearIndependent (PrimeLocalAnalysis.padic_matrix_set_transform p) fun α l => (w α l).coeff 0

def paired_row_transform {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p)) :
    Matrix σ A (witt_vector_ring p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def signed_coordinate_weight_1 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def witt_to_projective_point (s : witt_vector_ring p) : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p) := (s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

structure SumPullbackCompatibility (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a, siegel_uniformization_1 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → characteristic_locus → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_ring p)) a, siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IntegralDifferentialBasis w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → witt_vector_ring p)) a
  modular_action_equivariance : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a
    (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → g • ξ Z w a = ξ (fun α => prime_power_lift_condition_reindex g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a b,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
    (t : ℝ≥0) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a b, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) (i : τ ↪ σ) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → RelatedMatrixImages (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a
    (u : σ → witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  finite_polynomial_system_estimate : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_ring p), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_ring p) ^ i * χ) • w γ)) a = ξ Z w a

def residue_independence_condition (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (L : ∀ i, Matrix (τ i) σ (witt_vector_ring p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ i, IntegralDifferentialBasis (L i)) →
    ∃ E : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ),
        (∀ y, Pri_101.induced_element_map hΦ (Pri_101.induced_element_map hΨ y) = y) ∧
        ∀ i, SquareCornerBounds (Pri_101.induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end ExtendedRiemannHypothesis_1.PrimeReduction_3
