module

public import P.SubmodulePreorder_M44948
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.InvFunApplyProjectiveLift_M51185
public import P.PadicComplexValuation_M68977
public import P.ExistsUniformTraceBound_M27058
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def local_index_admissible (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a b,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def local_residue_condition_1 (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
    (t : ℝ≥0) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (t • a) = t • ξ Z w a

def local_measure_index_real_condition (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a b, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y

def local_prime_condition_1 (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) (i : τ ↪ σ) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def is_admissible_residue_matrix (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → RelatedMatrixImages (ξ Z w a)

def indexed_prime_residue_condition (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a
    (u : σ → witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def row_add_invariant (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_ring p), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_ring p) ^ i * χ) • w γ)) a = ξ Z w a

def local_index_bounded (ξ : local_measure_index W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (v : Matrix Unit A (witt_vector_ring p)) (j : Fin n),
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → IntegralDifferentialBasis v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω)

def witt_coordinate_row_1 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    Matrix Unit (A ⊕ B) (witt_vector_ring p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : witt_vector_ring p) ^ c * WittVector.teichmuller p t else 0

def TranslatedFrame (ξ : local_measure_index W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_ring p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → characteristic_locus → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (witt_vector_ring p)) (a : ∀ i, τ i × Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => Z α ω) → (∀ i, IntegralDifferentialBasis (L i)) →
    ∃ E : B → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ),
        (∀ y, induced_element_map hΦ (induced_element_map hΨ y) = y) ∧ ∀ i, SquareCornerBounds (induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
