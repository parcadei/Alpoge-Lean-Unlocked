import P.LieWeightRatioFormula_M64368
import P.LieWeightConditionOfIntegralEigenvalue_M71116
import P.ExistsRelationWithNonzeroConstant_M11504
import P.AdmissibleVertexLabels_M47063

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open Ari_102.Pri_101 (RelatedMatrixImages ResidueMeasureFamily SquareCornerBounds unit_action_hom)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def local_measure_index (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → characteristic_locus → ZMod (p ^ n)) → Matrix σ A (witt_vector_ring p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def IntegralDifferentialBasis {A σ : Type} (w : Matrix σ A (witt_vector_ring p)) : Prop :=
  LinearIndependent (PrimeLocalAnalysis.padic_matrix_set_transform p) fun α l => (w α l).coeff 0

def paired_row_transform {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p)) :
    Matrix σ A (witt_vector_ring p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def signed_coordinate_weight_1 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def witt_to_projective_point (s : witt_vector_ring p) : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p) := (s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

structure SumPullbackCompatibility (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
      siegel_uniformization_1 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → characteristic_locus → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_ring p)) a,
        siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IntegralDifferentialBasis w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → witt_vector_ring p)) a
  modular_action_equivariance : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a
    (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → g • ξ Z w a = ξ (fun α => prime_power_lift_condition_reindex g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a b,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p))
    (t : ℝ≥0) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a b, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) (i : τ ↪ σ) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → RelatedMatrixImages (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a
    (u : σ → witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  finite_polynomial_system_estimate : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_ring p), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) →
        IntegralDifferentialBasis w →
    (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_ring p) ^ i * χ) • w γ)) a = ξ Z w a

def local_measure_distance_bound (ξ : local_measure_index W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) a,
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → IntegralDifferentialBasis w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω)

def local_measure_threshold_condition (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, weight_vector_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_ring p))) →
    ∑ v, isi_100 (ξ Z w a) * (isi_100 (ξ Z w a) - dist (u v) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a)) -
        ∑ β, (paired_integrals_eq_diagonal n κ (fun j => a (top β, j)) - paired_integrals_eq_diagonal n κ fun j => a (bot β, j)) ≤
      matrix_family_bilinear_form (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (ξ Z (paired_row_transform top bot s w) a)

def local_measure_bound (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix Bool A (witt_vector_ring p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) →
        IntegralDifferentialBasis w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : witt_vector_ring p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p))
        (fun v => c v • ξ Z (paired_row_transform (fun _ : Unit => false) (fun _ => true) (N v : witt_vector_ring p) w)
            (signed_coordinate_weight_1 j))
        (witt_to_projective_point s))
      ((∑ v, c v) • ξ Z (paired_row_transform (fun _ : Unit => false) (fun _ => true) s w) (signed_coordinate_weight_1 j)) ≤
          √(2 * κ)

def residue_independence_condition (ξ : local_measure_index W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (L : ∀ i, Matrix (τ i) σ (witt_vector_ring p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ i, IntegralDifferentialBasis (L i)) →
    ∃ E : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ),
        (∀ y, Pri_101.induced_element_map hΦ (Pri_101.induced_element_map hΨ y) = y) ∧
        ∀ i, SquareCornerBounds (Pri_101.induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def witt_coordinate_row {σ : Type} [DecidableEq σ] (β : σ) (z : witt_vector_ring p) : Matrix Unit (σ × Bool) (witt_vector_ring p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def independent_sum_matrix_condition (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → characteristic_locus → ZMod (p ^ n)),
    siegel_uniformization_1 (fun ω α => E α ω) → ∃ b : ResidueMeasureFamily ζ κ j E, ∀ β (z : witt_vector_ring p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : witt_vector_ring p,
      (WittVector.frobenius)^[D + j β] x = z →
        SquareCornerBounds (unit_action_hom (Pri_101.lie_weight_condition_of_integral_eigenvalues (n := j β + 1) (fun y => ((b.X β).energy_gap_le_perturbed_norm_sq y).map (b.eta_100 β)) D x) •
            (((b.X β).energy_gap_le_perturbed_norm_sq 0).map (b.eta_100 β)).up)
          (ξ E (witt_coordinate_row β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure ExactFibreBounds (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : Pri_101.BlockNormalForm ζ κ
  exists_nonsingular_derivative_matrix : SumPullbackCompatibility ζ ξ κ
  mod : local_measure_distance_bound ξ l
  has_100 : local_measure_threshold_condition ξ κ
  fibre : local_measure_bound ξ κ
  transport : residue_independence_condition ξ
  action : independent_sum_matrix_condition ζ ξ κ

def normalized_moment_condition_2 {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, PrimeLocalAnalysis.exists_group_factorization η l ⊆ Pri_101.ima_100 p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ lam) →
    ∃ (ζ : IndependentSum W n) (ξ : local_measure_index W n), IndependentSumAdditivity ζ (Pri_101.finite_spectrum_bound η Λ) (Pri_101.finite_set_scale η Λ) lam ∧
      ExactFibreBounds ζ ξ (Pri_101.finite_spectrum_bound η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        siegel_uniformization_1 (fun ω α => E α ω) →
        dist (ζ E a) (tendsto_centered_value_log 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η))

end w_arith.AllDegreesForm_1
