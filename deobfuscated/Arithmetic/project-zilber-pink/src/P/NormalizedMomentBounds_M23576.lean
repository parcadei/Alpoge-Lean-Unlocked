module

public import P.ScaledSumEqIntervalIntegral_M79838
public import P.Core_M77016
public import P.PairedIntegralsEqDiagonal_M43883

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (integrable_vector_condition finite_point_modification)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone

section NormalizedMomentBounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p)

def bounded_observable {Γ : Type} (Z : characteristic_locus → Γ) (y : W.M.F) : Prop := integrable_vector_condition W y ∧ bou_100 Z y

structure NormalizedMomentBounds (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → characteristic_locus → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  weierstrass_operator_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a b,
    siegel_uniformization_1 (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  valuation_witness_smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (t : ℝ≥0)
    a, siegel_uniformization_1 (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a b,
    siegel_uniformization_1 (fun ω α => E α ω) →
    matrix_family_bilinear_form (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → characteristic_locus → ZMod (p ^ n))
    (i : τ ↪ σ) a, siegel_uniformization_1 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  modular_action_equivariance : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (g : residue_coordinate_space),
    siegel_uniformization_1 (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  valuation_transfer_of_scalar_tower : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → siegel_uniformization_1 (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  finite_polynomial_system_estimate : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  independent_residue_law : ∀ {Δ : Type} (E : characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), siegel_uniformization_1 E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • witt_lift_matrix_condition W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • witt_lift_matrix_condition W Z
  mass : ∀ (E : characteristic_locus → ZMod (p ^ n)) a, siegel_uniformization_1 E →
    matrix_family_bilinear_form (comb (fun _ : Unit => E) a) (witt_lift_matrix_condition W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η
  independent_uniform_condition : ∀ {Δ : Type} (E : characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) a, siegel_uniformization_1 E → Indep E Z →
    matrix_family_bilinear_form (comb (fun _ : Unit => E) a) (witt_lift_matrix_condition W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η
  target_mem_of_evaluation : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → integrable_vector_condition W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ)
    a b (y y' : W.M.F), siegel_uniformization_1 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    bounded_observable W Z y → bounded_observable W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) a (y : W.M.F), siegel_uniformization_1 E → Loc Z →
    bounded_observable W Z y → 0 ≤ matrix_family_bilinear_form (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (k : ℕ),
    siegel_uniformization_1 (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).exists_computable_theta_level ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).exists_computable_theta_level ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * isi_100 (comb E a) ^ (2 * k)
  exists_coprime_common_cube_multiple : ∀ (E E' : characteristic_locus → ZMod (p ^ n)) a (ϱ : ℝ≥0), siegel_uniformization_1 E → siegel_uniformization_1 E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → (comb E a).mul_volume_ball_le_lintegral_of_circle_average = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), siegel_uniformization_1 (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}

open Classical in
def NormalizedMomentBounds.projective_residue_value {n η Λ} (𝒥 : NormalizedMomentBounds W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

open Classical in
def NormalizedMomentBounds.normalized_moment_condition_1 {n η Λ} (𝒥 : NormalizedMomentBounds W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (ZMod p)), siegel_uniformization_1 (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators p))
      (fun v => (lo η l).toNNReal • 𝒥.projective_residue_value l j E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s)
    isi_100 h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * det_scaled_evaluations_eq_smul η -
            2 * N.card * lo η l * (specialize_at_vanishing_parameter η l - lo η l) + (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.projective_residue_value l j E₁ E₂ s) ^ 2 =
      specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2

end NormalizedMomentBounds

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
