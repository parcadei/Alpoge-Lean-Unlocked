module

public import P.PadicComplexValuation_M68977
public import P.NormalizedMomentBounds_M23576
public import P.ProjectivePairBound_M35418

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
export _root_.Ari_102.number_field_zeta_condition (configuration_permutation_subgroup sum_100 norm_kronecker_eq_mul paired_integrals_eq_diagonal)
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone

section intermediate_field_polynomial_condition_10
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}
open Classical in
def affine_pair_value [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : weighted_atlas_transform.Data_1 M k, (∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v)) ∧ D.z = z then (h.choose.h hM).exi_113 s else 0
open Classical in
def perfect_field_interpolant [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  PrimeLocalAnalysis.finite_point_modification p (Finset.univ.image N) (Function.extend N z 0) s
def integral_block_form (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def exists_nonzero_twisted_power_sum (ρ : ℕ) (x : M.F) : M.F := (x.modular_transition 1 0 one_pos).prime_weight_bound_of_uniform_estimate ρ
def scaled_pair_sum (W : NormalizedMeasureAction K) (l : ℝ≥0) {Γ : Type} (Z : characteristic_locus → Γ) : W.M.F := l • W.F (configuration_space.F (Setoid.ker Z))
end intermediate_field_polynomial_condition_10

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def residue_point_over_closure (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def reduce_mod_prime {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def IndependentSum (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → characteristic_locus → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure IndependentSumAdditivity {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} (ζ : IndependentSum W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a b,
    siegel_uniformization_1 (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (t : ℝ≥0) a,
    siegel_uniformization_1 (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a b, siegel_uniformization_1 (fun ω α => E α ω) →
    MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * sum_100 σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → characteristic_locus → ZMod (p ^ n)) (i : τ ↪ σ) a,
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  modular_action_equivariance : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (g : configuration_permutation_subgroup),
    siegel_uniformization_1 (fun ω α => E α ω) → g • ζ E a = ζ (fun α => prime_power_lift_condition_reindex g (E α)) a
  finite_polynomial_system_estimate : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → siegel_uniformization_1 (fun ω α => E α ω) → (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) m ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  independent_residue_law : ∀ {Δ : Type} (E : characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) (f : Δ → ZMod (p ^ n)) a, siegel_uniformization_1 E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ scaled_pair_sum W l Z = ζ (fun _ : Unit => E) a ⊞₂ scaled_pair_sum W l Z
  mod : ∀ (E E' : characteristic_locus → ZMod (p ^ n)) a, siegel_uniformization_1 E → siegel_uniformization_1 E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(PrimeLocalAnalysis.H fun ω => E ω - E' ω)
  independent_residue_estimate : ∀ {Δ : Type} (E : characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) a, siegel_uniformization_1 E → Indep E Z →
    MetricCone.matrix_family_bilinear_form (ζ (fun _ : Unit => E) a) (scaled_pair_sum W 1 fun ω => (E ω, Z ω)) = paired_integrals_eq_diagonal n κ₁ fun j => a ((), j)
  target_mem_of_evaluation : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → PrimeLocalAnalysis.integrable_vector_condition W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (Z : characteristic_locus → Δ) a b
    (y y' : W.M.F), siegel_uniformization_1 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → PrimeLocalAnalysis.bounded_observable W Z y → PrimeLocalAnalysis.bounded_observable W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) → (ζ E a).mul_volume_ball_le_lintegral_of_circle_average = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (A : ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).prime_weight_bound_of_uniform_estimate A)) ^ 2 ≤ 3 * MetricCone.isi_100 (ζ E a) ^ 4

def independent_sum_pair_condition {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} (ζ : IndependentSum W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → characteristic_locus → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    siegel_uniformization_1 (fun ω α => E α ω) → Function.Injective (fun v => reduce_mod_prime (N v)) → IsUnit β → s * reduce_mod_prime β = reduce_mod_prime χ →
    k * MetricCone.isi_100 (ζ E a) ^ 2 - (paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ fun j => a (γ, j)) - e ≤
      MetricCone.matrix_family_bilinear_form (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residue_point_over_closure s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def tendsto_centered_value_log {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n η Λ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) : IndependentSum W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (PrimeLocalAnalysis.lo η q.2.1).toNNReal

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
