import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

def exists_bounded_radical_certificate {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section DifferentialExactness
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def mem_weight_subgroup_of_block_diagonal (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def exists_real_invertible_intertwiner (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def directional_derivative (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def analytic_weight_condition_2 (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def admissible_weight_1 (Ω : Set E) (w : E → ℝ) : Prop := analytic_weight_condition_2 Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def admissible_weight_3 (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal ψ y v

def domain_condition (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end DifferentialExactness

abbrev Space_1 (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def drop_nonpos_of_zero_direction (j : Fin n) : Space_1 n := Pi.single j 1

def local_differential_value (f : Space_1 n → ℝ) (y : Space_1 n) : ℝ := ∑ j, mem_weight_subgroup_of_block_diagonal f y (drop_nonpos_of_zero_direction j)

def local_function_bound (c : ℝ) (f : Space_1 n → ℝ) (y : Space_1 n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, mem_weight_subgroup_of_block_diagonal f y (M j)

def weight_domain_condition (Ω : Set (Space_1 n)) (c : ℝ) (w : Space_1 n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : Space_1 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → local_function_bound c ψ y

def LipschitzCutoff (ρ : Space_1 n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : Space_1 n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def scaled_weight_operator (ρ : Space_1 n → ℝ) (s : ℝ) (w : Space_1 n → ℝ) (y : Space_1 n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def paired_integrals_eq_diagonal (Ω : Set (Space_1 n)) (f w : Space_1 n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def analytic_on_domain_1 (Ω : Set (Space_1 n)) (θ : Space_1 n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def matrix_analyticity_hypothesis : Prop :=
  (∀ (n : ℕ) (f : Space_1 n → ℝ) (y : Space_1 n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, mem_weight_subgroup_of_block_diagonal f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      mem_weight_subgroup_of_block_diagonal (f ∘ g) y v = mem_weight_subgroup_of_block_diagonal f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → mem_weight_subgroup_of_block_diagonal (χ ∘ f) y v =
      deriv χ (f y) * mem_weight_subgroup_of_block_diagonal f y v + deriv (deriv χ) (f y) * ‖exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : Space_1 n), mem_weight_subgroup_of_block_diagonal exists_bounded_radical_certificate y v = exists_bounded_radical_certificate v ∧ exists_real_invertible_intertwiner (fun z => (exists_bounded_radical_certificate z : ℂ)) y v = star y ⬝ᵥ v

def analytic_differential_hypothesis_1 : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * mem_weight_subgroup_of_block_diagonal u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, directional_derivative g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def analytic_map_measure_condition : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)), IsOpen Ω →
  (∀ h : Space_1 n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → Space_1 n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : Space_1 n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def analytic_derivative_condition_16 : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (w : Space_1 n → ℝ), IsOpen Ω → analytic_weight_condition_2 Ω w →
  (admissible_weight_3 Ω w ↔ admissible_weight_1 Ω w)

def analytic_function_regularity : Prop := ∀ n : ℕ, (∃ ρ : Space_1 n → ℝ, LipschitzCutoff ρ) ∧ ∀ (Ω : Set (Space_1 n)) (w ρ : Space_1 n → ℝ),
  IsOpen Ω → admissible_weight_1 Ω w → LipschitzCutoff ρ → (∀ y ∈ Ω, Tendsto (fun s => scaled_weight_operator ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (scaled_weight_operator ρ s w) y ∧ w y ≤ scaled_weight_operator ρ s w y ∧
      ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (scaled_weight_operator ρ s w) y v

def analytic_map_regularity : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def analytic_differential_condition_9 : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (w ρ : Space_1 n → ℝ) (c : ℝ), IsOpen Ω → analytic_weight_condition_2 Ω w →
  weight_domain_condition Ω c w → LipschitzCutoff ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → local_function_bound c (scaled_weight_operator ρ s w) y

def analytic_differential_condition_18 : Prop := ∀ (n : ℕ) (f : Space_1 n → ℝ) (y : Space_1 n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  local_function_bound c f y → (∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal f y v ∧ mem_weight_subgroup_of_block_diagonal f y v ≤ local_differential_value f y * exists_bounded_radical_certificate v) ∧
    ∀ Λ, local_differential_value f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * exists_bounded_radical_certificate v ≤ mem_weight_subgroup_of_block_diagonal f y v

def valuation_error_control : Prop := ∀ (n : ℕ) (y₀ : Space_1 n) (r b : ℝ) (w ρ : Space_1 n → ℝ), 0 < r → admissible_weight_1 (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → LipschitzCutoff ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    scaled_weight_operator ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ} ≠ 0

def analytic_derivative_bound_5 : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : Space_1 n → ℝ, admissible_weight_1 (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → paired_integrals_eq_diagonal (ball 0 1) 1 k ≤ C

def analytic_derivative_condition_19 : Prop := ∀ (n : ℕ) (φ : Space_1 n → ℝ) (α : Fin n → Space_1 n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, analytic_on_domain_1 univ (α j)) → ∫ y, mem_weight_subgroup_of_block_diagonal φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖directional_derivative (α k) y (drop_nonpos_of_zero_direction j) - directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) / 2) * Real.exp (-φ y)

def analytic_map_differential_condition : Prop := ∀ (n : ℕ) (φ : Space_1 n → ℝ) (α : Fin n → Space_1 n → ℂ) (β : Space_1 n → ℂ)
  (γ : Fin n → Fin n → Space_1 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, analytic_on_domain_1 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α j y * directional_derivative θ y (drop_nonpos_of_zero_direction k))) →
  ∫ y, mem_weight_subgroup_of_block_diagonal φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def differential_data_analytic_condition : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (u : Space_1 n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, analytic_on_domain_1 Ω θ → ∀ j, ∫ y in Ω, u y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def valuation_compatible_subalgebra (Ω : Set (Space_1 n)) (g : Space_1 n → ℂ) (F φ : Space_1 n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal φ y v ∧ ‖directional_derivative g y v‖ ^ 2 ≤ F y * mem_weight_subgroup_of_block_diagonal φ y v

def analytic_extension_property_2 : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (g : Space_1 n → ℂ) (F φ₀ φ ψ : Space_1 n → ℝ), IsOpen Ω →
  valuation_compatible_subalgebra Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, mem_weight_subgroup_of_block_diagonal φ₀ y v + 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v ≤ mem_weight_subgroup_of_block_diagonal φ y v) →
  (∃ (η : ℕ → Space_1 n → ℝ) (b : ℝ), (∀ k, analytic_on_domain_1 Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  paired_integrals_eq_diagonal Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → paired_integrals_eq_diagonal Ω (fun y => exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ paired_integrals_eq_diagonal Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)

def analytic_regularity_condition_5 : Prop := ∀ (n : ℕ) (Ω Q : Set (Space_1 n)) (g : Space_1 n → ℂ) (F φ : Space_1 n → ℝ),
  domain_condition Ω → IsCompact Q → Q ⊆ Ω → valuation_compatible_subalgebra Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ paired_integrals_eq_diagonal (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * paired_integrals_eq_diagonal Ω F φ

def analytic_rank_condition_2 : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (g : Space_1 n → ℂ) (F φ w : Space_1 n → ℝ),
  domain_condition Ω → admissible_weight_1 Ω w → valuation_compatible_subalgebra Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ paired_integrals_eq_diagonal Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * paired_integrals_eq_diagonal Ω F (w + φ)

def analytic_rank_property : Prop := ∀ n : ℕ, ∃ C, ∀ (v : Space_1 n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |mem_weight_subgroup_of_block_diagonal v y u| ≤ Λ * exists_bounded_radical_certificate u) → ∃ P : Space_1 n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : Space_1 n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖directional_derivative P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def analytic_derivation_condition : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : Space_1 n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * exists_bounded_radical_certificate u ≤ mem_weight_subgroup_of_block_diagonal v y u ∧ mem_weight_subgroup_of_block_diagonal v y u ≤ Λ * exists_bounded_radical_certificate u) →
    ∃ h : Space_1 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ paired_integrals_eq_diagonal (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : Space_1 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def analytic_space_differential_condition : Prop := ∀ (n : ℕ) (G : Set (Space_1 n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → Space_1 n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def weighted_differential_condition (U : Set (Space_1 n)) (w ψ : Space_1 n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → Space_1 n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, analytic_on_domain_1 U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * paired_integrals_eq_diagonal U (fun y => exists_bounded_radical_certificate fun j => directional_derivative (g i) y (drop_nonpos_of_zero_direction j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def analytic_local_property : Prop := ∀ (n : ℕ) (y₀ : Space_1 n) (r b c : ℝ) (w : Space_1 n → ℝ), 0 < n → 0 < r → 0 < c →
  analytic_weight_condition_2 (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → weight_domain_condition (ball y₀ r) c w → weighted_differential_condition (ball y₀ r) w 0

def analytic_regularity_condition_6 : Prop := ∀ (n : ℕ) (y₀ : Space_1 n) (r : ℝ) (w ψ : Space_1 n → ℝ), ContDiff ℝ ∞ ψ →
  weighted_differential_condition (ball y₀ r) w 0 → weighted_differential_condition (ball y₀ r) w ψ

end w_arith.Hyperbolic_1
