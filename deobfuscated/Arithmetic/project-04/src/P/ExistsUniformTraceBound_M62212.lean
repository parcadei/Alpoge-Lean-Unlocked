import P.EquivariantRadialContraction_M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1 domain_condition)

variable {n : ℕ}

def exi_114 (v a : Space_1 n) : ℂ := ∑ j, v j * conj (a j)

def complex_directional_term (f : Space_1 n → ℝ) (y v : Space_1 n) : ℂ := exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v

def prime_factors_at_chart (g : Space_1 n → ℂ) (y : Space_1 n) : Space_1 n := fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)

def transformed_coordinate_value (a : Space_1 n → Space_1 n) (y : Space_1 n) : ℂ := ∑ j, exists_real_invertible_intertwiner (fun z => a z j) y (drop_nonpos_of_zero_direction j)

def preserves_valuation_coloring (O : Set (Space_1 n)) (τ : Space_1 n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def chart_coefficient_condition (O : Set (Space_1 n)) (α : Space_1 n → Space_1 n) (γ : Fin n → Fin n → Space_1 n → ℂ) : Prop :=
  ∀ θ, analytic_on_domain_1 O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k))

def local_differential_condition (O : Set (Space_1 n)) (a : Space_1 n → Space_1 n) (b : Space_1 n → ℂ) : Prop :=
  ∀ θ, analytic_on_domain_1 O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)

def directional_derivative_condition_1 (O : Set (Space_1 n)) (u : Space_1 n → ℂ) (v : Space_1 n → Space_1 n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, analytic_on_domain_1 O θ → ∀ j, ∫ y in O, u y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = -∫ y in O, v y j * θ y

def local_derivation_defect (τ φ : Space_1 n → ℝ) (y a : Space_1 n) (b : ℂ) : ℝ :=
  (τ y * mem_weight_subgroup_of_block_diagonal φ y a - mem_weight_subgroup_of_block_diagonal τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (complex_directional_term τ y a)).re

def exists_monic_annihilator_of_commute (a z : Space_1 (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def exists_map_of_aeval_eq_zero_iff (a : Space_1 (n + 1)) (η : Space_1 n) : Space_1 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure DirectionalDerivativeIdentities : Prop where
  coords : ∀ (n : ℕ) (g : Space_1 n → ℂ) (y v : Space_1 n),
    exists_real_invertible_intertwiner g y v = ∑ j, v j * exists_real_invertible_intertwiner g y (drop_nonpos_of_zero_direction j) ∧ directional_derivative g y v = exi_114 (prime_factors_at_chart g y) v
  star : ∀ (n : ℕ) (g : Space_1 n → ℂ) (y v : Space_1 n),
    exists_real_invertible_intertwiner (fun z => conj (g z)) y v = conj (directional_derivative g y v) ∧ directional_derivative (fun z => conj (g z)) y v = conj (exists_real_invertible_intertwiner g y v)
  ring : ∀ (n : ℕ) (f g : Space_1 n → ℂ) (y v : Space_1 n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    exists_real_invertible_intertwiner (fun z => f z + g z) y v = exists_real_invertible_intertwiner f y v + exists_real_invertible_intertwiner g y v ∧ directional_derivative (fun z => f z + g z) y v = directional_derivative f y v + directional_derivative g y v ∧
    exists_real_invertible_intertwiner (fun z => f z - g z) y v = exists_real_invertible_intertwiner f y v - exists_real_invertible_intertwiner g y v ∧ directional_derivative (fun z => f z - g z) y v = directional_derivative f y v - directional_derivative g y v ∧
    exists_real_invertible_intertwiner (fun z => f z * g z) y v = f y * exists_real_invertible_intertwiner g y v + exists_real_invertible_intertwiner f y v * g y ∧
    directional_derivative (fun z => f z * g z) y v = f y * directional_derivative g y v + directional_derivative f y v * g y
  integral_of_derivation_valuation_bounds : ∀ (n : ℕ) (g : Space_1 n → ℂ) (y : Space_1 n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ prime_factors_at_chart g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : Space_1 n → ℂ) (y v : Space_1 n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → directional_derivative (fun z => h (l z)) y v = directional_derivative h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : Space_1 n → ℝ) (y v : Space_1 n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → complex_directional_term (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complex_directional_term f y v
  bound : ∀ (n : ℕ) (f : Space_1 n → ℝ) (y v a : Space_1 n), ‖complex_directional_term f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖exi_114 v a‖ ^ 2 ≤ exists_bounded_radical_certificate v * exists_bounded_radical_certificate a ∧ ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v ∧ exists_bounded_radical_certificate v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : Space_1 n → ℂ) (y v : Space_1 n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => exists_real_invertible_intertwiner g z v) y ∧ ContDiffAt ℝ ∞ (fun z => directional_derivative g z v) y

structure SecondDerivativeLinearity : Prop where
  second_derivative_rule : ∀ (n : ℕ) (f g : Space_1 n → ℝ) (c : ℝ) (y v : Space_1 n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    mem_weight_subgroup_of_block_diagonal (fun z => f z + g z) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v ∧ mem_weight_subgroup_of_block_diagonal (fun z => f z - g z) y v = mem_weight_subgroup_of_block_diagonal f y v - mem_weight_subgroup_of_block_diagonal g y v ∧
    mem_weight_subgroup_of_block_diagonal (fun z => c * f z) y v = c * mem_weight_subgroup_of_block_diagonal f y v ∧ mem_weight_subgroup_of_block_diagonal (fun _ => c) y v = 0 ∧
    mem_weight_subgroup_of_block_diagonal (fun z => f z * g z) y v = f y * mem_weight_subgroup_of_block_diagonal g y v + mem_weight_subgroup_of_block_diagonal f y v * g y + 2 * (complex_directional_term f y v * conj (complex_directional_term g y v)).re
  real_function_condition : ∀ (n : ℕ) (f g : Space_1 n → ℝ) (y v : Space_1 n),
    |mem_weight_subgroup_of_block_diagonal f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v)
  symm : ∀ (n : ℕ) (g : Space_1 n → ℂ) (y u v : Space_1 n), ContDiffAt ℝ 2 g y →
    directional_derivative (fun z => directional_derivative g z u) y v = directional_derivative (fun z => directional_derivative g z v) y u
  parts : ∀ (n : ℕ) (O : Set (Space_1 n)) (g θ : Space_1 n → ℂ) (v : Space_1 n), IsOpen O → ContDiffOn ℝ ∞ g O → analytic_on_domain_1 O θ →
    analytic_on_domain_1 O (fun z => g z * θ z) ∧ analytic_on_domain_1 O (fun z => conj (θ z)) ∧ analytic_on_domain_1 O (fun z => exists_real_invertible_intertwiner θ z v) ∧
    analytic_on_domain_1 O (fun z => directional_derivative θ z v) ∧ ∫ y in O, g y * exists_real_invertible_intertwiner θ y v = -∫ y in O, exists_real_invertible_intertwiner g y v * θ y ∧
    ∫ y in O, g y * directional_derivative θ y v = -∫ y in O, directional_derivative g y v * θ y
  local_derivation_defect_sum : ∀ (n k : ℕ) (t : Fin k → Space_1 n → ℝ) (φ : Space_1 n → ℝ) (y a : Space_1 n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → local_derivation_defect (∑ i, t i) φ y a b = ∑ i, local_derivation_defect (t i) φ y a b
  real_function_family_condition : ∀ (n : ℕ) (τ τ' φ φ' : Space_1 n → ℝ) (y a : Space_1 n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → local_derivation_defect τ φ y a b = local_derivation_defect τ' φ' y a b) ∧ (y ∉ tsupport τ → local_derivation_defect τ φ y a b = 0)

def analytic_coordinate_condition_16 : Prop := ∀ (n : ℕ) (φ τ : Space_1 n → ℝ) (α : Space_1 n → Space_1 n) (b : Space_1 n → ℂ)
  (γ : Fin n → Fin n → Space_1 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → chart_coefficient_condition univ α γ → local_differential_condition univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => local_derivation_defect τ φ y (α y) (b y)) ∧ ∫ y, local_derivation_defect τ φ y (α y) (b y) ≤ 0

def integrable_derivation_defect_integral_nonpos : Prop := ∀ (n : ℕ) (O : Set (Space_1 n)) (φ τ : Space_1 n → ℝ) (α : Space_1 n → Space_1 n) (b : Space_1 n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → preserves_valuation_coloring O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  chart_coefficient_condition O α 0 → local_differential_condition O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => local_derivation_defect τ φ y (α y) (b y)) O ∧ ∫ y in O, local_derivation_defect τ φ y (α y) (b y) ≤ 0

def frame_genus_sum_condition : Prop := ∀ (n : ℕ) (B : Set (Space_1 n)) (τ : Space_1 n → ℝ), IsOpen B → preserves_valuation_coloring B τ →
  ∃ (k : ℕ) (O : Fin k → Set (Space_1 n)) (t : Fin k → Space_1 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ preserves_valuation_coloring (O i) (t i)) ∧ τ = ∑ i, t i

def analytic_differentiability_condition_24 : Prop := ∀ (n : ℕ) (B Q : Set (Space_1 n)), domain_condition B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (Space_1 n)) (κ : Space_1 n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, exists_bounded_radical_certificate v ≤ mem_weight_subgroup_of_block_diagonal κ y v

def exponential_decay_with_directional_bound : Prop := ∀ (n : ℕ) (B Q : Set (Space_1 n)) (τ : Space_1 n → ℝ), domain_condition B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (Space_1 n)) (τ' : Space_1 n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ preserves_valuation_coloring W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : Space_1 n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, mem_weight_subgroup_of_block_diagonal τ' y v ≤ τ' y * mem_weight_subgroup_of_block_diagonal κ y v + ε * exists_bounded_radical_certificate v

def LocalMarkedLineData : Prop := ∀ (n : ℕ) (s : Space_1 n → ℝ) (y v : Space_1 n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + mem_weight_subgroup_of_block_diagonal s y v →
    L + mem_weight_subgroup_of_block_diagonal s y v ≤ (3 - s y - Real.exp (s y)) * L - mem_weight_subgroup_of_block_diagonal (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖complex_directional_term (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def analytic_differential_condition_10 : Prop := ∀ (n : ℕ) (y : Space_1 n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : Space_1 n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + exists_bounded_radical_certificate (G z))) y ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (fun z => Real.log (δ + exists_bounded_radical_certificate (G z))) y v) ∧
  ∀ l : Space_1 n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    mem_weight_subgroup_of_block_diagonal (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def CutOutInWeight_1 : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖directional_derivative h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def polynomial_nonzero_locus_exhaustion : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (Space_1 n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, domain_condition (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def admissible_prime_weights : Prop := ∀ (n : ℕ) (a : Space_1 (n + 1)),
  (∀ z, AnalyticAt ℂ (exists_monic_annihilator_of_commute a) z ∧ ‖exists_monic_annihilator_of_commute a z‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate a) * (1 + exists_bounded_radical_certificate z) ∧ (exists_monic_annihilator_of_commute a z = 0 ↔ exists_map_of_aeval_eq_zero_iff a (Fin.tail z) = z) ∧
    exists_bounded_radical_certificate z = ‖z 0‖ ^ 2 + exists_bounded_radical_certificate (Fin.tail z : Space_1 n)) ∧ Differentiable ℂ (exists_map_of_aeval_eq_zero_iff a) ∧
  ∀ (G : Space_1 n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def analytic_derivative_condition : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def weighted_integral_identity : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → Space_1 n)) (a : Y → Space_1 n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → Space_1 n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, exi_114 (α x) (t x) ∂μ = 0) ∧
    ∫ x, exists_bounded_radical_certificate (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, exists_bounded_radical_certificate (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → Space_1 n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, exi_114 (v x) (t x) ∂μ = 0) →
      ∫ x, exi_114 (v x) (a x) ∂μ = ∫ x, exi_114 (v x) (Real.exp (-ψ x) • α x) ∂μ

def domination_or_nonnegative_separator : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def PolynomialEliminationData : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
