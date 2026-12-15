import Mathlib
import P.ArithmeticAction_M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A

open Complex Metric

noncomputable section

def complex_function_growth_condition (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  1 ≤ κ ∧ DifferentiableOn ℂ f (ball ζ (2 * ρ)) ∧
    ∃ l ≤ μ, complex_structure_intertwine l f ζ ≠ 0 ∧ ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ κ * ‖complex_structure_intertwine l f ζ‖ * ρ ^ l

def exists_aeval_compatible_specialization (μ : ℕ) (κ : ℝ) : ℝ := 1 / (16 * κ * 8 ^ (μ + 1))

def sig (μ : ℕ) : ℝ := ((4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2))⁻¹ / 2

def Num_100 {I : Type} (b : I → ℝ) (N : I → ℤ) (L s : ℝ) : Prop :=
  ∃ k, ∀ l, l ≠ k → L * b l * Real.exp ((N l : ℝ) * s) ≤ b k * Real.exp ((N k : ℝ) * s)

def weighted_complex_sum {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  ∑ i : Fin (δ + 1), u ^ (i : ℕ) * ∑ j, w i j * g j (eval_product_coeff_relation u)

def LieRepresentationData : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im}

def closed_ball_cauchy_estimate : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ l : ℕ, ‖complex_structure_intertwine l f ζ‖ * ρ ^ l ≤ M

def differential_independence_condition_8 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ (n : ℕ) (t : ℂ), ‖t - ζ‖ ≤ ρ / 2 →
      ‖f t - ∑ j ∈ Finset.range n, complex_structure_intertwine j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n

def derivative_rank_condition : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → complex_function_growth_condition μ κ ρ f ζ → ∀ t : ℂ, ‖t - ζ‖ ≤ ρ / 2 →
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), complex_structure_intertwine j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖complex_structure_intertwine l f ζ‖ * ‖t - ζ‖ ^ l)

def derivative_rank_hypothesis : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f matrix_point_compatibility → (∃ u ∈ matrix_point_compatibility, f u ≠ 0) → {u | u ∈ matrix_point_compatibility ∧ f u = 0}.Countable

def differential_independence_condition_5 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, (∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) →
      ∀ ζ ∈ K, complex_function_growth_condition μ κ ρ (fun u => ∑ j, v j * g j u) ζ

def prime_power_differential_independence_condition : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) → LinearIndependent ℂ (fun j => fun u : Ω => g j u) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, ∀ ζ ∈ K,
      (v ≠ 0 → complex_function_growth_condition μ κ ρ (fun u => ∑ j, v j * g j u) ζ) ∧
        ∃ l ≤ μ, ‖v‖ ≤ κ * ‖complex_structure_intertwine l (fun u => ∑ j, v j * g j u) ζ‖

def differential_independence_condition_2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ),
    (∀ i, 0 ≤ b i) → Function.Injective N → 1 < L →
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ Num_100 b N L s → ∃ j, |s - c j| < Real.log L

def differential_linear_condition : Prop :=
  ∀ (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ),
    (∀ j i, 0 ≤ b j i) → (∀ j, Function.Injective (N j)) → 1 < L →
    ∑ j, Fintype.card (I j) ^ 2 ≤ P →
    ∃ i : ℕ, i ≤ P ∧ ∀ j, Num_100 (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L)

def root_pairing_trichotomy_2 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → complex_function_growth_condition μ κ ρ f ζ →
    {z | z ∈ ball ζ (exists_aeval_compatible_specialization μ κ * ρ) ∧ f z = 0}.encard ≤ μ

def derivative_independence : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (t : ℂ) (s : ℝ), 0 < ρ → complex_function_growth_condition μ κ ρ f t → 0 < s →
    s ≤ exists_aeval_compatible_specialization μ κ * ρ → (∀ z ∈ ball t s, f z ≠ 0) →
    ∀ z ∈ ball t (sig μ * s), ‖f z‖ ≤ 2 * ‖f t‖

def differential_independence_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
    (U : Set ℂ) (ζ : ℂ) (h σ r η : ℝ), 0 < h → 0 < σ → 0 < r → 0 ≤ η → U ⊆ ball ζ (2 * h) →
    (∀ u0 ∈ U, ∀ a, DifferentiableOn ℂ (F a) (ball u0 (σ * h)) ∧ F a u0 ≠ 0 ∧
      ∀ z ∈ ball u0 (σ * h), ‖F a z‖ ≤ 2 * ‖F a u0‖) →
    (∀ u ∈ U, ∀ u0 ∈ U, ∀ a, ∃ lam : ℂ, ‖lam • c a u - F a u‖ ≤ η * ‖F a u0‖) →
    AuxiliaryPolynomialBounds c r η U ((8 / (r * σ) + 2) ^ 2)

def local_analytic_sublevel_bound_1 : Prop :=
  ∀ (μ : ℕ) (κ : ℝ) (m p : ℕ), ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_loc_1633 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ), complex_function_growth_condition μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_loc_1633 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η (ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def differential_span_condition_1 : Prop :=
  ∀ (δ : ℕ) (φ : Fin (δ + 1) → ℂ → ℂ), (∀ u ∈ matrix_point_compatibility, ∑ i : Fin (δ + 1), u ^ (i : ℕ) * φ i (eval_product_coeff_relation u) = 0) →
    ∀ i, ∀ u ∈ matrix_point_compatibility, φ i (eval_product_coeff_relation u) = 0

def derivative_rank_condition_1 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ w : Fin (δ + 1) → Fin N → ℂ, (∃ u ∈ matrix_point_compatibility, weighted_complex_sum g w u ≠ 0) →
      ∀ ζ ∈ LieRepresentationData, complex_function_growth_condition μ κ (1 / 4) (weighted_complex_sum g w) ζ

def independent_differentials_bound : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ q ∈ ball (0 : ℂ) 1, c a q α = ∑ j, w a α j * g j q) →
      (∀ a, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, c a q α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds c r η (closedBall 0 (1 / 4)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def independent_differentials_criterion : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η Y : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ matrix_point_compatibility, c a u α = weighted_complex_sum g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ matrix_point_compatibility, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → 2 ≤ Y →
      AuxiliaryPolynomialBounds c r η (R ∩ {u | u.im ≤ Y}) (C * r⁻¹ ^ 2 * Real.log (Y / η) ^ 2)

abbrev differential_basis_condition_4 : Prop := independent_differentials_criterion

theorem analytic_growth_const_one : complex_function_growth_condition 0 1 1 (fun _ => (1 : ℂ)) 0 := by
  refine ⟨le_rfl, differentiableOn_const _, 0, le_rfl, ?_, ?_⟩
  · simp [complex_structure_intertwine]
  · intro t _
    simp [complex_structure_intertwine]

theorem not_analytic_growth_zero (μ : ℕ) (κ ρ : ℝ) (ζ : ℂ) : ¬ complex_function_growth_condition μ κ ρ (fun _ => (0 : ℂ)) ζ := by
  rintro ⟨-, -, l, -, hl, -⟩
  apply hl
  simp [complex_structure_intertwine]

theorem prime_power_window_unit (b : Unit → ℝ) (N : Unit → ℤ) (L s : ℝ) : Num_100 b N L s :=
  ⟨(), fun l hl => absurd (Subsingleton.elim l ()) hl⟩

theorem not_prime_power_window_bool :
    ¬ Num_100 (fun _ : Bool => (1 : ℝ)) (fun i => if i then 1 else 0) 2 0 := by
  rintro ⟨k, hk⟩
  have h := hk (!k) (by cases k <;> simp)
  norm_num at h

theorem specialization_bound_pos (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 0 < exists_aeval_compatible_specialization μ κ := by
  unfold exists_aeval_compatible_specialization
  have : 0 < κ := by linarith
  positivity

end

end EllipticFunctionArithmetic.A
