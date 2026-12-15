import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A

open Complex Metric

noncomputable section

def complex_derivative_condition : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    complex_function_growth_condition μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → complex_function_growth_condition μ' κ' ρ f ζ

theorem complex_differentiability : complex_derivative_condition := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖complex_structure_intertwine l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖complex_structure_intertwine l f ζ‖ * ρ ^ l := by gcongr

theorem one_le_growth_constant {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : complex_function_growth_condition μ κ ρ f ζ) : 1 ≤ κ := h.1

def weighted_function_value {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def weighted_derivative_table {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => complex_structure_intertwine (k : ℕ) (weighted_function_value g w i) 0

def complex_polynomial_family_eval {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * eval_product_coeff_relation ((k : ℂ) * u)

def exists_polynomial_specialization {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  complex_polynomial_family_eval (weighted_derivative_table K g w) u

def period_differentiability_condition_1 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖eval_product_coeff_relation u‖ ≤ 1 / 4 →
        ‖weighted_complex_sum g w u - exists_polynomial_specialization K g w u‖ ≤
          C * ‖weighted_derivative_table K g w‖ * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ matrix_point_compatibility, weighted_complex_sum g w u ≠ 0) → weighted_derivative_table K g w ≠ 0)

theorem power_sum_expansion {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    weighted_complex_sum g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * weighted_function_value g w i (eval_product_coeff_relation u) := rfl

theorem exp_nat_mul_1 (k : ℕ) (u : ℂ) : eval_product_coeff_relation ((k : ℂ) * u) = eval_product_coeff_relation u ^ k := by
  unfold eval_product_coeff_relation
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem weighted_derivative_table_zero {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    weighted_derivative_table K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : weighted_function_value g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [weighted_function_value]
  simp only [weighted_derivative_table, h0, complex_structure_intertwine, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem weighted_derivative_table_one_ne_zero :
    weighted_derivative_table 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [weighted_derivative_table, weighted_function_value, complex_structure_intertwine] at h0

end

end EllipticFunctionArithmetic.A
