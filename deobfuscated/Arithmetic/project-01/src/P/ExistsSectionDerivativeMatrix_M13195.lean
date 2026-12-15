import Mathlib
import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def pow_smul_mem_filtration {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def polyradius_norm {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def convergent_power_series {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | polyradius_norm ρ f < ⊤}

def polyradius_condition {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def analytic_power_series (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, polyradius_condition ρ ∧ polyradius_norm ρ f < ⊤}

def eval_mv_power_series {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • pow_smul_mem_filtration y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := eval_mv_power_series x f

def paired_residue_index {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (paired_residue_index γ β) f

open Classical in
def power_series_inl {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def right_monomial_series {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (paired_residue_index 0 β) 1

open Classical in
def restrict_series_degree {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def option_complex_coordinates {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def period_exponent_projection {Y R NilpotentPeriodMap : Type} (γ : Y ⊕ (R ⊕ NilpotentPeriodMap) →₀ ℕ) : NilpotentPeriodMap →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def series_family_representation {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ analytic_power_series σ) ∧ f = ∑ j, h j * a j

def exists_section_derivative_matrix {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def stable_polynomial_ideals {V : Type} (complex_block_matrix : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ complex_block_matrix → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (complex_block_matrix : Set V), f ∈ 𝔭 → f = 0}

def section_derivative_polynomial_condition : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    polyradius_norm ρ (f + g) ≤ polyradius_norm ρ f + polyradius_norm ρ g ∧
      polyradius_norm ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * polyradius_norm ρ f ∧ polyradius_norm ρ 1 = 1

def section_analytic_polynomial_condition : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    polyradius_norm ρ (f * g) ≤ polyradius_norm ρ f * polyradius_norm ρ g

def analytic_section_polynomial_condition : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, polyradius_norm ρ f ≤ polyradius_norm ρ' f

def has_sum_coeff_and_polyradius_norm_le : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), polyradius_condition ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, polyradius_norm ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        polyradius_norm ρ f ≤ ∑' k, polyradius_norm ρ (F k)

def mv_power_series_eval_algebra_laws : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ convergent_power_series ρ, ∀ g ∈ convergent_power_series ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • pow_smul_mem_filtration y α) (eval_mv_power_series y f) ∧
          ‖eval_mv_power_series y f‖ ≤ (polyradius_norm ρ f).toReal ∧ eval_mv_power_series y (f + g) = eval_mv_power_series y f + eval_mv_power_series y g ∧
          eval_mv_power_series y (f * g) = eval_mv_power_series y f * eval_mv_power_series y g ∧ eval_mv_power_series y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, eval_mv_power_series y (c • f) = c • eval_mv_power_series y f

def analytic_at_zero_iff_eventually_power_series : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ analytic_power_series σ, Φ =ᶠ[𝓝 0] ev f

def analytic_series_eq_of_eventually_eq : Prop :=
  ∀ f ∈ analytic_power_series Unit, ∀ g ∈ analytic_power_series Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def restricted_power_series_error_bound : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → polyradius_norm (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - restrict_series_degree S n f) x‖ ≤
      (polyradius_norm (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def analytic_polynomial_hypothesis_7 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_arg_6037 : Λ → ℝ≥0) (h_ge_2 : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    polyradius_norm (Sum.elim h_arg_6037 h_ge_2) f = ∑' β : X →₀ ℕ, polyradius_norm h_arg_6037 (slice f β) * wt h_ge_2 β

def analytic_series_condition_1 : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → polyradius_norm ρ' g ≤ polyradius_norm ρ f

def reindex_power_series_1 {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def power_series_evaluation_compatibility_1 : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_arg_6037 : Λ → ℝ≥0) (h_ge_2 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), polyradius_norm (Sum.elim h_arg_6037 h_ge_2) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_arg_6037 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_ge_2 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * pow_smul_mem_filtration x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (power_series_inl (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (reindex_power_series_1 e f) y = ev f (fun i => y (e i)))

def coordinate_norm_bound_1 : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), polyradius_condition ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, polyradius_norm ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ convergent_power_series ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, polyradius_norm ρ (h j) * wt ρ (α j) ≤ 2 * polyradius_norm ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def analytic_polynomial_hypothesis_5 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ analytic_power_series σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      polyradius_norm (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def analytic_polynomial_family : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ analytic_power_series (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ analytic_power_series (Option Y), ∃ h ∈ analytic_power_series (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def analytic_polynomial_condition_95 : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (option_complex_coordinates s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def analytic_series_condition : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ analytic_power_series σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, polyradius_condition ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ convergent_power_series ρ, series_family_representation (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, polyradius_norm ρ (h j) ≤ (C : ℝ≥0∞) * polyradius_norm ρ f

def analytic_polynomial_condition_5 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ analytic_power_series σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, series_family_representation (fun x : F => (x : MvPowerSeries σ ℂ)) f

def analytic_slice_decomposition : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ analytic_power_series (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ analytic_power_series (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, power_series_inl (slice Φ β) * right_monomial_series β * U β

def analytic_section_polynomial_bound : Prop :=
  ∀ (Y NilpotentPeriodMap : Type) [Fintype Y] [Fintype NilpotentPeriodMap] (ℓ : ℕ)
    (lt : (NilpotentPeriodMap →₀ ℕ) → (NilpotentPeriodMap →₀ ℕ) → Prop), IsStrictTotalOrder (NilpotentPeriodMap →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : NilpotentPeriodMap → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → NilpotentPeriodMap →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (β i) = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (β' i)) ∧
      ∀ Φ ∈ analytic_power_series (Y ⊕ NilpotentPeriodMap), ∃ h_arg_6216 ∈ analytic_power_series (Y ⊕ (Fin r ⊕ NilpotentPeriodMap)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ NilpotentPeriodMap) →₀ ℕ, MvPowerSeries.coeff γ h_arg_6216 ≠ 0 →
          MvPowerSeries.coeff γ' h_arg_6216 ≠ 0 → AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (period_exponent_projection γ) = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (period_exponent_projection γ') →
          period_exponent_projection γ = period_exponent_projection γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : NilpotentPeriodMap → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, pow_smul_mem_filtration ν (β i) = lam i * pow_smul_mem_filtration ν (β' i)) →
          ev h_arg_6216 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def analytic_evaluation_condition : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((exists_section_derivative_matrix h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((exists_section_derivative_matrix h x).submatrix e₁ e₂).det = 0) →
    (exists_section_derivative_matrix h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def section_derivative_analytic_chart_condition : Prop :=
  ∀ (V : Type) [Fintype V] (complex_block_matrix : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (stable_polynomial_ideals complex_block_matrix G).Finite ∧ (stable_polynomial_ideals complex_block_matrix G).ncard ≤ δ ^ (Fintype.card V - complex_block_matrix.card)

def analytic_image_condition_3 : Prop :=
  section_derivative_polynomial_condition → section_analytic_polynomial_condition → analytic_section_polynomial_condition → has_sum_coeff_and_polyradius_norm_le → mv_power_series_eval_algebra_laws → analytic_at_zero_iff_eventually_power_series → analytic_series_eq_of_eventually_eq → restricted_power_series_error_bound → analytic_polynomial_hypothesis_7 → analytic_series_condition_1 → power_series_evaluation_compatibility_1 → coordinate_norm_bound_1 → analytic_polynomial_hypothesis_5 → analytic_polynomial_family → analytic_series_condition → analytic_polynomial_condition_5 →
    analytic_slice_decomposition → analytic_section_polynomial_bound → analytic_evaluation_condition → section_derivative_analytic_chart_condition →
      AnalyticFieldExtensions_1.F.analytic_division_with_remainder ∧ AnalyticFieldExtensions_1.F.finite_monomial_expansion ∧ AnalyticFieldExtensions_1.F.uniform_polynomial_remainder_bound ∧ AnalyticFieldExtensions_1.F.analytic_polynomial_lift_condition ∧ section_derivative_analytic_chart_condition

theorem polyradius_norm_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : polyradius_norm ρ 0 = 0 := by
  simp [polyradius_norm]

theorem supported_degree_of_not_mem_univ (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem empty_monomial_order_conditions :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end AnalyticFieldExtensions_1.B
