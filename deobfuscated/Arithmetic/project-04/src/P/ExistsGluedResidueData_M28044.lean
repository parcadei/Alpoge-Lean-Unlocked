module
public import P.EvalWeightedHomogeneousScale_M68388
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace Corollaries_1.zilber_pink_conjecture_1
open MvPowerSeries IsLocalRing Module

abbrev GradedPowerSeriesAction (R : Type) : Type := MvPowerSeries (Fin 2) R

def map_of_equiv_add_smul (v : Fin 2 → ℂ) (F : GradedPowerSeriesAction ℂ) : GradedPowerSeriesAction ℂ := ∑ i, v i • pderiv i F

def shift_graded_action (μ : Fin 2 →₀ ℕ) (F : GradedPowerSeriesAction ℂ) : GradedPowerSeriesAction ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : GradedPowerSeriesAction ℂ) : GradedPowerSeriesAction (GradedPowerSeriesAction ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • shift_graded_action μ F

def power_series_derivative_condition : Prop := ∀ (F : GradedPowerSeriesAction ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((map_of_equiv_add_smul v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ T)

def analytic_differentiation_condition_7 : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : GradedPowerSeriesAction ℂ) (T : ℕ) (U : Γ → GradedPowerSeriesAction (GradedPowerSeriesAction ℂ)) (g : κ → GradedPowerSeriesAction ℂ)
  (f : Γ → κ → GradedPowerSeriesAction ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((map_of_equiv_add_smul v)^[k] (shift_graded_action μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (GradedPowerSeriesAction ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def kernel_local_power_decay : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] GradedPowerSeriesAction ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → GradedPowerSeriesAction ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (GradedPowerSeriesAction ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def exists_polynomial_of_growth : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def complex_partial_deriv (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def exists_glued_residue_data (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : GradedPowerSeriesAction ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (complex_partial_deriv 0)^[μ 0] ((complex_partial_deriv 1)^[μ 1] f) x

def power_series_inverse_condition : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : exists_polynomial_of_growth →ₐ[ℂ] GradedPowerSeriesAction ℂ, Function.Injective ι ∧ ∀ f, ι f = exists_glued_residue_data x f) ∧
  ∀ f ∈ exists_polynomial_of_growth, (∀ i, complex_partial_deriv i f ∈ exists_polynomial_of_growth ∧ exists_glued_residue_data x (complex_partial_deriv i f) = pderiv i (exists_glued_residue_data x f)) ∧
    (∀ y, exists_glued_residue_data x (fun z => f (z + y)) = exists_glued_residue_data (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((map_of_equiv_add_smul v)^[k] (exists_glued_residue_data x f))

def theta_analytic_condition : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ exists_polynomial_of_growth → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ exists_polynomial_of_growth ∧ h i ∈ exists_polynomial_of_growth) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : GradedPowerSeriesAction (GradedPowerSeriesAction ℂ), IsUnit U' ∧ shift (exists_glued_residue_data x₀ f) * U' = ∑ i, C (exists_glued_residue_data 0 (g i)) * map C (exists_glued_residue_data x (h i))

structure LatticeThetaFunction (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def Wei_100 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def exists_polynomial_of_independent_ratios (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, Wei_100 Λ η N u ∧ Wei_100 Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def exists_lattice_theta_function : Prop := ∀ Λ : PeriodPair, ∃ η θ, LatticeThetaFunction Λ η θ

def theta_zero_multiplicity_bound_1 : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  Wei_100 Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def ultrascale_valuation_condition : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ N : ℕ, (∀ f ∈ exists_polynomial_of_independent_ratios Λ η N, f ∈ exists_polynomial_of_growth ∧
    ∀ z i, Wei_100 Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', exists_polynomial_of_independent_ratios Λ η N * exists_polynomial_of_independent_ratios Λ η N' ≤ exists_polynomial_of_independent_ratios Λ η (N + N')) ∧ Module.rank ℂ (exists_polynomial_of_independent_ratios Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def mixed_polynomial_condition : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ exists_polynomial_of_independent_ratios Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ exists_polynomial_of_growth ∧ h i ∈ exists_polynomial_of_independent_ratios Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def dedekind_domain_extension_condition : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ exists_polynomial_of_independent_ratios Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → GradedPowerSeriesAction ℂ, ∃ h ∈ exists_polynomial_of_independent_ratios Λ η n, ∀ γ, (M : ℕ∞) ≤ (exists_glued_residue_data (x γ) h - y γ).order

def analytic_pair_condition (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ exists_polynomial_of_growth, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def period_point_derivative_condition (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def analytic_derivative_condition_108 : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ exists_polynomial_of_independent_ratios Λ η N, f ≠ 0 → analytic_pair_condition P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (exists_glued_residue_data x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ period_point_derivative_condition Λ P T (2 * N)

def period_subgroup_locus {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - scaled_period_vector Λ (a i) ∈ Λ.lattice}

def exists_high_order_zero : Prop := ∀ (Λ : PeriodPair) η θ, LatticeThetaFunction Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, period_matrix_sum_1 Λ c v k = 0) →
    ∃ f ∈ exists_polynomial_of_independent_ratios Λ η (p ^ 2), f ≠ 0 ∧ analytic_pair_condition (period_subgroup_locus Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def period_orbit_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  period_pair_condition_2 Λ → 1 ≤ T → period_point_derivative_condition Λ (period_subgroup_locus Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def analytic_derivative_bound_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  scaled_period_vector Λ a - scaled_period_vector Λ b ∈ Λ.lattice → a = b

def analytic_interpolation_condition : Prop := power_series_derivative_condition → analytic_differentiation_condition_7
def differentiability_condition_for_analytic_maps : Prop := power_series_derivative_condition → kernel_local_power_decay
def shifted_series_unit_identity : Prop := power_series_inverse_condition → theta_analytic_condition
def open_section_evaluation : Prop := theta_zero_multiplicity_bound_1 → ultrascale_valuation_condition
def analytic_polynomial_reduction_1 : Prop := ultrascale_valuation_condition → mixed_polynomial_condition
def formal_derivative_reduction : Prop := power_series_derivative_condition → power_series_inverse_condition → ultrascale_valuation_condition → dedekind_domain_extension_condition
def analytic_growth_condition_20 : Prop := power_series_derivative_condition → power_series_inverse_condition → theta_analytic_condition → analytic_differentiation_condition_7 → kernel_local_power_decay → theta_zero_multiplicity_bound_1 → ultrascale_valuation_condition →
  mixed_polynomial_condition → dedekind_domain_extension_condition → analytic_derivative_condition_108

structure AnalyticOrderCriteria : Prop where
  order : power_series_derivative_condition
  point_subgroup : analytic_interpolation_condition
  count : differentiability_condition_for_analytic_maps
  exists_nonsingular_derivative_matrix : power_series_inverse_condition
  analytic_continuation_2 : shifted_series_unit_identity
  theta : exists_lattice_theta_function
  zeros : theta_zero_multiplicity_bound_1
  exists_bihomogeneous_coordinates : open_section_evaluation
  translation : analytic_polynomial_reduction_1
  dedekind_extension_condition_holds_10 : formal_derivative_reduction
  place_estimate_of_extension_laws : analytic_growth_condition_20
  exists_ne_zero_congruent_abs_norm_le : exists_high_order_zero
  line : period_orbit_bound
  distinct : analytic_derivative_bound_3

theorem polynomial_elimination_of_matrix_cut (s : AnalyticOrderCriteria) : reduction_elimination_condition := by
  intro p _ Λ A c T hp hΛ hc hA hT h_loc_14253
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, pair_eq_code_of_equality, hper, h_loc_11950⟩ := s.exists_ne_zero_congruent_abs_norm_le Λ η θ hθ p A c _ hp hc hA h_loc_14253
  have exists_bihomogeneous_coordinates := s.exists_bihomogeneous_coordinates s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.place_estimate_of_extension_laws s.order s.exists_nonsingular_derivative_matrix (s.analytic_continuation_2 s.exists_nonsingular_derivative_matrix) (s.point_subgroup s.order) (s.count s.order) s.zeros exists_bihomogeneous_coordinates
    (s.translation exists_bihomogeneous_coordinates) (s.dedekind_extension_condition_holds_10 s.order s.exists_nonsingular_derivative_matrix exists_bihomogeneous_coordinates) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => scaled_period_vector Λ (a.1 i)) f hf pair_eq_code_of_equality hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.exists_nonsingular_derivative_matrix _).2 f ((exists_bihomogeneous_coordinates Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (h_loc_11950 v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end Corollaries_1.zilber_pink_conjecture_1
