import P.IsAdicCompleteSpanGenerator_M24403
import P.ExistsUniformTraceBound_M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

abbrev o097893 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (PolynomialElimination_2.RelationTerm dep)

def uniform_local_approximation_condition {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : LocalMatrixApproximation dep → ℝ → Prop) : Prop :=
  ∀ S : LocalMatrixApproximation dep, S.P.ε ≤ ε₀ → Q S C

def measure_comparison_principle : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (bounded_real_vectors B (N + s)) ≤ (1 + is_adic_complete_span_singleton (Fintype.card B) * (s / N)) * volume.real (bounded_real_vectors B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (EquivariantDomainMap τ (c + s) (N + s)) ≤ volume.real (EquivariantDomainMap τ c N) + is_adic_complete_span_singleton (Fintype.card B) * (s / N) * volume.real (bounded_real_vectors B N)

def finite_measure_condition_3 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniform_local_approximation_condition dep (annihilate_creation_prod_of_vanish (o097893 dep)) 1 fun S C => ∃ t, S.GeneralPosition_1 t C

def finite_measure_hypothesis : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : LocalMatrixApproximation dep),
  S.polynomial_measure_constant_2 * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤
    (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.polynomial_measure_constant_2 * ((1 + isa_101 (o097893 dep) * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N))

def finite_measure_decomposition_condition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : LocalMatrixApproximation dep), ∃ V' : ℝ,
  S.polynomial_measure_constant_2 * V' ≤ (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ∧
  (1 - fueter_polya_constant (o097893 dep) * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ V'

def finite_measure_condition_25 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : LocalMatrixApproximation dep)
  (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ), PolynomialMeasure_5.DifferentialHeightData τ →
  PolynomialMeasure_5.is_analytic_over_of_involution_preserving S τ (c + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) ≤
    PolynomialMeasure_5.is_analytic_over_of_involution_preserving S τ c S.P.N + fueter_polya_bound (o097893 dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_measure_comparison_1 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : LocalMatrixApproximation dep) t,
  S.GeneralPosition_1 t C₀ → ∀ (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c c' : ℝ), PolynomialMeasure_5.DifferentialHeightData τ →
  c + Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ c' + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ →
  PolynomialMeasure_5.lie_102 S τ c * eta_100 (S.one_le_valuation_of_integral_ratios t) ≤ PolynomialMeasure_5.is_analytic_over_of_involution_preserving S τ c' S.P.N + fueter_polya_threshold (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_measure_condition_26 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_local_approximation_condition dep (fueter_polya_bound_1 (o097893 dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_average_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_local_approximation_condition dep (growth_constant (o097893 dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    eta_100 (⊤ : S.m.N.Sub Unit) - eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_coordinate_measure_bound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  uniform_local_approximation_condition dep C ε₀ fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ Z, S.X.Pol_101 S.P ≤ Z → Z ≤ S.X.M S.P →
    |eta_100 (S.exists_compact_nonvanishing_control_1 t Z) - (eta_100 Z - eta_100 (S.X.Pol_101 S.P))| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_measure_condition_33 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  finite_coordinate_measure_bound dep C₀ (real_growth_constant (o097893 dep) C₀) 1

def pair_compatibility : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_local_approximation_condition dep (pairing_growth_constant (o097893 dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ z T θ, (exists_field_extension_of_integral dep T).Nonempty →
    Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_event z T θ)) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def fractional_transform_condition : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_local_approximation_condition dep (real_growth_factor (o097893 dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : PolynomialElimination_2.RelationTerm dep, 1 / 2 ≤ ω β.1.1) →
    Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_subspace ω γ)) (S.subobject_of_weighted_submodule t (S.weighted_height_submodule ω γ)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def dependency_measure_bound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  uniform_local_approximation_condition dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : BoundedLatticePairs α),
    (x.box_parametrization_principle fun a => S.Pair (Z a) (b a)) → (y.box_parametrization_principle fun a => S.Pair (Z a) (b a)) →
    |Con_101.rel (x.eval Z) (y.eval Z) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 (x.eval b) (y.eval b) /
      Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤ C * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P

def finite_measure_condition_29 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), dependency_measure_bound dep (pairing_bound_1 (o097893 dep)) 1

def affine_relation_system_with_error_bounds : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < pairing_error_bound (Fintype.card B) n ε ∧ 0 < fueter_polya_error_1 (Fintype.card B) n ε ∧
  ∀ σ, fueter_polya_error_2 (Fintype.card B) n ε ≤ σ → ∃ P : HomogeneousEliminationData, P.A = pairing_error_bound (Fintype.card B) n ε * σ ∧
    P.N = ε / pairing_error_bound (Fintype.card B) n ε * σ ∧ P.R = error_scale (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.AffineRelationSystem j (σ ^ 2) ∧ fueter_polya_error_1 (Fintype.card B) n ε ≤ P.r * volume.real (bounded_real_vectors B P.N)

def finite_family_measure_condition_1 : Prop := measure_comparison_principle
def finite_measure_additivity : Prop := finite_measure_condition_3
def finite_measure_monotonicity : Prop := measure_comparison_principle → finite_measure_hypothesis
def finite_measure_normalization : Prop := measure_comparison_principle → finite_measure_decomposition_condition
def finite_measure_comparison_2 : Prop := measure_comparison_principle → finite_measure_condition_25
def finite_measure_invariance : Prop := finite_measure_condition_25 → finite_measure_comparison_1
def finite_measure_product : Prop := finite_measure_hypothesis → finite_measure_condition_26
def finite_measure_projection : Prop := finite_measure_decomposition_condition → finite_average_bound
def finite_measure_restriction : Prop := finite_measure_condition_26 → finite_average_bound → finite_measure_condition_33
def finite_measure_extension : Prop := finite_measure_condition_33 → finite_measure_condition_25 → finite_measure_comparison_1 → pair_compatibility
def finite_measure_bound_2 : Prop := finite_measure_condition_33 → finite_measure_condition_26 → finite_measure_comparison_1 → fractional_transform_condition
def finite_measure_compatibility : Prop := finite_measure_condition_3 → pair_compatibility → fractional_transform_condition → finite_measure_condition_33 → finite_measure_condition_26 → finite_measure_condition_29

end w_arith.E.ConstantFamily_1
