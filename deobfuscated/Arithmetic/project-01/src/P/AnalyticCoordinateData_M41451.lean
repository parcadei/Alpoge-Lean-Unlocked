import P.PolynomialAtlasHypotheses_M88753
import P.PolynomialExpressionBoundMapOfMonomial_M54694

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev double_block_equiv (G : ℕ) := Fin G × Fin G
def zpow_mul_mem_padic_int_iff {G : ℕ} (T : WittCoordinateLift G) (p : double_block_equiv G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def complex_coordinate_degree_over_subfield {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def ultrafilter_limit_condition {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def differentiable_on_fderiv_apply {κ : Type} {G : ℕ} (η : WittCoordinateLift G → κ → ℂ) (T Δ : WittCoordinateLift G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure AnalyticCoordinateData (g r M : ℕ) where
  n : ℕ
  c₀ : is_admissible_complex_matrix g r M
  Ω : Set (WittCoordinateLift (g + r))
  φ : WittCoordinateLift (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  lie_102 : Countable k₀ ∧ F.Alg_100 ≤ k₀
  op : ∀ T ∈ Ω, T ∈ theta_coordinate_value_pow_four_transform g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[theta_coordinate_value_pow_four_transform g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : WittCoordinateLift (g + r) in 𝓝[theta_coordinate_value_pow_four_transform g r] T, φ T' = ψ T'
def AnalyticCoordinateData.η {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T : WittCoordinateLift (g + r)) : double_block_equiv (g + r) ⊕ is_admissible_complex_matrix g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (zpow_mul_mem_padic_int_iff T) (Sum.elim (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T) (𝒥.φ T))
def AnalyticCoordinateData.holds_for_admissible_forms {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) : Prop :=
  ∀ (z : ℕ) (ξ : double_block_equiv (g + r) ⊕ is_admissible_complex_matrix g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : WittCoordinateLift (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (differentiable_on_fderiv_apply 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, lie_subspace_compatible 𝔫 T ∧
      (∀ j, ∃ Δ ∈ eval_eq_sum_of_degree_cover 𝔫 T, differentiable_on_fderiv_apply (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      dyadic_quadratic_valuation_bound 𝔫 T + z ≤ complex_coordinate_degree_over_subfield C (fun p => ξ (.inl p)) + exi_111 C (co M T) ∧
      (∃ T₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, SmallRangeSequence 𝔮 T₁ → F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) C T ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₁) →
        ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ h_arg_8307, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔫 h_arg_8307 ∧ h_arg_8307 ≤ 𝔮 ∧ SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 T)
def finite_analytic_coordinate_cover : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, ∃ 𝒮 : Set (AnalyticCoordinateData g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.holds_for_admissible_forms) ∧
  ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def paired_orbit_test_and_nontriviality : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, ultrafilter_limit_condition K 𝒰 x ξ) ∧ ∀ ξ, ultrafilter_limit_condition K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, ultrafilter_limit_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def dedekind_ideal_property : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ coordinate_values : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * coordinate_values k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = coordinate_values k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ complex_coordinate_degree_over_subfield C x
def analytic_coordinate_differentiability_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)),
  Countable K → F.Alg_100 ≤ K → (∀ m, p m ∈ theta_coordinate_value_pow_four_transform g r) →
  (∀ p' : ℕ → WittCoordinateLift (g + r), (∀ m, p' m ∈ theta_coordinate_value_pow_four_transform g r) → ∃ q ∈ theta_coordinate_value_pow_four_transform g r, ∃ q' ∈ theta_coordinate_value_pow_four_transform g r, ∃ c₀ h_loc_21981, co M q c₀ ≠ 0 ∧
    co M q' h_loc_21981 ≠ 0 ∧ ultrafilter_limit_condition K 𝒰 (fun m => Sum.elim (F.exists_intermediate_field_with_indep_generators (co M) c₀ (p m)) (F.exists_intermediate_field_with_indep_generators (co M) h_loc_21981 (p' m)))
      (Sum.elim (F.exists_intermediate_field_with_indep_generators (co M) c₀ q) (F.exists_intermediate_field_with_indep_generators (co M) h_loc_21981 q'))) ∧
  ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), (∀ q ∈ theta_coordinate_value_pow_four_transform g r, ∀ c₀, co M q c₀ ≠ 0 →
      ultrafilter_limit_condition K 𝒰 (fun m => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p m)) (F.exists_intermediate_field_with_indep_generators (co M) c₀ q) → D.TwoPointTestFunction K 𝒰 p q) ∧
    ∀ q, D.TwoPointTestFunction K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.exists_column_choice_for_det_product K q) ∧ ∀ q', D.TwoPointTestFunction K 𝒰 p q' → D.exists_column_choice_for_det_product K q' = D.exists_column_choice_for_det_product K q
def analytic_chart_derivative_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) 𝔮,
  bounded_doubled_coordinates g 𝔲 ≤ 𝔮 → ∀ p, SmallRangeSequence 𝔮 p →
  ∃ (β : (Fin (D.total_degree_aeval_le_sq p) → ℂ) → WittCoordinateLift (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.total_degree_aeval_le_sq p) → ℂ) ρ, SmallRangeSequence 𝔮 (β w) ∧ β w ∈ D.exists_column_choice_for_det_product F.Alg_100 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g 𝔲) (β w) → y = 0

def local_coordinate_solution_condition : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (WittCoordinateLift (g + r))) (v : WittCoordinateLift (g + r) → ι → ℤ)
    (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ) (R : L → MvPolynomial (ι ⊕ double_block_equiv (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, period_matrix_bound_3 c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (zpow_mul_mem_padic_int_iff p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → double_block_equiv (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : WittCoordinateLift (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * zpow_mul_mem_padic_int_iff Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (zpow_mul_mem_padic_int_iff T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (zpow_mul_mem_padic_int_iff (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (zpow_mul_mem_padic_int_iff p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * zpow_mul_mem_padic_int_iff p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → WittCoordinateLift (g + r)) (d : ℂ → ι → ℂ), witt_curve_condition_1 T ∧ DifferentiablePointGerm d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ complex_family_growth 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (zpow_mul_mem_padic_int_iff (T t))) (R l) = 0
def finite_evaluation_comparison {G : ℕ} (U : Set (upper_half_plane_relation G ℂ)) (T : WittCoordinateLift G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => derivation_to_triples T * A * stacked_period_matrix T) '' U))
def matrix_comparison_of_valuative_condition {G : ℕ} (U : Set (upper_half_plane_relation G ℂ)) (T : WittCoordinateLift G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (derivation_to_triples T * A, A * stacked_period_matrix T)) '' U))
def differential_estimate_1 : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, SmallRangeSequence 𝔥 T₀ →
    (∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 T ↔ finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) T ≤ finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) T₀ ∧ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) T ≤ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) T₀) ∧
    (∀ T Δ : WittCoordinateLift (g + r), fromBlocks 0 Δ 0 0 ∈ exists_uniform_bound_of_small_sq_integral 𝔥 →
      finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) (T + Δ) = finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) T ∧ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) (T + Δ) = matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) T) ∧
    derivation_to_triples T₀ * transfer_invariant_valuation_predicate T₀ * stacked_period_matrix T₀ = 0 ∧ ∀ Δ : WittCoordinateLift (g + r),
      (derivation_to_triples Δ - derivation_to_triples 0) * transfer_invariant_valuation_predicate T₀ * stacked_period_matrix T₀ + derivation_to_triples T₀ * transfer_invariant_valuation_predicate T₀ * (stacked_period_matrix Δ - stacked_period_matrix 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, period_matrix_bound_3 c T → SmallRangeSequence 𝔥 T →
    ∃ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : upper_half_plane_relation (g + r) ℂ) i j - Y i j‖ ≤ C
def rank_locus_equations_and_tangent_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def tangent_condition_of_vanishing_derivatives : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, lie_subspace_compatible 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (double_block_equiv (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T₀, eval (zpow_mul_mem_padic_int_iff T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (zpow_mul_mem_padic_int_iff (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ eval_eq_sum_of_degree_cover 𝔩 T₀
def lie_membership_trace_criterion : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, period_matrix_bound_3 c T → SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 N →
  ∃ (h l : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    exists_uniform_bound_of_small_sq_integral 𝔥 = Submodule.span ℂ (Set.range fun k => toC (exists_derivation_over_algebraic_extension (h k))) ∧
    ∀ Y, Y ∈ exists_uniform_bound_of_small_sq_integral 𝔥 ↔ ∀ k, (toC (exists_derivation_over_algebraic_extension (l k)) * Y).trace = 0
def coordinate_derivative_condition : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ V (Z : FilteredRationalSection g r M 𝔲) (T : ℂ → WittCoordinateLift (g + r)), F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V →
  witt_curve_condition_1 T → T 0 ∈ Z.Pol_101 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, lie_subspace_compatible 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) →
    complex_family_growth (1 + dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 (T 0)) (T 0)) (exists_uniform_residue_bound T)) → D.theta_locus_at V (T 0)
def normalized_witness_ratio_conditions : Prop := IntegralMatrixHypotheses fun g r _ _ D => ∀ V, F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → ∀ p ∈ theta_coordinate_value_pow_four_transform g r,
  (∀ p' ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ p') → D.map_aeval_eq_zero_of_ker_le p' = D.map_aeval_eq_zero_of_ker_le p ∧ (D.theta_locus_at V p' → D.theta_locus_at V p)) ∧
  ∀ γ, laurent_series_compatible γ → F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (arithmeticAction_1 γ.1 '' V) ∧ D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 p) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p ∧
    (D.theta_locus_at (arithmeticAction_1 γ.1 '' V) (arithmeticAction_1 γ.1 p) → D.theta_locus_at V p)
def theta_locus_cardinality_criterion : Prop := IntegralMatrixHypotheses fun g r _ _ D => F.DistinctProjectiveOrbit (theta_coordinate_value_pow_four_transform g r) D.θ D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily

def finite_projective_specialization_locus : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  F.ProjectiveImageCriterion X θ 𝒯 → F.Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → F.DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.Closed_1 X (F.complex_point_set θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.exists_intermediate_field_with_indep_generators θ c₀ p i)) ∧ ¬ F.theta_locus_at X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.FilteredMatrixExpansion X θ σ p p' → ∀ d, F.complex_polynomial_ideal_degree_condition E d (θ p') →
        BoundedCoefficientFamily (sp p') (c * d ^ k)}.Finite
def adjoin_right_coordinate_eq_one (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def exists_map_of_aeval_eq_zero_iff {n : ℕ} (T : WittCoordinateLift (g + r)) (w : Fin n → ℂ) : WittCoordinateLift (g + (r + n)) :=
  pull (adjoin_right_coordinate_eq_one r n) T + idempotent_glue_mul g (diagonal (Fin.addCases (fun _ => 0) w))
def UniformTestBounds (cls : PolynomialListBounds) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, SmallRangeSequence 𝔮 T ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔮 ∧ V ∩ theta_coordinate_value_pow_four_transform g r ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T) ∧ cls g r M 𝔲 (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T))) ∧
  (∀ 𝔮 h_arg_10996 𝔟 T, SmallRangeSequence h_arg_10996 T → h_arg_10996 ≤ 𝔮 → SmallRangeSequence 𝔮 T → V = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T) → 𝔟 ≤ h_arg_10996 → h_arg_10996 ≤ 𝔟.normalizer →
    bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → ∃ h_arg_4013 admissible_subobject, LieSubalgebraReduction h_arg_10996 𝔟 h_arg_4013 admissible_subobject ∧ cls g r M admissible_subobject V) ∧
  ∀ n (h_arg_533 : Sub (r + n)), (∀ S', S' ∈ h_arg_533 ↔ ∃ S ∈ 𝔲, S' = (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n) →
    ∃ 𝔮 T₀, SmallRangeSequence 𝔮 T₀ ∧ bounded_doubled_coordinates g h_arg_533 ≤ 𝔮 ∧ cls g (r + n) M h_arg_533 (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g (r + n) M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ theta_coordinate_value_pow_four_transform g r, ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∀ w : Fin n → ℂ, SmallRangeSequence 𝔮 (exists_map_of_aeval_eq_zero_iff (arithmeticAction_1 γ.1 T) w)
def stabilizer_index_and_conjugate_bounds : Prop := UniformTestBounds box_parametrization_principle
def analytic_differentiability_condition_3 : Prop := ∀ cls, UniformTestBounds cls → polynomial_list_admissible cls → bounded_hypersurface_condition_2 cls
def valuation_extension_assumption : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => ∀ (n : ℕ) (h_arg_533 : Sub (r + n)) (D' : dist_le_of_observable_family_close g (r + n) M h_arg_533) (κ : Fin n → ℂ),
  (∀ S', S' ∈ h_arg_533 ↔ ∃ S ∈ 𝔲, S' = (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : is_admissible_complex_matrix g (r + n) M → is_admissible_complex_matrix g r M) (t : is_admissible_complex_matrix g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, exists_map_of_aeval_eq_zero_iff T (w k) ∈ theta_coordinate_value_pow_four_transform g (r + n) ∧ ∀ i, co M (exists_map_of_aeval_eq_zero_iff T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ k, D'.total_degree_aeval_le_sq (exists_map_of_aeval_eq_zero_iff T (w k)) = exi_111 K (D.θ T) + n ∧
      dyadic_quadratic_valuation_bound (witt_lie_lift h_arg_533 (exists_map_of_aeval_eq_zero_iff T (w k))) (exists_map_of_aeval_eq_zero_iff T (w k)) ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T + n) ∧
    ∃ k, dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T + n ≤ dyadic_quadratic_valuation_bound (witt_lie_lift h_arg_533 (exists_map_of_aeval_eq_zero_iff T (w k))) (exists_map_of_aeval_eq_zero_iff T (w k))
def analytic_coordinate_field_condition : Prop := ∀ cls, UniformTestBounds cls → bounded_hypersurface_condition_2 cls → polynomial_list_criterion cls

def analytic_zero_locus_closedness : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (f : WittCoordinateLift (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ theta_coordinate_value_pow_four_transform g r} →
  (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) {T ∈ theta_coordinate_value_pow_four_transform g r | f T = 0}
def analytic_derivative_condition_23 : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (h_arg_2979 : Set A' → Prop) (φ : Set A → Set A'), F.NoetherianHeightHypotheses X' 𝓕' → F.zilber_pink_height_bound_2 X' 𝓕' h_arg_2979 → is_subalgebra_orbit_image X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.Closed_1 X 𝓕 W} {W' | F.Closed_1 X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.Closed_1 X 𝓕 W → F.Closed_1 X 𝓕 W₁ → F.Closed_1 X 𝓕 (W ∪ W₁)) → F.Closed_1 X 𝓕 ∅ →
  (∀ S, is_subalgebra_orbit_image S ↔ F.Closed_1 X 𝓕 S ∧ h_arg_2979 (φ S)) →
  F.NoetherianHeightHypotheses X 𝓕 ∧ F.zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image ∧ F.exists_convex_interpolation_data X 𝓕 X = F.exists_convex_interpolation_data X' 𝓕' (φ X) ∧
    ((∀ V', F.matrix_domain_condition X' 𝓕' V' → V' ⊆ φ X → {W | F.domain_pair_condition X' 𝓕' h_arg_2979 V' W}.Finite) → F.witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image)
def zilber_pink_height_of_box_parametrization : Prop := polynomial_list_criterion box_parametrization_principle → small_parameter_valuation_of_germ_subgroup
def coordinate_analytic_differential_condition : Prop := polynomial_list_criterion witt_subspace_condition → small_parameter_valuation_of_matrix_subgroup
theorem submodule_condition_of_box_parametrization (h : polynomial_list_criterion box_parametrization_principle) : polynomial_list_criterion witt_subspace_condition := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end is_admissible_matrix
