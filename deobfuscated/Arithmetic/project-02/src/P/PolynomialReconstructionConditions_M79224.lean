module
public import P.ValuativeRankOneBounds_M87544

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def bivariate_eval_term (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace ValuativeRankOneBounds

variable (σ : ValuativeRankOneBounds) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.FilteredRationalSection → k[X][Y])

abbrev bivariate_polynomial_value (w : ℕ) (u : k[X][Y]) : K := bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) σ.eight_times_genus_sub_one w u

abbrev section_value (s : σ.FilteredRationalSection) : K := σ.bivariate_polynomial_value ξ υ G (σ.wt s) (N s)

def chart_coordinate (c : σ.Γ) (j : Fin 3) : K := σ.bivariate_polynomial_value ξ υ G 4 (N (σ.s c j))

abbrev x_coord (c : σ.Γ) : K := triple_invariant (σ.chart_coordinate ξ υ G N c)

abbrev affine_y (c : σ.Γ) : K := ternary_expression (σ.chart_coordinate ξ υ G N c)

def weighted_bivariate_value (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  bivariate_eval_term (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (G c) σ.eight_times_genus_sub_one w u *
    rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ^ w

abbrev valuation_class_condition (c : σ.Γ) (P : PadicComplexValuation k K) : Prop := iterated_derivative_bound (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (G c) P

structure MonicFamilyConditions : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.eight_times_genus_sub_one
  degree_condition_2 : ∀ c, bivariate_total_degree_le_1 σ.eight_times_genus_sub_one (G c)
  ne_zero : ∀ c, σ.chart_coordinate ξ υ G N c 0 ≠ 0
  energy_gap_le_perturbed_norm_sq : ∀ c, PlaneFunctionFieldPresentation (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (G c)
  valuation_growth_of_transcendental : ∀ c, valuation_tuple_condition k (σ.x_coord ξ υ G N c)
  inherited_polynomial_eq : σ.x_coord ξ υ G N σ.subfield_degree_condition_holds_1 = ξ
  polynomial_data_eq : σ.affine_y ξ υ G N σ.subfield_degree_condition_holds_1 = υ

variable [IsAlgClosed k] [Mie_100 k K]

structure PolynomialReconstructionConditions : Prop where
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.eight_times_genus_sub_one
  exists_chart_for_parameter_fiber : ∀ c, SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) (σ.chart_coordinate ξ υ G N c) (G c)
  inherited_polynomial_eq : σ.x_coord ξ υ G N σ.subfield_degree_condition_holds_1 = ξ
  polynomial_data_eq : σ.affine_y ξ υ G N σ.subfield_degree_condition_holds_1 = υ
  mem : ∀ s, σ.section_value ξ υ G N s ∈ power_span_1 k ξ (σ.wt s)
  cover : ∀ P, σ.valuation_class_condition ξ υ G N (σ.base 0) P ∨ σ.valuation_class_condition ξ υ G N (σ.base 1) P
  aeval_unramified_of_derivations_eq_zero : ∀ P : PadicComplexValuation k K, -1 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ

variable {σ}

structure PolynomialValueReconstruction (x : σ.ChartCoefficientIndex → k) (ξ υ : K) : Prop extends σ.PolynomialReconstructionConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) where
  value : ∀ c s, σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) s =
    σ.weighted_bivariate_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c (σ.wt s) (auxiliary_variable_polynomial_transform x c s)

end ValuativeRankOneBounds

variable [IsAlgClosed k] [Mie_100 k K]

structure PolynomialDegreeParameters.DistinctSpecializationData {σ : ValuativeRankOneBounds} (β : PolynomialDegreeParameters σ) (ξ : K) (h : σ.FilteredRationalSection → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  valuation_growth_of_transcendental : valuation_tuple_condition k (aeval ξ π)
  aeval_unramified_of_derivations_eq_zero : ∀ P : PadicComplexValuation k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    order_at_place k (aeval ξ π) P = 0
  derivation_estimate_of_squarefree : ∀ (P : PadicComplexValuation k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.eight_times_genus_sub_one * β.d), P.valuation_pow_degree_le_of_total_degree_le (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      order_at_place k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (h β.eta) + σ.wt β.eta * relative_derivation_at k ξ P = 1 ∧
      derivation_regular_at ((σ.wt (β.top i e) : ℤ) • relative_derivation_at k ξ) (h (β.top i e)) P ∧
      derivation_regular_at ((σ.wt (β.bot i e) : ℤ) • relative_derivation_at k ξ) (h (β.bot i e)) P
  infinity : ∀ P : PadicComplexValuation k K, ¬P.1 ξ ≤ 1 → P.valuation_pow_degree_le_of_total_degree_le ξ = -1 ∧ P.valuation_pow_degree_le_of_total_degree_le (aeval ξ π) = -β.d

end w_arith.scalar_extension_condition_1
