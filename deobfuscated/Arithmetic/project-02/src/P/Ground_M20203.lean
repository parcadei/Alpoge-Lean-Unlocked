import P.BoundedHeightInterpolation_M57357
import P.ExistsIntegralCommutatorExpansion_M79455

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

structure Ground_1 : Prop where
  has_100 : Bou_101
  valuation_group_data : ValuationNormMeanHypotheses
  pow_dvd_of_mem_sup_span : compatible_valuation_reductions_exist

namespace Local_1

def ground_finite_submodule_condition : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L),
  (∀ i, S.d i = 2 * prime_matrix_condition_of_siegel_geometry L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.component_divisor i P = if ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β) = (S.X β.1).K β.2 + S.component_divisor β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0) → (q ∈ S.FilteredRationalSection n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.component_divisor i + E i)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.adj_100 β).2.val (q (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ n))

def finite_submodule_condition : Prop := uniform_frame_valuation_principle fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, IntegralValuationPresentation b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : FiniteFieldFamily L) (V : ResidueValuationFamily F S), CompatibleValuationReductions b V → ∀ i, IntegralValuationPresentation b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → IntegralValuationPresentation b (V.v i) f

def submodule_generation_bound_1 : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.cusp_norm_bounds X 1 (X.D f) i = (S.X i).D (M.red i f)

def ring_prime_ideal_condition : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → PeriodPairCorrespondence b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def chart_good_locus : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.AdjointInvariantProjector b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.filtration_data_of_injective_cast → M.v (S.adj_100 β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.filtration_data_of_injective_cast → ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.AdjointInvariantProjector b β ξ) ∧ ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a = m (x.val (M.par β)) ∧
    x.valuation_pow_degree_le_of_total_degree_le (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.valuation_pow_degree_le_of_total_degree_le a

def finite_family_submodule_condition : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le u = 0) →
  M.v β.1 u = 1 → β.2.finrank_le_sum_local_contributions 1 (M.red β.1 u - 1) → M.One b β u

def SmallPolynomialParametrization : Prop := local_section_principle_1 fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.Pol_101 β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.adj_100 β) ^ (k + 1))) * u

def has_rational_function_value : Prop := local_section_principle_1 fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.Pol_101 β,
  β.2.finrank_le_sum_local_contributions 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := local_section_principle_1 fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.monodromy_comparison_condition) y, β.2.finrank_le_sum_local_contributions 0 y →
  ∃ a ∈ M.Pol_101 β, M.red β.1 a = y ∧ (β ∈ S.filtration_data_of_injective_cast → M.red (S.adj_100 β).1 a = algebraMap L _ (β.2.val y))

def WeightedValuationFamily : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.AdjointInvariantProjector b β c →
  ∃ P : L → Place_1 Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).valuation_pow_degree_le_of_total_degree_le a = 0 ∧ b ((P l).val a) = s

def CompatiblePairingCone : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.gen X β) = X.K x) ∧
  M.complex_differentiable_iff_antilinear_zero X (-1) β.1 (M.gen X β) = 1 ∧ M.complex_differentiable_iff_antilinear_zero X (-1) (S.adj_100 β).1 (M.gen X β) = 1 ∧
    β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β) = 0

def finite_span_condition : Prop := Bou_101 → ground_finite_submodule_condition
def finite_submodule_generation_condition : Prop := Bou_101 → ground_finite_submodule_condition → directional_valuation_condition_2
def finite_family_independence_condition : Prop := finite_valuation_condition
def finite_family_rank_condition : Prop := Ground_1 → finite_submodule_condition
def finite_submodule_hypothesis : Prop := Ground_1 → finite_submodule_condition → submodule_generation_bound_1 ∧ polynomial_index_space
def prime_ideal_condition_of_finite_submodule : Prop := Ground_1 → finite_submodule_condition → ring_prime_ideal_condition
def finite_spanning_family_condition : Prop := Ground_1 → SmoothCoordinateFrame
def mv_polynomial_restriction : Prop := Ground_1 → SmoothCoordinateFrame → chart_good_locus
def residue_matrix_condition_2 : Prop := Ground_1 → finite_submodule_condition → SmoothCoordinateFrame → chart_good_locus → finite_family_submodule_condition
def submodule_generation_bound : Prop := Ground_1 → finite_submodule_condition → SmoothCoordinateFrame → chart_good_locus → finite_family_submodule_condition → subfield_valuation_condition_1
def finite_submodule_intersection_condition : Prop := Ground_1 → finite_valuation_condition → finite_submodule_condition → SmoothCoordinateFrame → subfield_valuation_condition_1 → SmallPolynomialParametrization
def ground_finite_span_condition : Prop := Ground_1 → SmoothCoordinateFrame → SmallPolynomialParametrization → has_rational_function_value
def lift_of_valuation_and_nonresonance : Prop := Ground_1 → SmoothCoordinateFrame → chart_good_locus → subfield_valuation_condition_1 → Lift
def adjoint_spectral_of_integral_extension : Prop := Ground_1 → SmoothCoordinateFrame → SmallPolynomialParametrization → has_rational_function_value → MatrixSplittingConditions
def finite_span_bound_3 : Prop := Ground_1 → SmoothCoordinateFrame → chart_good_locus → subfield_valuation_condition_1 → dedekind_ideal_inequality_condition
def specialization_condition : Prop := Ground_1 → SmoothCoordinateFrame → subfield_valuation_condition_1 → WeightedValuationFamily
def ground_span_finiteness_condition : Prop := Ground_1 → SmoothCoordinateFrame → subfield_valuation_condition_1 → has_rational_function_value → WeightedValuationFamily → curve_estimate_shift_by_log_norms
def ground_submodule_finiteness_condition : Prop := Ground_1 → SmoothCoordinateFrame → chart_good_locus → subfield_valuation_condition_1 → reduction_exponent_local_bound
def pairing_cone_and_finite_valuation_criterion : Prop := Ground_1 → directional_valuation_condition_2 → SmoothCoordinateFrame → chart_good_locus → submodule_generation_bound_1 → polynomial_index_space → CompatiblePairingCone ∧ finite_valuation_condition_1
def subspace_degree_of_pairing_cone : Prop := Ground_1 → directional_valuation_condition_2 → finite_submodule_condition → CompatiblePairingCone → finite_valuation_condition_1 → SubspaceDegree
def finite_family_basis_condition : Prop := Ground_1 → directional_valuation_condition_2 → finite_submodule_condition → ring_prime_ideal_condition → has_rational_function_value → Lift → SubspaceDegree → ultrascale_bound
def phased_congruence_of_interpolation : Prop := Bou_101 → PhasedCongruenceEquiv

end Local_1

structure CoordinateFrameHypotheses : Prop where
  skel : directional_valuation_condition_2
  gaussSum : finite_valuation_condition
  vertex : polynomial_index_space
  coord : SmoothCoordinateFrame
  factor : subfield_valuation_condition_1
  split : MatrixSplittingConditions
  inside : dedekind_ideal_inequality_condition
  middle : curve_estimate_shift_by_log_norms
  finite_valuation_condition_2 : reduction_exponent_local_bound
  degree : SubspaceDegree
  fill : ultrascale_bound
  move : PhasedCongruenceEquiv
  finite_valuation_condition_8 : finite_valuation_condition_1
  local_finite_submodule_condition : Local_1.finite_submodule_condition
  local_finite_submodule : Local_1.submodule_generation_bound_1
  clear : Local_1.chart_good_locus
  unit : Local_1.finite_family_submodule_condition
  exists_finite_bihomogeneous_relations : Local_1.CompatiblePairingCone

end w_arith.IntermediateFieldIndependence_2
