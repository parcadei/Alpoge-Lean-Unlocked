import P.Ground_M20203

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

def FiniteFieldFamily.ReciprocalAffineCharts {L : Type} [Field L] (S : FiniteFieldFamily L) (ε : L) (E : ∀ i, CartierDivisor L (S.K i)) (γ : ∀ β : S.monodromy_comparison_condition, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ galois_double_theta_translate L (E i)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
      β.2.val (q β.1 * γ β) = ε * (S.adj_100 β).2.val (q (S.adj_100 β).1 * γ (S.adj_100 β))}

def FiniteFieldFamily.quadruple_pair_condition {L : Type} [Field L] (S : FiniteFieldFamily L) (T : Set S.ι) : Prop := ∀ β ∈ S.filtration_data_of_injective_cast, β.1 ∈ T → (S.adj_100 β).1 ∉ T

def AnalyticLocalSection.disjoint_average_norm_dist_bounds {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)
    (s : S.ι → Ω) (G : S.monodromy_comparison_condition → F) (β : S.monodromy_comparison_condition) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace SubmoduleSystem

def corrected_weight_identity : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (E : CartierDivisor k F)
  (Z : Finset (Place_1 k F)) (γ : Place_1 k F → F) (c : Place_1 k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (γ P) = E P) →
    2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 + Z.card < E.finrank_adjoin_le_card_of_galois_labels → ∃ q ∈ galois_double_theta_translate k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def valued_independence_condition : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (ε : L) (E : ∀ i, CartierDivisor L (S.K i))
  (γ : ∀ β : S.monodromy_comparison_condition, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.filtration_data_of_injective_cast, γ β ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (γ β) = E β.1 β.2) →
    S.quadruple_pair_condition T → (∀ i ∈ T, 2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2 < (E i).finrank_adjoin_le_card_of_galois_labels) → (∀ i ∉ T, S.d i < (E i).finrank_adjoin_le_card_of_galois_labels) →
      2 * (finrank L (Submodule.span L (S.ReciprocalAffineCharts ε E γ)) : ℤ) = ∑ i, (2 * (E i).finrank_adjoin_le_card_of_galois_labels - S.d i)

def integer_polynomial_pair_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def is_valuation_independent : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.monodromy_comparison_condition → F)
  (E : ∀ i, CartierDivisor L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.filtration_data_of_injective_cast, G (S.adj_100 β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G β) = E β.1 β.2) →
    ∃ D : CartierDivisor Ω F, D.finrank_adjoin_le_card_of_galois_labels = ∑ i, (E i).finrank_adjoin_le_card_of_galois_labels ∧ (∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, M.Over x β → D x = x.valuation_pow_degree_le_of_total_degree_le (G β)) ∧
      (∀ x, M.sp x ∉ S.filtration_data_of_injective_cast → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ galois_double_theta_translate Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.ReciprocalAffineCharts 1 E (M.disjoint_average_norm_dist_bounds s G)

def LocalDivisorSpaces : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.monodromy_comparison_condition → F) (T : Set S.ι)
  (Z : Finset S.monodromy_comparison_condition) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.filtration_data_of_injective_cast, G (S.adj_100 β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.quadruple_pair_condition T → (∀ i ∈ T, 2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2 < ∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, β.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G β)) →
  (∀ β ∈ S.filtration_data_of_injective_cast, β.2.finrank_le_sum_local_contributions 0 (y β.1 * M.disjoint_average_norm_dist_bounds s G β) ∧
    β.2.val (y β.1 * M.disjoint_average_norm_dist_bounds s G β) = (S.adj_100 β).2.val (y (S.adj_100 β).1 * M.disjoint_average_norm_dist_bounds s G (S.adj_100 β))) →
  (∀ β ∉ S.filtration_data_of_injective_cast, β.1 ∈ T ∨ β ∈ Z → β.2.finrank_le_sum_local_contributions 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (a * G β)) ∧
      ∀ β ∉ S.filtration_data_of_injective_cast, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a

def valuation_independence_criterion_1 : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, IntegralValuationPresentation b w z → w (q / X.D z ^ n) ≤ frame_valuation X n b q) ∧ frame_valuation X n b q = Finset.univ.sup fun i => M.complex_differentiable_iff_antilinear_zero X n i q

def valued_independence_condition_2 : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : CartierDivisor Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast) → ∀ q ∈ X.R n E, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) → M.cusp_norm_bounds X n q ∈ S.FilteredRationalSection n (M.push E)

def valued_independence_condition_3 : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.complex_differentiable_iff_antilinear_zero X n β.1 q ∧ M.v (S.adj_100 β).1 (q * M.gen X β ^ n) = M.complex_differentiable_iff_antilinear_zero X n (S.adj_100 β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (q * M.gen X β ^ n) = x.valuation_pow_degree_le_of_total_degree_le q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le u = 0 ∧ (β ∈ S.filtration_data_of_injective_cast → β.2.val u = 1) ∧
    (M.complex_differentiable_iff_antilinear_zero X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.cusp_norm_bounds X n q β.1 * S.gen β ^ n * u)

def frame_equivariance_of_fixing_coordinate : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F)
  (j : SemilinearFieldEquiv Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, frame_valuation X n b' q = frame_valuation X n b (j.σ q)

def polynomial_relation_condition_1 : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def wronskian_product_span_inclusion : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def valued_basis_condition : Prop := universal_witt_condition fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ w, IntegralValuationPresentation b.1 w C.X.x → w f = 1

def valuation_rank_condition_1 : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → uniform_extension_property fun b => valued_family_condition b.1 (C.ν n b) e

def valuation_independence_bound_1 : Prop := universal_witt_condition fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), PeriodPairCorrespondence b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def WeightedRingFiltration : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → valued_family_condition b (affine_relation_bifiltration_transfer b A) e

def exists_invariant_bounded_spanning_family : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    valued_family_condition b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def disjoint_average_valuation_basis_condition : Prop := universal_witt_condition fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.TranslatedFrame γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def corrected_weight_of_matrix_independence : Prop := Bou_101 → corrected_weight_identity
def valued_basis_condition_1 : Prop := Bou_101 → directional_valuation_condition_2 → corrected_weight_identity → valued_independence_condition
def valued_basis_comparison : Prop := Bou_101 → directional_valuation_condition_2 → valued_independence_condition → intermediate_valuation_condition_4
def polynomial_pair_of_gauss_factorization : Prop := Ground_1 → CoordinateFrameHypotheses → integer_polynomial_pair_condition
def valuation_independence_of_coordinate_frame : Prop := Ground_1 → CoordinateFrameHypotheses → is_valuation_independent
def valuative_reduction_condition : Prop := Ground_1 → CoordinateFrameHypotheses → valued_independence_condition → integer_polynomial_pair_condition → is_valuation_independent → LocalDivisorSpaces
def valuation_independence_reduction : Prop := Ground_1 → CoordinateFrameHypotheses → valued_independence_condition_3
def independent_family_extension : Prop := Ground_1 → CoordinateFrameHypotheses → valued_independence_condition_3 → valuation_independence_criterion_1
def independent_family_bound_1 : Prop := Ground_1 → CoordinateFrameHypotheses → valued_independence_condition_3 → valued_independence_condition_2
def valuation_independence_bound_2 : Prop := Ground_1 → CoordinateFrameHypotheses → integer_polynomial_pair_condition → valuation_independence_criterion_1 → valued_independence_condition_2 → intermediate_valuation_condition_4 → DifferentialExactness ∧ matrix_row_condition
def extended_family_estimate : Prop := Ground_1 → CoordinateFrameHypotheses → valued_independence_condition_3 → valuation_independence_criterion_1 → InterpolationHypotheses
def valuation_frame_condition : Prop := Bou_101 → frame_equivariance_of_fixing_coordinate
def number_field_height_bound_condition : Prop := ValuationNormMeanHypotheses → polynomial_relation_condition_1
def absolute_value_condition_of_radial_contraction_2 : Prop := Bou_101 → wronskian_product_span_inclusion
def weighted_family_condition : Prop := Ground_1 → finite_valuation_condition → valued_basis_condition
def local_independence_criterion : Prop := Ground_1 → CoordinateFrameHypotheses → simultaneous_model_existence_condition → valuation_independence_criterion_1 → wronskian_product_span_inclusion → valued_basis_condition → valuation_rank_condition_1
def valuation_dimension_bound : Prop := Ground_1 → CoordinateFrameHypotheses → simultaneous_model_existence_condition → valuation_independence_criterion_1 → valuation_independence_bound_1
def weight_cutout_valuation_extension_condition : Prop := WeightedRingFiltration
def weighted_dimension_comparison_1 : Prop := Ground_1 → frame_equivariance_of_fixing_coordinate → polynomial_relation_condition_1 → valuation_independence_bound_1 → WeightedRingFiltration → exists_invariant_bounded_spanning_family
def valued_subspace_estimate : Prop := Ground_1 → frame_equivariance_of_fixing_coordinate → valuation_independence_bound_1 → exists_invariant_bounded_spanning_family → disjoint_average_valuation_basis_condition
def global_independence_criterion : Prop := Ground_1 → frame_equivariance_of_fixing_coordinate → polynomial_relation_condition_1 → valuation_rank_condition_1 → valuation_independence_bound_1 → WeightedRingFiltration → exists_invariant_bounded_spanning_family → disjoint_average_valuation_basis_condition → differential_exactness_valuation_condition

end SubmoduleSystem

structure DifferentialExactnessHypotheses : Prop where
  filtered_piece_le_homogeneous_image : DifferentialExactness
  field_module_condition : intermediate_valuation_condition_4
  exists_theta_mem_mul_with_smul_identity : matrix_row_condition
  chains : InterpolationHypotheses
  eval : SubmoduleSystem.corrected_weight_identity
  submodule_field_condition_1 : SubmoduleSystem.valued_independence_condition
  reduce : SubmoduleSystem.integer_polynomial_pair_condition
  twist : SubmoduleSystem.LocalDivisorSpaces
  valuation_independence_1 : SubmoduleSystem.valued_independence_condition_3
  frame_valuation : SubmoduleSystem.valuation_independence_criterion_1
  submodule_valuation_condition_1 : SubmoduleSystem.frame_equivariance_of_fixing_coordinate

end w_arith.IntermediateFieldIndependence_2
