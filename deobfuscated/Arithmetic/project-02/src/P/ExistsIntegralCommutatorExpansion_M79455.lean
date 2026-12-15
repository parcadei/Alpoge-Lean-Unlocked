import P.DifferentialExactness_M04239

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

def uniform_frame_valuation_principle (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    TrivialPolynomialReduction L t → ∀ (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t), p L Ω F X b.1

structure FiniteFieldFamily.OrderedFamilyIso {L : Type} [Field L] (S S' : FiniteFieldFamily L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def FiniteFieldFamily.OrderedFamilyIso.exists_integral_commutator_expansion {L : Type} [Field L] {S S' : FiniteFieldFamily L} (I : S.OrderedFamilyIso S') (β : S.monodromy_comparison_condition) : S'.monodromy_comparison_condition :=
  ⟨I.π β.1, β.2.eventually_siegel_family_estimate ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def FiniteFieldFamily.val {L : Type} [Field L] (S : FiniteFieldFamily L) (i : S.ι) : ℕ := (S.filtration_data_of_injective_cast.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace AnalyticLocalSection
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (b : Valuation Ω ℝ≥0)

def AdjointInvariantProjector (β : S.monodromy_comparison_condition) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.filtration_data_of_injective_cast → M.v (S.adj_100 β).1 (M.par β) < b ξ)

def One (β : S.monodromy_comparison_condition) (u : F) : Prop := (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.adj_100 β} : Set S.monodromy_comparison_condition), M.v β'.1 u = 1 ∧ β'.2.finrank_le_sum_local_contributions 1 (M.red β'.1 u - 1)

def monodromy_valuation_condition_2 (β : S.monodromy_comparison_condition) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  IntegralValuationPresentation b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.Pol_101 β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : SemilinearFieldEquiv Ω F' F) : AnalyticLocalSection Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.eventually_siegel_family_estimate j)
  par β := j.σ.symm (M.par β)

end AnalyticLocalSection

structure LocalSectionSlopeCondition (b : Valuation Ω ℝ≥0) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) : Prop extends CompatibleValuationReductions b M.toResidueValuationFamily where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.adj_100 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • a)) +
      if β ∈ S.filtration_data_of_injective_cast then (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.adj_100 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.Pol_101 β ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.filtration_data_of_injective_cast → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.adj_100 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.Pol_101 β, w a ≤ 1

theorem IntegralProjectiveFamily.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (h : IntegralProjectiveFamily X b M) :
    LocalSectionSlopeCondition b M :=
  ⟨h.toCompatibleValuationReductions, h.slope, h.par, h.centre⟩

def local_section_principle_1 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S → Prop) : Prop :=
  uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X b => ∀ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), LocalSectionSlopeCondition b M → p L Ω F X b S M

def directional_valuation_condition_2 : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L),
  (∀ i, S.d i = 2 * prime_matrix_condition_of_siegel_geometry L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.component_divisor i P = if ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β) = (S.X β.1).K β.2 + S.component_divisor β.1 β.2) ∧
  (∀ β ∈ S.filtration_data_of_injective_cast, S.val (S.adj_100 β).1 = 2 → S.nonproportional_of_distinct_unit_residues β ∈ S.filtration_data_of_injective_cast ∧ S.nonproportional_of_distinct_unit_residues β ≠ β ∧ S.nonproportional_of_distinct_unit_residues (S.nonproportional_of_distinct_unit_residues β) = β ∧
    ∀ γ ∈ S.filtration_data_of_injective_cast, γ.1 = (S.adj_100 β).1 ↔ γ = S.adj_100 β ∨ γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β)) ∧
  (S.valuative_submodule_condition → ∀ β ∈ S.filtration_data_of_injective_cast, (β ∈ S.level_seven_fiber_relations ↔ S.adj_100 β ∉ S.level_seven_fiber_relations) ∧
    (β ∈ S.level_seven_fiber_relations → S.val (S.adj_100 β).1 = 2 ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations)) ∧
  (∀ n E q, (∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0) → (q ∈ S.FilteredRationalSection n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.component_divisor i + E i)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.adj_100 β).2.val (q (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ n))) ∧
  ∀ (S' : FiniteFieldFamily L) (I : S.OrderedFamilyIso S'), Function.Bijective I.exists_integral_commutator_expansion ∧ ((∀ β, I.exists_integral_commutator_expansion (S.adj_100 β) = S'.adj_100 (I.exists_integral_commutator_expansion β)) →
    (∀ β, I.exists_integral_commutator_expansion β ∈ S'.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      prime_matrix_condition_of_siegel_geometry L (S'.K (I.π i)) = prime_matrix_condition_of_siegel_geometry L (S.K i))

def finite_valuation_condition : Prop := uniform_frame_valuation_principle fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def polynomial_index_space : Prop := local_section_principle_1 fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    IntegralValuationPresentation b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ IntegralValuationPresentation b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def SmoothCoordinateFrame : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.AdjointInvariantProjector b β (x.val (M.par β)) ∧ x.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.AdjointInvariantProjector b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.filtration_data_of_injective_cast → 0 < M.sum_nat_abs_coeff_le β ∧ M.sum_nat_abs_coeff_le (S.adj_100 β) = M.sum_nat_abs_coeff_le β)

def subfield_valuation_condition_1 : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.filtration_data_of_injective_cast → k = 0) ∧ (∀ ξ ∈ m.support, M.AdjointInvariantProjector b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le a = m (x.val (M.par β))

def MatrixSplittingConditions : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.Pol_101 β) ∧
  ∀ a ∈ M.Pol_101 β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.Pol_101 β, ∃ a'' ∈ M.Pol_101 β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.adj_100 β) * a''

def dedekind_ideal_inequality_condition : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.Pol_101 β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.adj_100 β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.adj_100 β)) < 1)

def curve_estimate_shift_by_log_norms : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.AdjointInvariantProjector b β c →
  ∃ m, M.monodromy_valuation_condition_2 b β c m ∧ ∀ c' m', b c' = b c → M.monodromy_valuation_condition_2 b β c' m' → m' = m

def reduction_exponent_local_bound : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ a, (∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) →
  M.v β.1 a = 1 → eta_100 (M.v (S.adj_100 β).1 a) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a) * M.sum_nat_abs_coeff_le β ∧
    ∀ c m, M.AdjointInvariantProjector b β c → M.monodromy_valuation_condition_2 b β c m → eta_100 (m a) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a) * eta_100 (b c)

def SubspaceDegree : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2

def ultrascale_bound : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X b _ M => IntegralProjectiveFamily X b M

def PhasedCongruenceEquiv : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IsCurveFunctionField Ω F']
  (j : SemilinearFieldEquiv Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → LocalSectionSlopeCondition (b.comap j.τ.toRingHom) (M.move j)

def witt_certificate_of_residue_basis_lifts : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' →
  ∀ (j : SemilinearFieldEquiv Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.OrderedFamilyIso S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.exists_integral_commutator_expansion (S.adj_100 β) = S'.adj_100 (I.exists_integral_commutator_expansion β)) ∧
    (∀ x β, M'.Over (x.eventually_siegel_family_estimate j) (I.exists_integral_commutator_expansion β) ↔ M.Over x β) ∧ (∀ β, M'.sum_nat_abs_coeff_le (I.exists_integral_commutator_expansion β) = M.sum_nat_abs_coeff_le β) ∧
    Function.Bijective I.exists_integral_commutator_expansion ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.exists_integral_commutator_expansion β).2.valuation_pow_degree_le_of_total_degree_le (M'.red (I.exists_integral_commutator_expansion β).1 (j.σ f)) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 f)

def finite_valuation_condition_1 : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.filtration_data_of_injective_cast, M.gen X (S.adj_100 β) = -M.gen X β ∧
  β.2.finrank_le_sum_local_contributions 1 (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β - 1)

def matrix_row_condition : Prop := local_section_principle fun _ _ _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.FilteredRationalSection n 0,
  ∃ q ∈ X.R n 0, frame_valuation X n b q ≤ 1 ∧ M.cusp_norm_bounds X n q = y

def InterpolationHypotheses : Prop := local_section_principle fun L _ _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, 0 < M.value_direct_sum_ge_log_card β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.complex_differentiable_iff_antilinear_zero X n β.1 q = 1 →
    (∀ P : Place_1 L (S.K β.1), ⟨β.1, P⟩ ∉ S.filtration_data_of_injective_cast → P.finrank_le_sum_local_contributions (-(n * (S.X β.1).K P)) (M.cusp_norm_bounds X n q β.1)) ∧
    eta_100 (M.complex_differentiable_iff_antilinear_zero X n (S.nonproportional_of_distinct_unit_residues β).1 q) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) * M.value_direct_sum_ge_log_card β ∧
    eta_100 (frame_valuation X n b q) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) * M.value_direct_sum_ge_log_card β

structure GaussSumFactorizationData : Prop where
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
  action : witt_certificate_of_residue_basis_lifts
  finite_valuation_condition_8 : finite_valuation_condition_1
  exists_theta_mem_mul_with_smul_identity : matrix_row_condition
  chains : InterpolationHypotheses

end w_arith.IntermediateFieldIndependence_2
