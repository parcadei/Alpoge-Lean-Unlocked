module

public import P.PolynomialExpressionBoundMapOfMonomial_M47207

import P.OneLtExponent_M88222

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

section h_arg_5907

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') {d : finite_coordinate_space p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem aeval_mem_adjoin_of_coeff_mem {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrable_of_bounded_on_interval_1 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ContinuousMeasure_7.integrable_of_bounded_on_interval h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ContinuousMeasure_7.integrable_of_bounded_on_interval h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem functional_congr (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  NormalizedActionData.functional_congr B hγ hγ' ((aeval_mem_adjoin_of_coeff_mem (NormalizedActionData.measure_compl_ico_eq_zero B)).mono fun μ hμ => h μ hμ) hd

theorem integral_transform_eq_zero (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [functional_congr B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], NormalizedActionData.map_smul_of_ne_zero B hγ 0 hd,
    MetricCone.nnreal_zero_smul]

include hγ' in
theorem dist_le_sqrt_inf_gaps {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := NormalizedActionData.measure_compl_ico_eq_zero B
  have i₁ := int_101 hγ hγ supp
  have i₂ := int_101 hγ' hγ' supp
  have i₃ := int_101 hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, NormalizedActionData.bilinear_form_eq_integral_mul B hγ hγ hd, NormalizedActionData.bilinear_form_eq_integral_mul B hγ' hγ' hd,
      NormalizedActionData.bilinear_form_eq_integral_mul B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [aeval_mem_adjoin_of_coeff_mem supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end h_arg_5907

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')

theorem polar_cone_pairing_estimate (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, AdditivePairingCone 𝒦 ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → polynomial_expression_bound_map_of_monomials B γ s ∈ 𝒦 ∧ polynomial_expression_bound_map_of_monomials B γ t ∈ 𝒦 := by
  have cont_diff_at_smul_fderiv_apply : ∀ {c : ZMod p} {φ : CommonFormallyEtaleHypersurfaceChart p}, c ≠ 0 → etale_chart_condition p φ → etale_chart_condition p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := projective_functional_ne_zero_1 h.symm
  have n₂ := projective_functional_ne_zero_1 h
  obtain ⟨𝒦, flat, mem, -⟩ := NormalizedActionData.exists_pairing_cone_of_dual_family B ![projective_line_vector_1 s, projective_line_vector_1 t]
    ![(projective_functional t (projective_line_vector_1 s))⁻¹ • projective_functional t, (projective_functional s (projective_line_vector_1 t))⁻¹ • projective_functional s]
    (Fin.forall_fin_two.2 ⟨cont_diff_at_smul_fderiv_apply (inv_ne_zero n₁) (Ari_102.PrimeLocalAnalysis.projective_point_condition_2 t),
      cont_diff_at_smul_fderiv_apply (inv_ne_zero n₂) (Ari_102.PrimeLocalAnalysis.projective_point_condition_2 s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [projective_functional_self, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def exists_conjugate_correspondence (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem conjugate_ne_self (t : OnePoint (ZMod p)) : exists_conjugate_correspondence t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem exists_hyperbolic_decomposition (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    V B γ = polynomial_expression_bound_map_of_monomials B γ (exists_conjugate_correspondence OnePoint.infty) ⊞₂ polynomial_expression_bound_map_of_monomials B γ OnePoint.infty ∧
      V' B γ = hyp B γ (exists_conjugate_correspondence OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  ContinuousMeasureTheory_1.pair_decomposition_of_ne B hγ (conjugate_ne_self _)

private theorem linear_fraction_generators_smul (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : polynomial_expression_bound_map_of_monomials B (c • γ) t = c • polynomial_expression_bound_map_of_monomials B γ t :=
  NormalizedActionData.map_smul_of_ne_zero B hγ c (basis_add_smul_ne_zero t)

private theorem generators_add_eq_box (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (t : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials B (γ + γ') t = polynomial_expression_bound_map_of_monomials B γ t ⊞₂ polynomial_expression_bound_map_of_monomials B γ' t :=
  NormalizedActionData.configuration_add_eq_union B hγ hγ' (basis_add_smul_ne_zero t)

private theorem integral_weight_mul_comm (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem distinct_hyp_sum_eq_zero (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : polynomial_expression_bound_map_of_monomials B γ s ⊞₂ hyp B γ t = 0 :=
  NormalizedActionData.adj_100 B hγ (projective_point_condition_2 t) (ContinuousMeasureTheory_1.projective_functional_ne_zero_1 h.symm)

include hγ

theorem smul_vector (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(exists_hyperbolic_decomposition B (hγ.smul c)).1, (exists_hyperbolic_decomposition B hγ).1,
    linear_fraction_generators_smul B hγ, linear_fraction_generators_smul B hγ, smul_metric_cone_box]

include hγ'

theorem linear_generators_add {β β'} (hβ : measurable_bounded_on_fundamental_interval p β) (hβ' : measurable_bounded_on_fundamental_interval p β') (h : s ≠ t) :
    polynomial_expression_bound_map_of_monomials B γ s ⊞₂ polynomial_expression_bound_map_of_monomials B γ' t ⊞₂ (polynomial_expression_bound_map_of_monomials B β s ⊞₂ polynomial_expression_bound_map_of_monomials B β' t) =
      polynomial_expression_bound_map_of_monomials B (γ + β) s ⊞₂ polynomial_expression_bound_map_of_monomials B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := polar_cone_pairing_estimate B h
  rw [generators_add_eq_box B hγ hβ, generators_add_eq_box B hγ' hβ']
  exact flat.partial_add_interchange (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem valuation_add : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(exists_hyperbolic_decomposition B (hγ.add hγ')).1, (exists_hyperbolic_decomposition B hγ).1,
    (exists_hyperbolic_decomposition B hγ').1, linear_generators_add B hγ hγ hγ' hγ' (conjugate_ne_self _)]

theorem pairing_eq_integral_mul_1 (t) : matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (conjugate_ne_self t).symm
  obtain ⟨𝒦, flat, mem⟩ := polar_cone_pairing_estimate B h
  rw [(ContinuousMeasureTheory_1.pair_decomposition_of_ne B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    ContinuousMeasureTheory_1.bilinear_generators_eq_integral B hγ hγ' t t, ContinuousMeasureTheory_1.bilinear_generators_eq_integral B hγ hγ' t (exists_conjugate_correspondence t)]
  simp only [h, ↓reduceIte, add_zero]

theorem dist_transform_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(exists_hyperbolic_decomposition B hγ).1, (exists_hyperbolic_decomposition B hγ').1, two_mul]
  exact (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add (dist_le_sqrt_inf_gaps B hγ hγ' (basis_add_smul_ne_zero _) hε h)
    (dist_le_sqrt_inf_gaps B hγ hγ' (basis_add_smul_ne_zero _) hε h))

end Frame

private theorem half_scale_elimination_data (B : NormalizedActionData p M) {a a' : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a)
    (ha' : measurable_bounded_on_fundamental_interval p a') : HomogeneousEliminationData (V B a') (V' B a') (V B a) ∧ HomogeneousEliminationData (V B a') (V' B a') (V' B a) := by
  have par := fun s => ContinuousMeasureTheory_1.homogeneous_elimination_transforms B ha' ha s
  rw [(exists_hyperbolic_decomposition B ha).1, (exists_hyperbolic_decomposition B ha).2]
  exact ⟨HomogeneousEliminationData.box (ContinuousMeasureTheory_1.compatible_vector_covector_pair B ha') (par _).2.1 (par _).2.1,
    HomogeneousEliminationData.box (ContinuousMeasureTheory_1.compatible_vector_covector_pair B ha') (par _).2.2 (par _).2.2⟩

private theorem homogeneous_elimination_conjugate
    (B : NormalizedActionData p M) {a b : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a) (hb : measurable_bounded_on_fundamental_interval p b) (t : OnePoint (ZMod p)) :
    HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B b t) (hyp B b (exists_conjugate_correspondence t)) (V B a) ∧ HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B b t) (hyp B b (exists_conjugate_correspondence t)) (V' B a) := by
  have h := (conjugate_ne_self t).symm
  rw [(ContinuousMeasureTheory_1.pair_decomposition_of_ne B ha h).1, (ContinuousMeasureTheory_1.pair_decomposition_of_ne B ha h).2]
  refine ⟨HomogeneousEliminationData.box (distinct_hyp_sum_eq_zero B hb h) ?_ ?_, HomogeneousEliminationData.box (distinct_hyp_sum_eq_zero B hb h) ?_ ?_⟩ <;>
    show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0 <;>
    simp only [matrix_family_pairing_comm (hyp B a _) (polynomial_expression_bound_map_of_monomials B b _), ContinuousMeasureTheory_1.bilinear_generators_eq_integral B ha hb,
      ContinuousMeasureTheory_1.pairing_eq_neg_integral B ha hb, ContinuousMeasureTheory_1.pairing_eq_neg_integral B hb ha,
      ContinuousMeasureTheory_1.bilinear_form_hyp B ha hb, integral_weight_mul_comm B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem homogeneous_elimination_of_support (B : NormalizedActionData p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : measurable_bounded_on_fundamental_interval p b) (h_loc_24878 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : measurable_bounded_on_fundamental_interval p b')
    (h_arg_8257 : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B b' t') (hyp B b' (exists_conjugate_correspondence t')) (polynomial_expression_bound_map_of_monomials B b t) ∧
      HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B b' t') (hyp B b' (exists_conjugate_correspondence t')) (hyp B b (exists_conjugate_correspondence t)) := by
  by_cases e : t = t'
  · subst e
    have h := (conjugate_ne_self t).symm
    constructor <;> show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0 <;>
      simp only [matrix_family_pairing_comm (hyp B b _) (polynomial_expression_bound_map_of_monomials B b' _), ContinuousMeasureTheory_1.bilinear_generators_eq_integral B hb hb',
        ContinuousMeasureTheory_1.pairing_eq_neg_integral B hb hb', ContinuousMeasureTheory_1.pairing_eq_neg_integral B hb' hb,
        ContinuousMeasureTheory_1.bilinear_form_hyp B hb hb', integral_weight_mul_comm B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra eva_108
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 eva_108
      exact e ((h_loc_24878 μ h₁).symm.trans (h_arg_8257 μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0
      rw [(ContinuousMeasureTheory_1.hyperbolic_pairings_eq_zero B hb hb' d t t').1,
        (ContinuousMeasureTheory_1.hyperbolic_pairings_eq_zero B hb hb' d t (exists_conjugate_correspondence t')).2.1, add_zero]
    · show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0
      rw [matrix_family_pairing_comm, (ContinuousMeasureTheory_1.hyperbolic_pairings_eq_zero B hb' hb d' t' (exists_conjugate_correspondence t)).2.1,
        (ContinuousMeasureTheory_1.hyperbolic_pairings_eq_zero B hb hb' d (exists_conjugate_correspondence t) (exists_conjugate_correspondence t')).2.2, add_zero]
def projective_parameter_pairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, measurable_bounded_on_fundamental_interval p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, measurable_bounded_on_fundamental_interval p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (polynomial_expression_bound_map_of_monomials B b t, hyp B b (exists_conjugate_correspondence t))}

theorem convex_projection_of_adjoint (σ : ℝ → OnePoint (ZMod p)) : ConvexProjectionFamily (projective_parameter_pairs B σ) where
  adj_100 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact ContinuousMeasureTheory_1.compatible_vector_covector_pair B ha
    · exact distinct_hyp_sum_eq_zero B hb (conjugate_ne_self t).symm
  the_104 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, h_loc_24878, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', h_arg_8257, rfl⟩)
    exacts [(half_scale_elimination_data B ha ha').1, (homogeneous_elimination_conjugate B ha hb' t').1, (half_scale_elimination_data B ha ha').2,
      (homogeneous_elimination_conjugate B ha hb' t').2, (ContinuousMeasureTheory_1.homogeneous_elimination_transforms B ha' hb t).2.1,
      (homogeneous_elimination_of_support B hb h_loc_24878 hb' h_arg_8257).1, (ContinuousMeasureTheory_1.homogeneous_elimination_transforms B ha' hb (exists_conjugate_correspondence t)).2.2,
      (homogeneous_elimination_of_support B hb h_loc_24878 hb' h_arg_8257).2]

theorem equivariant_expansion_of_congruence {B : NormalizedActionData p M} {y : M.F} (h : B.independence_condition y) (σ) :
    equivariant_expansion_condition (projective_parameter_pairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact ContinuousMeasureTheory_1.AlgebraicCoordinateData.homogeneous_elimination_transforms ha (ContinuousMeasureTheory_1.algebraic_coordinates_of_independence ha h)
  · exact ContinuousMeasureTheory_1.AlgebraicCoordinateData.elimination_of_distinct_indices hb (ContinuousMeasureTheory_1.algebraic_coordinates_of_independence hb h) (conjugate_ne_self t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t

def projective_weight_sum (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure AuxiliarySizeBounds (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : measurable_bounded_on_fundamental_interval p a
  field_tower_derivation_property_of_uniformity : ∀ t, measurable_bounded_on_fundamental_interval p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem pairing_interval_weight_eq_zero {B : NormalizedActionData p M} {y : M.F}
    (hy : B.independence_condition y) {a : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a) : matrix_family_bilinear_form y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := NormalizedActionData.independence_condition.frame_vanishing_and_independence hy ha
  have hV : 0 ≤ matrix_family_bilinear_form y (V B a) := by
    rw [(exists_hyperbolic_decomposition B ha).1]
    exact bilinear_form_nonneg_add (hF _ (basis_add_smul_ne_zero _)).ge (hF _ (basis_add_smul_ne_zero _)).ge
  have hV' : 0 ≤ matrix_family_bilinear_form y (V' B a) := by
    rw [(exists_hyperbolic_decomposition B ha).2]
    exact bilinear_form_nonneg_add (hH _ (projective_point_condition_2 _)).ge (hH _ (projective_point_condition_2 _)).ge
  linarith [bilinear_add_nonpos_of_sum_zero (ContinuousMeasureTheory_1.compatible_vector_covector_pair B ha) y]

namespace AuxiliarySizeBounds

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : AuxiliarySizeBounds σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem frame_pair_mem_relation : V B a ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  (convex_projection_of_adjoint B σ).pow_mul_mem_of_span_mul_le (Or.inl ⟨a, h.base, rfl⟩)

theorem linear_mem_lifts_of_bounded (t) : polynomial_expression_bound_map_of_monomials B (b t) t ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  (convex_projection_of_adjoint B σ).pow_mul_mem_of_span_mul_le (Or.inr ⟨b t, t, h.field_tower_derivation_property_of_uniformity t, h.supp t, rfl⟩)

theorem pow_mul_mem_of_span_mul_le : field B a b ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  flat.box _ (frame_pair_mem_relation B h) _ (flat.finset_sum_mem_cone fun t _ => linear_mem_lifts_of_bounded B h t)

theorem field_add (h' : AuxiliarySizeBounds σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  have hL := linear_mem_lifts_of_bounded B h
  have hL' := linear_mem_lifts_of_bounded B h'
  show V B (a + a') ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun t => polynomial_expression_bound_map_of_monomials B ((b + b') t) t) =
    (V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t) ⊞₂
      (V B a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b' t) t)
  rw [valuation_add B h.base h'.base, finset_sum_character_congr_1 (u := fun t => polynomial_expression_bound_map_of_monomials B ((b + b') t) t)
    (v := fun t => polynomial_expression_bound_map_of_monomials B (b t) t ⊞₂ polynomial_expression_bound_map_of_monomials B (b' t) t) fun t _ => generators_add_eq_box B (h.field_tower_derivation_property_of_uniformity t) (h'.field_tower_derivation_property_of_uniformity t) t,
    flat.pair_finset_sum (fun t _ => hL t) fun t _ => hL' t]
  exact flat.partial_add_interchange (frame_pair_mem_relation B h) (frame_pair_mem_relation B h')
    (flat.finset_sum_mem_cone fun t _ => hL t) (flat.finset_sum_mem_cone fun t _ => hL' t)

theorem bilinear_field_eq_zero {y : M.F} (hy : B.independence_condition y) : matrix_family_bilinear_form y (field B a b) = 0 := by
  have comm := convex_projection_of_adjoint B σ
  have flat := comm.valuation_pairing_cone.add_102 (comm.orthogonal_valuation_subspace (equivariant_expansion_of_congruence hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) ∧ matrix_family_bilinear_form y x = 0} :=
    ⟨frame_pair_mem_relation B h, pairing_interval_weight_eq_zero hy h.base⟩
  have hL : ∀ t, polynomial_expression_bound_map_of_monomials B (b t) t ∈ {x | x ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) ∧ matrix_family_bilinear_form y x = 0} := fun t =>
    ⟨linear_mem_lifts_of_bounded B h t, (NormalizedActionData.independence_condition.frame_vanishing_and_independence hy (h.field_tower_derivation_property_of_uniformity t)).1 _ (basis_add_smul_ne_zero t)⟩
  exact (flat.box _ hV _ (flat.finset_sum_mem_cone fun t _ => hL t)).2

open Classical in
theorem field_split_two_indices (hst : s ≠ t) : field B a b = polynomial_expression_bound_map_of_monomials B (a + b s) s ⊞₂ polynomial_expression_bound_map_of_monomials B (a + b t) t ⊞₂
    prime_power_fiber_scaling_finset_sum ((Finset.univ.erase s).erase t) fun u => polynomial_expression_bound_map_of_monomials B (b u) u := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  have hL := linear_mem_lifts_of_bounded B h
  show V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun u => polynomial_expression_bound_map_of_monomials B (b u) u) = _
  rw [flat.sum_eq_pair_add_sum_erase hst hL, ← flat.indep_pair_reassoc (frame_pair_mem_relation B h) (flat.box _ (hL s) _ (hL t))
    (flat.finset_sum_mem_cone fun u _ => hL u), (ContinuousMeasureTheory_1.pair_decomposition_of_ne B h.base hst).1,
    linear_generators_add B h.base h.base (h.field_tower_derivation_property_of_uniformity s) (h.field_tower_derivation_property_of_uniformity t) hst]

theorem linear_fraction_sum_eq (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = polynomial_expression_bound_map_of_monomials B (a + b s) s ⊞₂ polynomial_expression_bound_map_of_monomials B (a + b t) t := by
  classical
  rw [field_split_two_indices B h hst, finset_sum_character_eq_zero fun u hu => ?_, box_zero_eq_top]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact integral_transform_eq_zero B (h.field_tower_derivation_property_of_uniformity u) (basis_add_smul_ne_zero u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem valuation_add_single_coordinate (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ polynomial_expression_bound_map_of_monomials B (b s) s := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  show V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun u => polynomial_expression_bound_map_of_monomials B (b u) u) = _
  rw [flat.sum_character_eq_single (u := fun u => polynomial_expression_bound_map_of_monomials B (b u) u) (Finset.mem_univ s) (linear_mem_lifts_of_bounded B h s)
    fun u _ hu => integral_transform_eq_zero B (h.field_tower_derivation_property_of_uniformity u) (basis_add_smul_ne_zero u) (h0 u hu)]

theorem field_dist_le_of_close_coordinates {σ'} (h' : AuxiliarySizeBounds σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (polynomial_expression_bound_map_of_monomials B (b t) t) (polynomial_expression_bound_map_of_monomials B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => dist_le_sqrt_inf_gaps B (h.field_tower_derivation_property_of_uniformity t) (h'.field_tower_derivation_property_of_uniformity t) (basis_add_smul_ne_zero t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  have := dist_transform_le B h.base h'.base hε ha
  have := dist_finset_sum_le_sum_dist_1 Finset.univ (fun t => polynomial_expression_bound_map_of_monomials B (b t) t) fun t => polynomial_expression_bound_map_of_monomials B (b' t) t
  nlinarith

theorem integrable_projective_weight_sum {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => projective_weight_sum (a μ) fun t => b t μ) m :=
  ((int_101 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((int_101 (h.field_tower_derivation_property_of_uniformity t) h.base hm).const_mul 2).add (int_101 (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity t) hm))

theorem field_norm_sq_eq_integral : isi_100 (field B a b) ^ 2 = ∫ μ, projective_weight_sum (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  have hV := frame_pair_mem_relation B h
  have hL := linear_mem_lifts_of_bounded B h
  have hS := flat.finset_sum_mem_cone fun t (_ : t ∈ Finset.univ) => hL t
  have supp := NormalizedActionData.measure_compl_ico_eq_zero B
  have h_loc_4310 := int_101 h.base h.base supp
  have h_loc_16996 := fun t => int_101 (h.field_tower_derivation_property_of_uniformity t) h.base supp
  have h_loc_11020 := fun t => int_101 (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity t) supp
  have exists_norm_le_mul_pow : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((h_loc_16996 t).const_mul 2).add (h_loc_11020 t)
  have h_loc_12728 : matrix_family_bilinear_form (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := conjugate_ne_self (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := polar_cone_pairing_estimate B hn
    have h_loc_19596 : V B a ∈ 𝒦 := by
      rw [(exists_hyperbolic_decomposition B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(exists_hyperbolic_decomposition B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ h_loc_19596, matrix_family_pairing_comm, pairing_eq_integral_mul_1 B h.base h.base,
      matrix_family_pairing_comm, pairing_eq_integral_mul_1 B h.base h.base]
    ring
  have h_loc_23969 : ∑ t, matrix_family_bilinear_form (V B a) (polynomial_expression_bound_map_of_monomials B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [matrix_family_pairing_comm, pairing_eq_integral_mul_1 B (h.field_tower_derivation_property_of_uniformity t) h.base]
  have h_loc_3515 : ∑ t, ∑ u, matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B (b t) t) (polynomial_expression_bound_map_of_monomials B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ContinuousMeasureTheory_1.bilinear_generators_eq_integral B (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, projective_weight_sum (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (h_loc_4310.const_mul 2) (integrable_finsetSum _ fun t _ => exists_norm_le_mul_pow t),
      integral_const_mul, integral_finsetSum _ fun t _ => exists_norm_le_mul_pow t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((h_loc_16996 t).const_mul 2) (h_loc_11020 t), integral_const_mul]
  have h_loc_6952 :
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t) (prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t) =
      ∑ t, ∑ u, matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B (b t) t) (polynomial_expression_bound_map_of_monomials B (b u) u) := by
    rw [flat.sum_bilinear_form_le hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [matrix_family_pairing_comm, flat.sum_bilinear_form_le (hL t) fun u _ => hL u]
  show isi_100 (V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t) ^ 2 = _
  rw [← pairing_self_eq_norm_sq, flat.add _ hV _ hS _ (flat.box _ hV _ hS), matrix_family_pairing_comm _ (V B a), matrix_family_pairing_comm _ (prime_power_fiber_scaling_finset_sum _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum _ _) (V B a),
    flat.sum_bilinear_form_le hV fun t _ => hL t, h_loc_6952, h_loc_12728, h_loc_23969, h_loc_3515, rhs]
  ring

end AuxiliarySizeBounds

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
