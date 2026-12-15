module

public import P.PolynomialExpressionBoundMapOfMonomial_M47207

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
theorem aeval_mem_adjoin_of_coeff_mem {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_interval_1 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((aeval_mem_adjoin_of_coeff_mem h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_of_bounded_on_interval_1 (hγ.mul hγ') h
include hd
include hγ' in
theorem functional_congr (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.functional_congr hγ hγ' ((aeval_mem_adjoin_of_coeff_mem B.measure_compl_ico_eq_zero).mono h) hd
theorem integral_transform_eq_zero (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [functional_congr B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.map_smul_of_ne_zero hγ 0 hd, MetricCone.nnreal_zero_smul]
include hγ' in
theorem dist_le_sqrt_inf_gaps {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := int_101 hγ hγ B.measure_compl_ico_eq_zero
  have i₂ := int_101 hγ' hγ' B.measure_compl_ico_eq_zero
  have i₃ := (int_101 hγ hγ' B.measure_compl_ico_eq_zero).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul hγ hγ hd, B.bilinear_form_eq_integral_mul hγ' hγ' hd, B.bilinear_form_eq_integral_mul hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((aeval_mem_adjoin_of_coeff_mem B.measure_compl_ico_eq_zero).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end h_arg_5907

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
theorem polar_cone_pairing_estimate (h : s ≠ t) : ∃ 𝒦 : Set M.F, AdditivePairingCone 𝒦 ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → polynomial_expression_bound_map_of_monomials B γ s ∈ 𝒦 ∧ polynomial_expression_bound_map_of_monomials B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := exists_separating_linear_forms _ (linear_independent_projective_vectors h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_pairing_cone_of_dual_family _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def exists_conjugate_correspondence (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem conjugate_ne_self (t : OnePoint (ZMod p)) : exists_conjugate_correspondence t ≠ t := by induction t <;> simp [exists_conjugate_correspondence]
include hγ
theorem smul_vector (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.map_smul_of_ne_zero hγ c (exponent_ne_zero_1 0), B.map_smul_of_ne_zero hγ c (exponent_ne_zero_1 1), smul_metric_cone_box]
include hγ'
theorem linear_generators_add {β β'} (hβ : measurable_bounded_on_fundamental_interval p β) (hβ' : measurable_bounded_on_fundamental_interval p β') (h : s ≠ t) :
    polynomial_expression_bound_map_of_monomials B γ s ⊞₂ polynomial_expression_bound_map_of_monomials B γ' t ⊞₂ (polynomial_expression_bound_map_of_monomials B β s ⊞₂ polynomial_expression_bound_map_of_monomials B β' t) = polynomial_expression_bound_map_of_monomials B (γ + β) s ⊞₂ polynomial_expression_bound_map_of_monomials B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := polar_cone_pairing_estimate B h
  rw [flat.partial_add_interchange (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.configuration_add_eq_union hγ hβ (basis_add_smul_ne_zero s), ← B.configuration_add_eq_union hγ' hβ' (basis_add_smul_ne_zero t)]
theorem valuation_add : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := conjugate_ne_self (p := p) OnePoint.infty
  rw [(pair_decomposition_of_ne B (hγ.add hγ') h).1, (pair_decomposition_of_ne B hγ h).1, (pair_decomposition_of_ne B hγ' h).1, linear_generators_add B hγ hγ hγ' hγ' h]
theorem pairing_eq_integral_mul_1 (t) : matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := polar_cone_pairing_estimate B (conjugate_ne_self t)
  rw [(pair_decomposition_of_ne B hγ' (conjugate_ne_self t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    bilinear_generators_eq_integral B hγ hγ', bilinear_generators_eq_integral B hγ hγ']
  simp [(conjugate_ne_self t).symm]
theorem dist_transform_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_le_sqrt_inf_gaps B hγ hγ' (exponent_ne_zero_1 0) hε h
  have h₁ := dist_le_sqrt_inf_gaps B hγ hγ' (exponent_ne_zero_1 1) hε h
  exact (dist_translate_scaled_sum _ _ _ _).trans (by linarith)
end Frame

def projective_parameter_pairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, measurable_bounded_on_fundamental_interval p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, measurable_bounded_on_fundamental_interval p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (polynomial_expression_bound_map_of_monomials B b t, hyp B b (exists_conjugate_correspondence t))}
theorem convex_projection_of_adjoint (σ : ℝ → OnePoint (ZMod p)) : ConvexProjectionFamily (projective_parameter_pairs B σ) where
  adj_100 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [compatible_vector_covector_pair B ha, B.adj_100 hb (projective_point_condition_2 _) (projective_functional_ne_zero_1 (conjugate_ne_self t))]
  the_104 := by
    have ne := conjugate_ne_self (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(pair_decomposition_of_ne B ha ne).1, (pair_decomposition_of_ne B ha ne).2]
        exact ⟨HomogeneousEliminationData.box (compatible_vector_covector_pair B ha') (homogeneous_elimination_transforms B ha' ha _).2.1 (homogeneous_elimination_transforms B ha' ha _).2.1,
          HomogeneousEliminationData.box (compatible_vector_covector_pair B ha') (homogeneous_elimination_transforms B ha' ha _).2.2 (homogeneous_elimination_transforms B ha' ha _).2.2⟩
      · have o := B.adj_100 hb' (projective_point_condition_2 _) (projective_functional_ne_zero_1 (conjugate_ne_self t'))
        have k := exists_common_matrix_levels o (compatible_vector_covector_pair B ha) (((compatible_vector_covector_pair B ha).filtration_split_iff _).2 (homogeneous_elimination_transforms B ha hb' t').2.1)
          (((compatible_vector_covector_pair B ha).filtration_split_iff _).2 (homogeneous_elimination_transforms B ha hb' (exists_conjugate_correspondence t')).2.2)
        exact ⟨(o.filtration_split_iff _).1 k.1, (o.filtration_split_iff _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(homogeneous_elimination_transforms B ha' hb t).2.1, (homogeneous_elimination_transforms B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [HomogeneousEliminationData, bilinear_generators_eq_integral B hb hb', pairing_eq_neg_integral B hb hb', bilinear_form_hyp B hb hb', matrix_family_pairing_comm (hyp B b _) (polynomial_expression_bound_map_of_monomials B b' t),
          pairing_eq_neg_integral B hb' hb, (conjugate_ne_self t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h_loc_23187 : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [HomogeneousEliminationData, hyperbolic_pairings_eq_zero B hb hb' h0, matrix_family_pairing_comm (hyp B b _) (polynomial_expression_bound_map_of_monomials B b' t'), hyperbolic_pairings_eq_zero B hb' hb h_loc_23187]
theorem equivariant_expansion_of_congruence {B : NormalizedActionData p M} {y : M.F} (h : B.independence_condition y) (σ) : equivariant_expansion_condition (projective_parameter_pairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(algebraic_coordinates_of_independence ha h).homogeneous_elimination_transforms ha, (algebraic_coordinates_of_independence hb h).elimination_of_distinct_indices hb (conjugate_ne_self t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun t => polynomial_expression_bound_map_of_monomials B (b t) t
def projective_weight_sum (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure AuxiliarySizeBounds (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : measurable_bounded_on_fundamental_interval p a
  field_tower_derivation_property_of_uniformity : ∀ t, measurable_bounded_on_fundamental_interval p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace AuxiliarySizeBounds
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : AuxiliarySizeBounds σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem frame_pair_mem_relation : V B a ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) := (convex_projection_of_adjoint B σ).pow_mul_mem_of_span_mul_le (.inl ⟨a, h.base, rfl⟩)
theorem linear_mem_lifts_of_bounded (t) : polynomial_expression_bound_map_of_monomials B (b t) t ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  (convex_projection_of_adjoint B σ).pow_mul_mem_of_span_mul_le (.inr ⟨b t, t, h.field_tower_derivation_property_of_uniformity t, h.supp t, rfl⟩)
theorem pow_mul_mem_of_span_mul_le : field B a b ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  (convex_projection_of_adjoint B σ).valuation_pairing_cone.box _ (h.frame_pair_mem_relation B) _ ((convex_projection_of_adjoint B σ).valuation_pairing_cone.finset_sum_mem_cone fun t _ => h.linear_mem_lifts_of_bounded B t)
theorem field_add (h' : AuxiliarySizeBounds σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  rw [field, field, field, flat.partial_add_interchange (h.frame_pair_mem_relation B) (flat.finset_sum_mem_cone fun t _ => h.linear_mem_lifts_of_bounded B t) (h'.frame_pair_mem_relation B)
    (flat.finset_sum_mem_cone fun t _ => h'.linear_mem_lifts_of_bounded B t), valuation_add B h.base h'.base,
    ← flat.pair_finset_sum (fun t _ => h.linear_mem_lifts_of_bounded B t) fun t _ => h'.linear_mem_lifts_of_bounded B t]
  exact congrArg _ (finset_sum_character_congr_1 fun t _ => B.configuration_add_eq_union (h.field_tower_derivation_property_of_uniformity t) (h'.field_tower_derivation_property_of_uniformity t) (basis_add_smul_ne_zero t))
theorem bilinear_field_eq_zero {y : M.F} (hy : B.independence_condition y) : matrix_family_bilinear_form y (field B a b) = 0 := by
  have cone := (convex_projection_of_adjoint B σ).orthogonal_valuation_subspace (equivariant_expansion_of_congruence hy σ)
  have monotone_scale_operator_estimate : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ t, matrix_family_bilinear_form y (polynomial_expression_bound_map_of_monomials B γ t) = 0 := fun γ hγ t => (hy.frame_vanishing_and_independence hγ).1 _ (basis_add_smul_ne_zero t)
  refine (cone.box _ ⟨h.frame_pair_mem_relation B, ?_⟩ _ (cone.prime_power_fiber_scaling_finset_sum fun t _ => ⟨h.linear_mem_lifts_of_bounded B t, monotone_scale_operator_estimate _ (h.field_tower_derivation_property_of_uniformity t) t⟩)).2
  have pos := algebraic_coordinates_of_independence h.base hy
  have pair := pair_decomposition_of_ne B h.base (conjugate_ne_self OnePoint.infty)
  have h₁ : 0 ≤ matrix_family_bilinear_form y (V B a) := pair.1 ▸ bilinear_form_nonneg_add (pos _).1 (pos _).1
  have h₂ : 0 ≤ matrix_family_bilinear_form y (V' B a) := pair.2 ▸ bilinear_form_nonneg_add (pos _).2 (pos _).2
  linarith [(compatible_vector_covector_pair B h.base).bilinear_le_adjoint_transform y]
open Classical in
theorem field_split_two_indices (hst : s ≠ t) : field B a b = polynomial_expression_bound_map_of_monomials B (a + b s) s ⊞₂ polynomial_expression_bound_map_of_monomials B (a + b t) t ⊞₂
    prime_power_fiber_scaling_finset_sum ((Finset.univ.erase s).erase t) fun u => polynomial_expression_bound_map_of_monomials B (b u) u := by
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  rw [field, flat.sum_eq_pair_add_sum_erase hst (h.linear_mem_lifts_of_bounded B), ← flat.indep_pair_reassoc (h.frame_pair_mem_relation B)
    (flat.box _ (h.linear_mem_lifts_of_bounded B s) _ (h.linear_mem_lifts_of_bounded B t)) (flat.finset_sum_mem_cone fun u _ => h.linear_mem_lifts_of_bounded B u),
    (pair_decomposition_of_ne B h.base hst).1, linear_generators_add B h.base h.base (h.field_tower_derivation_property_of_uniformity s) (h.field_tower_derivation_property_of_uniformity t) hst]
theorem linear_fraction_sum_eq (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = polynomial_expression_bound_map_of_monomials B (a + b s) s ⊞₂ polynomial_expression_bound_map_of_monomials B (a + b t) t := by
  rw [h.field_split_two_indices B hst, finset_sum_character_eq_zero, box_zero_eq_top]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact integral_transform_eq_zero B (h.field_tower_derivation_property_of_uniformity u) (basis_add_smul_ne_zero u) (h0 u hu.2.1 hu.1)
theorem valuation_add_single_coordinate (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ polynomial_expression_bound_map_of_monomials B (b s) s := by
  rw [field, (convex_projection_of_adjoint B σ).valuation_pairing_cone.sum_character_eq_single (u := fun t => polynomial_expression_bound_map_of_monomials B (b t) t) (Finset.mem_univ s) (h.linear_mem_lifts_of_bounded B s)
    fun u _ hu => integral_transform_eq_zero B (h.field_tower_derivation_property_of_uniformity u) (basis_add_smul_ne_zero u) (h0 u hu)]
theorem field_dist_le_of_close_coordinates {σ'} (h' : AuxiliarySizeBounds σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add (dist_transform_le B h.base h'.base hε ha) ((dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_le_sqrt_inf_gaps B (h.field_tower_derivation_property_of_uniformity t) (h'.field_tower_derivation_property_of_uniformity t) (basis_add_smul_ne_zero t) hε (hb t)
theorem integrable_projective_weight_sum {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => projective_weight_sum (a μ) fun t => b t μ) m :=
  ((int_101 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((int_101 (h.field_tower_derivation_property_of_uniformity t) h.base hm).const_mul 2).add (int_101 (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity t) hm))
theorem field_norm_sq_eq_integral : isi_100 (field B a b) ^ 2 = ∫ μ, projective_weight_sum (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (convex_projection_of_adjoint B σ).valuation_pairing_cone
  have mem := fun t (_ : t ∈ Finset.univ) => h.linear_mem_lifts_of_bounded B t
  have coordinate_span : matrix_family_bilinear_form (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (pair_decomposition_of_ne B h.base (conjugate_ne_self OnePoint.infty)).1
    have add := HomogeneousEliminationData.pairing_add_of_complementary (compatible_vector_covector_pair B h.base) (homogeneous_elimination_transforms B h.base h.base (exists_conjugate_correspondence OnePoint.infty)).2.1
      (homogeneous_elimination_transforms B h.base h.base OnePoint.infty).2.1
    rw [← pair, matrix_family_pairing_comm _ (polynomial_expression_bound_map_of_monomials B a _), matrix_family_pairing_comm _ (polynomial_expression_bound_map_of_monomials B a _), pairing_eq_integral_mul_1 B h.base h.base,
      pairing_eq_integral_mul_1 B h.base h.base] at add
    rw [add, two_mul]
  have galois_double_theta_translate : ∀ t, matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun u => polynomial_expression_bound_map_of_monomials B (b u) u) (polynomial_expression_bound_map_of_monomials B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [matrix_family_pairing_comm _ (polynomial_expression_bound_map_of_monomials B (b t) t), flat.sum_bilinear_form_le (h.linear_mem_lifts_of_bounded B t) mem, bilinear_generators_eq_integral B (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity _)]
  have lie_bracket_space_2 : ∀ t, matrix_family_bilinear_form (V B a) (polynomial_expression_bound_map_of_monomials B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [matrix_family_pairing_comm, pairing_eq_integral_mul_1 B (h.field_tower_derivation_property_of_uniformity t) h.base]
  have i₁ := (int_101 h.base h.base B.measure_compl_ico_eq_zero).const_mul 2
  have i₂ := fun t => (int_101 (h.field_tower_derivation_property_of_uniformity t) h.base B.measure_compl_ico_eq_zero).const_mul 2
  have i₃ := fun t => int_101 (h.field_tower_derivation_property_of_uniformity t) (h.field_tower_derivation_property_of_uniformity t) B.measure_compl_ico_eq_zero
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, coordinate_span, flat.sum_bilinear_form_le (flat.finset_sum_mem_cone mem) mem,
    flat.sum_bilinear_form_le (h.frame_pair_mem_relation B) mem]
  simp only [galois_double_theta_translate, lie_bracket_space_2, projective_weight_sum]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end AuxiliarySizeBounds

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
