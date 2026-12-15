module

public import P.PowMulMemOfSpanMulLe_M06631
public import P.ExistsValuationAdaptedCoordinates_M82173

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def exists_bounded_eliminant_of_invariant_family (γ : ℝ → ℝ≥0) : M.F := field B (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ
def differentiable_on_fderiv_apply (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := exists_scaled_comparison_maps N (γ μ / μ.toNNReal) s

theorem exists_equivariant_coordinate_lift_1 (hγ : measurable_bounded_on_fundamental_interval p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AuxiliarySizeBounds (differentiable_on_fderiv_apply N s γ') (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ where
  base := (adapted_coordinates_spec N).measurable_bounded_hom hγ
  field_tower_derivation_property_of_uniformity t := (two_torsion_cardinality_spec N s t).measurable_bounded_hom hγ
  supp t μ h0 := by rw [differentiable_on_fderiv_apply, ← h μ (scaled_comparison_of_nonzero_coefficient N s t h0).1, (scaled_comparison_of_nonzero_coefficient N s t h0).2]
theorem val_111 (hγ : measurable_bounded_on_fundamental_interval p γ) : AuxiliarySizeBounds (differentiable_on_fderiv_apply N s γ) (hom (exists_valuation_adapted_coordinates N) γ) fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ :=
  exists_equivariant_coordinate_lift_1 N s hγ fun _ _ => rfl
theorem hom_add_factorization (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AuxiliarySizeBounds (differentiable_on_fderiv_apply N s (γ + γ')) (hom (exists_valuation_adapted_coordinates N) γ) (fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ) ∧
      AuxiliarySizeBounds (differentiable_on_fderiv_apply N s (γ + γ')) (hom (exists_valuation_adapted_coordinates N) γ') fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ' :=
  ⟨exists_equivariant_coordinate_lift_1 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    exists_equivariant_coordinate_lift_1 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem bounded_eliminant_add (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    exists_bounded_eliminant_of_invariant_family B N s (γ + γ') = exists_bounded_eliminant_of_invariant_family B N s γ ⊞₂ exists_bounded_eliminant_of_invariant_family B N s γ' := by
  have parts := hom_add_factorization N s hγ hγ' h0
  simp only [exists_bounded_eliminant_of_invariant_family, (adapted_coordinates_spec N).hom_add_1 h0, (two_torsion_cardinality_spec N s _).hom_add_1 h0]
  exact parts.1.field_add B parts.2
theorem weighted_linear_fraction_add {I : Set ℝ} (hγ : measurable_bounded_on_fundamental_interval p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    exists_bounded_eliminant_of_invariant_family B N s (ω • γ) = exists_valuation_adapted_coordinates N ω • V B γ ⊞₂ projective_set_weight N ω • polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s) := by
  have local_component_at_zero_1 : ∀ t, hom (field_tower_derivation_property_of_uniformity N s t) (ω • γ) = field_tower_derivation_property_of_uniformity N s t ω • γ := fun t => hI ▸ hom_smul_indicator _ (two_torsion_cardinality_spec N s t).zero ω I
  have fiber_of_bijective_sections : hom (exists_valuation_adapted_coordinates N) (ω • γ) = exists_valuation_adapted_coordinates N ω • γ := hI ▸ hom_smul_indicator _ (adapted_coordinates_spec N).zero ω I
  rw [exists_bounded_eliminant_of_invariant_family, (val_111 N s (hγ.smul ω)).valuation_add_single_coordinate B (s := exists_scaled_comparison_maps N ω s) fun u hu μ _ => by simp [local_component_at_zero_1, field_tower_derivation_property_of_uniformity, hu.symm],
    fiber_of_bijective_sections, local_component_at_zero_1, smul_vector B hγ, polynomial_expression_bound_map_of_monomials, B.map_smul_of_ne_zero hγ _ (basis_add_smul_ne_zero _)]
  simp [field_tower_derivation_property_of_uniformity]
theorem profile_difference_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (exists_bounded_eliminant_of_invariant_family B N s γ) (exists_bounded_eliminant_of_invariant_family B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have exists_eval_growth_lipschitz : ∀ f, ZeroPreservingLipschitz N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.hom_pointwise_lipschitz (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (val_111 N s hγ).field_dist_le_of_close_coordinates B (val_111 N s hγ') (by positivity) (exists_eval_growth_lipschitz _ (adapted_coordinates_spec N))
    fun t => exists_eval_growth_lipschitz _ (two_torsion_cardinality_spec N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.independence_condition (y v))
def projective_family_bound (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  real_place_factor p N (fun v => polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s = exists_bounded_eliminant_of_invariant_family B N s γ ⊞₂ real_place_factor p N y s

theorem projective_bound_zero : projective_family_bound B N s y 0 := by
  have h0 : measurable_bounded_on_fundamental_interval p 0 := .const 0
  have indicator_transform_at_six := weighted_linear_fraction_add B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (adapted_coordinates_spec N).zero, projective_set_weight_zero, MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul, box_zero_eq_top] at indicator_transform_at_six
  rw [projective_family_bound, indicator_transform_at_six, zero_box_add_1]
  exact real_place_factor_congr_1 N s fun v _ => by rw [polynomial_expression_bound_map_of_monomials, integral_transform_eq_zero B h0 (basis_add_smul_ne_zero v) fun _ _ => rfl, zero_box_add_1]
include hy
theorem projective_family_bound.projective_bound_smul_add {I : Set ℝ} (hγ : measurable_bounded_on_fundamental_interval p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : projective_family_bound B N s y γ') : projective_family_bound B N s y (ω • γ + γ') := by
  have h_loc_23187 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have filtration_pair_component : ∀ v ∈ N, polynomial_expression_bound_map_of_monomials B (ω • γ + γ') v ⊞₂ y v = ω • polynomial_expression_bound_map_of_monomials B γ v ⊞₂ (polynomial_expression_bound_map_of_monomials B γ' v ⊞₂ y v) := fun v wed_100 => by
    have mem : ∀ β, measurable_bounded_on_fundamental_interval p β → polynomial_expression_bound_map_of_monomials B β v ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := fun β hβ =>
      (convex_projection_of_adjoint B _).pow_mul_mem_of_span_mul_le (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [polynomial_expression_bound_map_of_monomials, B.configuration_add_eq_union (hγ.smul ω) hγ' (basis_add_smul_ne_zero v), ← B.map_smul_of_ne_zero hγ ω (basis_add_smul_ne_zero v)]
    exact valuation_tuple_compatibility.indep_pair_reassoc (mem _ (hγ.smul ω)) (valuation_tuple_compatibility.local_derivation_defect_le (mem _ hγ')) (equivariant_expansion_of_congruence (hy v wed_100) _)
  have parts := hom_add_factorization N s (hγ.smul ω) hγ' h_loc_23187
  rw [projective_family_bound, real_place_factor_congr_1 N s filtration_pair_component,
    real_place_factor_translate_1 hγ hI ω N fun v wed_100 => (algebraic_coordinates_of_disjoint hγ' hγ h0 v).box (algebraic_coordinates_of_independence hγ (hy v wed_100)), h,
    bounded_eliminant_add B N s (hγ.smul ω) hγ' h_loc_23187, ← exists_valuation_adapted_coordinates, ← weighted_linear_fraction_add B N s hγ hI]
  exact (valuation_tuple_compatibility.indep_pair_reassoc (parts.1.pow_mul_mem_of_span_mul_le B) (valuation_tuple_compatibility.local_derivation_defect_le (parts.2.pow_mul_mem_of_span_mul_le B))
    (equivariant_expansion_of_congruence (B.admissible_locus_structure.fib N y s hy) _)).symm
theorem exists_truncated_projective_bound {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    measurable_bounded_on_fundamental_interval p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      projective_family_bound B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, projective_bound_zero B N s⟩
  | succ n ih =>
    have indicator_transform_at_six : measurable_bounded_on_fundamental_interval p ((κ ⁻¹' {n}).indicator Real.toNNReal) := measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(indicator_transform_at_six.smul _).add ih.1, projective_family_bound.projective_bound_smul_add B N s hy indicator_transform_at_six rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem exists_measurable_bounded_approximation (hγ : measurable_bounded_on_fundamental_interval p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have prime_measure_eq_3 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right prime_measure_eq_3.le hμ.1
  · have pos : 0 < δ * μ := mul_pos prime_measure_eq_3 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le prime_measure_eq_3.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem projective_bound_of_measurable (hγ : measurable_bounded_on_fundamental_interval p γ) : projective_family_bound B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have mab_100 : ∀ δ : ℝ≥0, 0 < δ →
      dist (real_place_factor p N (fun v => polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s) (exists_bounded_eliminant_of_invariant_family B N s γ ⊞₂ real_place_factor p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := exists_measurable_bounded_approximation hγ hδ
    obtain ⟨hγ', e⟩ := exists_truncated_projective_bound B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (real_place_factor p N (fun v => polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s) (real_place_factor p N (fun v => polynomial_expression_bound_map_of_monomials B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (dist_place_factor_le_sum N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (dist_translate_scaled_sum _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_le_sqrt_inf_gaps B hγ hγ' (basis_add_smul_ne_zero v) (by positivity) close
    have h₂ := (dist_translate_scaled_sum (exists_bounded_eliminant_of_invariant_family B N s γ) (real_place_factor p N y s) (exists_bounded_eliminant_of_invariant_family B N s γ') (real_place_factor p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := profile_difference_bound B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall mab_100))

omit hy in
theorem real_place_factor_eq_1 (hγ : measurable_bounded_on_fundamental_interval p γ) : real_place_factor p N (polynomial_expression_bound_map_of_monomials B γ) s = exists_bounded_eliminant_of_invariant_family B N s γ := by
  have := projective_bound_of_measurable B N s (y := fun _ => 0) (fun _ _ => B.admissible_locus_structure.cone.zero) hγ
  simpa only [projective_family_bound, box_zero_eq_top, finite_point_modification_zero_1] using this

omit hy in
theorem exists_common_pairing_cone {d d' : finite_coordinate_space p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : NormalizedActionData p M, B'.m = B.m ∧
    (∀ y, B.independence_condition y → B'.independence_condition y) ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v, B.F γ (projective_linear_combination_1 p d d' v) = polynomial_expression_bound_map_of_monomials B' γ v := by
  obtain ⟨φ, fin, dual⟩ := exists_separating_linear_forms _ hd
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix _ φ fin dual
  let B' : NormalizedActionData p M :=
    { B with φ := B.φ.comp (B.a.hom g), eta_100 := fun ι _ S => (B.eta_100 ι _).trans (B.a.eta_100 g ι S) }
  have hF : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v wed_100 => by
    rw [eq_piecewise_filtration B' hγ, eq_piecewise_filtration B hγ, ← EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g v wed_100]; rfl
  have hH : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ ψ, etale_chart_condition p ψ → B'.H γ ψ = B.H γ (chart_action_reindex g ψ) := fun γ hγ ψ hψ => by
    rw [bounded_weight_decomposition B' hγ, bounded_weight_decomposition B hγ, ← EquivariantVectorCovectorFamily.dual_equivariant _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ wed_100 => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => wed_100 (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.chart_action_reindex g) (by simpa using wed_100)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [polynomial_expression_bound_map_of_monomials, hF γ hγ _ (basis_add_smul_ne_zero v)]
    induction v <;> simp [projective_linear_combination_1, projective_line_vector_1, h₀, h₁]

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
