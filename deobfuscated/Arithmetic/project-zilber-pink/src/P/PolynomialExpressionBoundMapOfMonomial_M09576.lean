import P.Matrix_Complex_M91603

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev analytic_coordinate_family (𝒥 : AnalyticCoordinateData g r M) := double_block_equiv (g + r) ⊕ is_admissible_complex_matrix g r M ⊕ Fin 𝒥.n
abbrev subgroup_set_condition (G ω : ℕ) := Bool × Option (Fin ω) × double_block_equiv G
abbrev ContainsSpecialLinear_1 (𝒥 : AnalyticCoordinateData g r M) (n ω : ℕ) := (analytic_coordinate_family 𝒥 ⊕ subgroup_set_condition (g + r) ω) ⊕ (Fin n × analytic_coordinate_family 𝒥) ⊕ Fin ω ⊕ (Fin n × is_admissible_complex_matrix g r M)
def polynomial_expression_bound_map_of_monomials {𝒥 : AnalyticCoordinateData g r M} {n ω : ℕ} (x : ContainsSpecialLinear_1 𝒥 n ω → ℂ) (ε : Bool) : WittCoordinateLift (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (𝔮 : Lie (g + r)) (p : WittCoordinateLift (g + r)) (K : Subfield ℂ) (𝒥 : AnalyticCoordinateData g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → IteratedIdealBounds r ℚ) (T : WittCoordinateLift (g + r)) (x : ContainsSpecialLinear_1 𝒥 (z + u) ω → ℂ) : Prop where
  adm : SmallRangeSequence 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.exists_column_choice_for_det_product F.Alg_100 p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * polynomial_expression_bound_map_of_monomials x true = polynomial_expression_bound_map_of_monomials x false
  det : (polynomial_expression_bound_map_of_monomials x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  lattice_estimate_of_iterate_growth : ∀ j, ∃ Δ : WittCoordinateLift (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = differentiable_on_fderiv_apply 𝒥.η T Δ k
  homogeneous_triple_comparison : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((coordinate_lift_mul_vec (S i) k - coordinate_lift_mul_vec (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (WittCoordinateLift (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, lie_subspace_compatible 𝔩 T ∧ X = analytic_sequence_of_auxiliary_hypotheses 𝔩 T) →
    (∀ T' ∈ theta_coordinate_value_pow_four_transform g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, indexed_substitution_condition K f → f (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T) = 0 → f (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, lie_subspace_compatible 𝔩 T → X ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 T → ω ≤ dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 T) T

theorem analytic_at_coordinate_composition (evr_100 : vector_submodule_of_matrix) (𝒥 : AnalyticCoordinateData g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → analytic_index (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : analytic_coordinate_family 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (differentiable_on_fderiv_apply 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, dot_product_singleton_words, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : analytic_index (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : WittCoordinateLift (g + r) in 𝓝[theta_coordinate_value_pow_four_transform g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : analytic_index (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, analytic_at_frame_coordinate evr_100 m1 dot_product_singleton_words k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[theta_coordinate_value_pow_four_transform g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have ana_103 := (p1.comp hB).congr e.symm
  refine ⟨ana_103, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (tendsto_symmetric_perturbation m1 (is_symm_fderiv hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [differentiable_on_fderiv_apply, e2.deriv_eq, (has_deriv_at_line_zero p1.differentiableAt _).deriv]
  have := has_deriv_at_line_zero ana_103.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem arithmetic_action_image (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ)
    {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : (∃ 𝔩 T', lie_subspace_compatible 𝔩 T' ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T = analytic_sequence_of_auxiliary_hypotheses 𝔩 T') ∧
    (T ∈ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T → arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T) := by
  have A := (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := (transfer_lie_bounds G l hγ (witt_lift_action_compatible G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.exists_spanning_field_generators l), matrix_submodule_bound_combined⟩, fun h => ?_⟩
  rw [matrix_submodule_bound_combined] at h ⊢
  have A' := (t2 A).mem_auxiliary_sequence_of_small_range.1 h
  rw [← (t2 A).chart_fiber_eq A']
  refine ((l.analytic_continuity_2 g r _ T (A'.exists_spanning_field_generators l)).2.2.2.1 _ (A.exists_spanning_field_generators l)).2.2.2.1.2 ?_
  rw [(t2 A).twice_valuation_bound_eq_lift_add_finrank l A', integral_base_of_positive_level]
  exact dyadic_bound_mono (le_inf (sup_le (A'.transform_subobject_le_lie l) le_sup_right) le_rfl) T

def analytic_continuity_condition_56 : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}, Num_100 g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, bounded_doubled_coordinates g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (AnalyticCoordinateData g r M)},
    (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → IteratedIdealBounds r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : WittCoordinateLift (g + r)}, SmallRangeSequence 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (dyadic_quadratic_valuation_bound 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.total_degree_aeval_le_sq p) ω S T x
end is_admissible_matrix
