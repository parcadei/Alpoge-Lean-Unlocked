import P.ExistsGeometricBoundOfGenerators_M10359
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.EffectiveForm_1.is_dedekind_order

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

structure LocalRankBounds (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (S : Γ.P → ValuativeRankOneBounds) (D : ∀ π x, ApproximateRootTranslations ℂ (C π x).K (S π)) :
    Prop where
  shape : SublatticeShiftAndTailConditions S
  pair_property_of_singleton : BoundedCurveFrames Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : parameterized_family_condition Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : parameterized_family_condition Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : coordinate_family_compatible Γ C (fun π => Fin (S π).g × branch_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : coordinate_family_compatible Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : coordinate_family_compatible Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : place_family_condition_1 Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : place_family_condition_1 Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : place_family_condition_1 Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {S : Γ.P → ValuativeRankOneBounds} {D : ∀ π x, ApproximateRootTranslations ℂ (C π x).K (S π)}

theorem family_condition_reindex {X s b} (h : BoundedCurveFrames Γ C X s b) (ρ : Hom Γ' Γ) : BoundedCurveFrames Γ' (ρ.transcendental_second_coordinate C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.inertia_action_of_finite_order, h.homogeneous_system_of_integral_extension.pull ρ⟩

theorem LocalRankBounds.pull (h : LocalRankBounds Γ C S D) (ρ : Hom Γ' Γ) :
    LocalRankBounds Γ' (ρ.transcendental_second_coordinate C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.inertia_action_of_finite_order, family_condition_reindex h.pair_property_of_singleton ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem LocalRankBounds.exists_uniform_residue_bound (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (h : LocalRankBounds Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ homogeneous_elimination_estimate (S π).n₀ (S π).n₁) :
    parameterized_family_condition Γ (fun π => complex_function_condition_2 (S π) (w π)) fun π x t => derivation_bound_of_polynomial_system (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (nhds_within_eq_of_generation_bounds.pl.val (h.pair_property_of_singleton.cur.pull ρ) (h.Q.pullback_of_parameter_condition ρ fun π => (j π).2.2)
    (h.G.pullback_of_parameter_condition ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem polynomial_system_derivation_bound (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (h : TranscendentalParameter Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : place_family_condition_1 Γ C (fun π => Fin (M π)) Q)
    (hf : coordinate_family_compatible Γ C (fun π => Fin (r π)) f) :
    parameterized_family_condition Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => derivation_bound_of_polynomial_system (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (nhds_within_eq_of_generation_bounds.pl.val (h.pull ρ) (hQ.pullback_of_parameter_condition ρ fun π => (j π).2) (hf.pullback_of_parameter_condition ρ fun π => (j π).1) :)

theorem matrix_position_of_selection (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) {r M : Γ.P → ℕ} (hr : SublatticeShiftAndTailConditions r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : parameterized_family_condition Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    matrix_abs_value Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (nhds_within_eq_of_generation_bounds.defs.hom_bound (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((subgroup_growth_condition.fin hr).witt_filtration_finset_prod (.fin hr)) fun _ ρ j => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.eq (h.pullback_of_parameter_condition ρ fun π => ((j π).1, σ _ (j π).2))
      (nhds_within_eq_of_generation_bounds.homogeneous_term_weight.ite (nhds_within_eq_of_generation_bounds.defs.pure fun π => (j π).1 = (j π).2) nhds_within_eq_of_generation_bounds.homogeneous_term_weight.one nhds_within_eq_of_generation_bounds.homogeneous_term_weight.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem LocalRankBounds.projective_chart_valuation_estimate (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (h : LocalRankBounds Γ C S D) : matrix_abs_value Γ fun π x => (D π x).PolynomialBranchConditions := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := commuting_nilpotent_derivation_reduction h.shape
  have hE := h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (elimination_indices_mem _ _).2.2.2.2
  have eigenspace_inf_finrank_bound : SublatticeShiftAndTailConditions fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := bounded_sum_dim g (by fun_prop)
  have c1 : matrix_abs_value Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    nhds_within_eq_of_generation_bounds.defs.hom_bound (.fin g) fun _ ρ j => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.ne (h.q.pullback_of_parameter_condition ρ j) nhds_within_eq_of_generation_bounds.homogeneous_term_weight.zero
  have c2 : matrix_abs_value Γ fun π x => ∀ ν, (((D π x).one_le_valuation_of_integral_ratios ν).E.submatrix id (S π).σ).det ≠ 0 :=
    nhds_within_eq_of_generation_bounds.defs.hom_bound (.fin g) fun _ ρ j => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.ne (nhds_within_eq_of_generation_bounds.homogeneous_term_weight.det (eigenspace_inf_finrank_bound.comp ρ.inertia_action_of_finite_order) (.intro fun _ ρ' i =>
      ((hE.pull ρ).pullback_of_parameter_condition ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) nhds_within_eq_of_generation_bounds.homogeneous_term_weight.zero
  have curve_point_vanishing_of_fiber_hypotheses : matrix_abs_value Γ fun π x => ∀ t : Fin (S π).g × homogeneous_elimination_estimate (S π).n₀ (S π).n₁,
      Dua_100 (D π x).X t.2 ((D π x).G t.1 t.2) :=
    nhds_within_eq_of_generation_bounds.defs.hom_bound ((subgroup_growth_condition.fin g).witt_filtration_finset_prod (subgroup_growth_of_elimination _ _)) fun _ ρ j =>
      have hw := bounded_sum_of_elimination (n₀.comp ρ.inertia_action_of_finite_order) (n₁.comp ρ.inertia_action_of_finite_order) fun π => (j π).2.2
      wl.basis (family_condition_reindex h.pair_property_of_singleton ρ) hw (bounded_sum_dim (g.comp ρ.inertia_action_of_finite_order) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).pullback_of_parameter_condition ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := nhds_within_eq_of_generation_bounds.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (nhds_within_eq_of_generation_bounds.pl.prime_matrix_condition_of_siegel_geometry h.pair_property_of_singleton.cur g) <| d.and (wl.branch h.pair_property_of_singleton) <|
    d.and (d.and (wl.eq_zero_of_grid_vanishing h.pair_property_of_singleton L M h.Q) <| d.and (wl.eq_zero_of_grid_vanishing h.pair_property_of_singleton L' M' h.Q') (wl.eq_zero_of_grid_vanishing h.pair_property_of_singleton L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.exists_integral_tuple_of_valuation_bound (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.pair_property_of_singleton L) <|
      d.and (wl.exists_integral_tuple_of_valuation_bound (w := fun π => (S π).m) h.pair_property_of_singleton L') (wl.exists_integral_tuple_of_valuation_bound (w := fun _ => 1) h.pair_property_of_singleton L₁)) <|
    d.and (d.and c1 <| d.and c2 curve_point_vanishing_of_fiber_hypotheses) <|
    d.and (d.and (wl.basis h.pair_property_of_singleton m (bounded_sum_dim g m) h.f) (wl.basis h.pair_property_of_singleton (.const 1) g h.f₁)) <|
    d.and (matrix_position_of_selection nhds_within_eq_of_generation_bounds (bounded_sum_dim g m) (polynomial_system_derivation_bound nhds_within_eq_of_generation_bounds h.pair_property_of_singleton.cur h.Q' h.f) fun π => (S π).σ')
      (matrix_position_of_selection nhds_within_eq_of_generation_bounds g (polynomial_system_derivation_bound nhds_within_eq_of_generation_bounds h.pair_property_of_singleton.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.prime_matrix_condition_of_siegel_geometry, o.branch, o.eq_zero_of_grid_vanishing, o.exists_integral_tuple_of_valuation_bound, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨abv_100.1 ν, abv_100.2.1 ν, fun w hw => abv_100.2.2 (ν, ⟨w, hw⟩)⟩, h7, h_loc_9582⟩⟩

theorem LocalRankBounds.exists_geometric_bound_of_generators (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (h : LocalRankBounds Γ C S D) (ok : ∀ π x, (D π x).PolynomialBranchConditions) :
    parameterized_family_condition Γ (fun π => PairedCoordinateIndices (S π)) fun π x => exists_geometric_bound_of_generators (D π x).exists_exponential_counting_parameters := by
  have w (π) := elimination_indices_mem (S π).n₀ (S π).n₁
  have hB : parameterized_family_condition Γ (fun π => complex_function_condition_2 (S π) (S π).n₀) fun π x t => ((D π x).one_le_valuation_of_integral_ratios t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (nhds_within_eq_of_generation_bounds.pl.val (h.pair_property_of_singleton.cur.pull ρ) (h.Q.pullback_of_parameter_condition ρ fun π => (j π).2.2) (nhds_within_eq_of_generation_bounds.fn.aev_100
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.pair_property_of_singleton.cur.pull ρ) (h.pair_property_of_singleton.x.pull ρ)
      (h.G.pullback_of_parameter_condition ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : parameterized_family_condition Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).one_le_valuation_of_integral_ratios t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (family_condition_reindex h.pair_property_of_singleton ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).pullback_of_parameter_condition ρ' fun π => ((j _).2.1, i π) :))
      (h.G.pullback_of_parameter_condition ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, Dua_100.pow_mul_mem_of_span_mul_le (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : place_family_condition_1 Γ C (fun π => Fin (M π)) Q) :
      parameterized_family_condition Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (nhds_within_eq_of_generation_bounds.pl.val (h.pair_property_of_singleton.cur.pull ρ) (hQ.pullback_of_parameter_condition ρ j) (h.pair_property_of_singleton.x.pull ρ) :)
  have t := nhds_within_eq_of_generation_bounds.homogeneous_term_weight
  exact (t.elim (t.elim h.q <| t.elim (h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds _ fun π => (w π).1) <| t.elim (h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds _ fun π => (w π).2.2.1) <| t.elim (h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds _ fun π => (w π).2.2.2.1) <|
    t.elim (h.exists_uniform_residue_bound nhds_within_eq_of_generation_bounds _ fun π => (w π).2.2.2.2) hp) <| t.elim h.pair_property_of_singleton.homogeneous_system_of_integral_extension <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (polynomial_system_derivation_bound nhds_within_eq_of_generation_bounds h.pair_property_of_singleton.cur h.Q' h.f)
      (polynomial_system_derivation_bound nhds_within_eq_of_generation_bounds h.pair_property_of_singleton.cur h.Q₁ h.f₁) :)

theorem LocalRankBounds.both (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (h : LocalRankBounds Γ C S D) {t} (ht : parameterized_family_condition Γ (fun π => PairedCoordinateIndices (S π)) t) :
    matrix_abs_value Γ fun π x => (D π x).PolynomialBranchConditions ∧ t π x = is_dedekind_order.exists_geometric_bound_of_generators (D π x).exists_exponential_counting_parameters :=
  nhds_within_eq_of_generation_bounds.defs.polynomial_bound_eq (h.projective_chart_valuation_estimate nhds_within_eq_of_generation_bounds wl) fun _ ρ ok => (nhds_within_eq_of_generation_bounds.defs.hom_bound (paired_indices_growth (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = is_dedekind_order.exists_geometric_bound_of_generators (D (ρ.par π) (ρ.pt x)).exists_exponential_counting_parameters i) fun _ ρ' j =>
      nhds_within_eq_of_generation_bounds.homogeneous_term_weight.eq ((ht.pull ρ).pullback_of_parameter_condition ρ' j) (((h.pull ρ).exists_geometric_bound_of_generators nhds_within_eq_of_generation_bounds wl ok).pullback_of_parameter_condition ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → IndependentTriple (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → PairedCoordinateIndices (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem homogeneous_family_condition (hc : parameterized_family_condition Γ (fun π => IndependentTriple (S π) (n π)) c) :
    parameterized_family_condition Γ (fun π => Fin (S π).s) fun π x => homogeneous_system_of_integral_extension (c π x) :=
  .intro fun _ ρ j => (hc.pullback_of_parameter_condition ρ fun π => .inr (.inl (j π)) :)

theorem coordinate_matrix_position (hc : parameterized_family_condition Γ (fun π => IndependentTriple (S π) (n π)) c) :
    parameterized_family_condition Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => coordinate_coefficient_matrix (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.pullback_of_parameter_condition ρ fun π => .inr (.inr (.inl (j π))) :)

theorem branch_index_family_compatible (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (hC : TranscendentalParameter Γ C) (hS : SublatticeShiftAndTailConditions S) (hc : parameterized_family_condition Γ (fun π => IndependentTriple (S π) (n π)) c)
    (hX : compatible_field_section Γ C fun π x => (X π x).x)
    (he : coordinate_family_compatible Γ C (fun π => branch_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : coordinate_family_compatible Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : place_family_condition_1 Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    LocalRankBounds Γ C S fun π x => exists_limit_polynomial_system (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := commuting_nilpotent_derivation_reduction hS
  refine ⟨hS, ⟨hC, hX, p.s, homogeneous_family_condition hc⟩, coordinate_matrix_position hc,
    .intro fun _ ρ j => (hc.pullback_of_parameter_condition ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.pullback_of_parameter_condition ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.pullback_of_parameter_condition ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.pullback_of_parameter_condition ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.pullback_of_parameter_condition ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.pullback_of_parameter_condition ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := bounded_sum_of_elimination (p.n₀.comp ρ.inertia_action_of_finite_order) (p.n₁.comp ρ.inertia_action_of_finite_order) fun π => (j π).2.1.2
  refine (nhds_within_eq_of_generation_bounds.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (bounded_sum_dim (p.g.comp ρ.inertia_action_of_finite_order) hw))
    (.intro fun _ ρ' i => (nhds_within_eq_of_generation_bounds.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).pullback_of_parameter_condition ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).pullback_of_parameter_condition ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [exists_limit_polynomial_system, homogeneous_relations_change_basis, dite_eq_left (j π).2.1.2]

theorem coordinate_section_compatibility (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (hC : TranscendentalParameter Γ C) (hS : SublatticeShiftAndTailConditions S) (hc : parameterized_family_condition Γ (fun π => IndependentTriple (S π) (n π)) c)
    (ht : parameterized_family_condition Γ (fun π => PairedCoordinateIndices (S π)) t) (hX : compatible_field_section Γ C fun π x => (X π x).x)
    (he : coordinate_family_compatible Γ C (fun π => branch_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    matrix_abs_value Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := commuting_nilpotent_derivation_reduction hS
  obtain ⟨d, total_degree_aeval_le_sq, hd⟩ := hX.1
  refine nhds_within_eq_of_generation_bounds.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => nhds_within_eq_of_generation_bounds.pl.ex (hC.pull ρ) (((subgroup_growth_condition.fin M).pol_100 ((subgroup_growth_condition.fin M').pol_100 (.fin M₁))).comp ρ.inertia_action_of_finite_order)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : frobenius_filtration_independence_bound ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (nhds_within_eq_of_generation_bounds.form ℂ (C π x).K).form (X π x) w
    rw [o.prime_matrix_condition_of_siegel_geometry] at h3
    rintro (i | i)
    · exact (h3 _ _ (Dua_100.pow_mul_mem_of_span_mul_le o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (Dua_100.pow_mul_mem_of_span_mul_le o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((branch_index_family_compatible (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) nhds_within_eq_of_generation_bounds ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.inertia_action_of_finite_order).comp ρ'.inertia_action_of_finite_order) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both nhds_within_eq_of_generation_bounds wl ((ht.pull ρ).pull ρ') :)

theorem power_series_evaluation_bound (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (hC : TranscendentalParameter Γ C) (hS : SublatticeShiftAndTailConditions S) (hn : SublatticeShiftAndTailConditions n)
    (hc : parameterized_family_condition Γ (fun π => IndependentTriple (S π) (n π)) c) (ht : parameterized_family_condition Γ (fun π => PairedCoordinateIndices (S π)) t) :
    matrix_abs_value Γ fun π x => power_series_evaluation_condition (c π x) (t π x) (C π x).z := by
  have p := commuting_nilpotent_derivation_reduction hS
  refine nhds_within_eq_of_generation_bounds.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.pullback_of_parameter_condition ρ fun π => .inl (j π) :)))
    ((wl.bounded_parameter_frame_relation (R := fun π x X f => Core (c π x) X (filtration_polynomial_data f) (t π x)) hC p.s (homogeneous_family_condition hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [core_filtration_eq])
  exact (coordinate_section_compatibility (X := X) (e := e) nhds_within_eq_of_generation_bounds wl (hC.pull ρ) (hS.comp ρ.inertia_action_of_finite_order) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [core_filtration_eq]

end w_arith.EffectiveForm_1.is_dedekind_order
