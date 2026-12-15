import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMap
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric Filter Topology K
open holds_after_finite_extension (HomogeneousConePresentation)
open holds_after_finite_extension.AnalyticDifferentiation_5 (polynomial_expression_bound_map_of_monomials)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {R b : ℕ}

def eventually_analytic_orbit_relation (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : HomogeneousConePresentation D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.ana_103.1 _ m) (polynomial_expression_bound_map_of_monomials (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    ana_103 := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.ana_103.2⟩
    cr := fun v m => holds_after_finite_extension.AnalyticDifferentiation_5.siegel_lattice_integrality L.lie_norm_bound L.lie_matrix_norm_bound (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    integral_of_derivation_valuation_bounds := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (polynomial_expression_bound_map_of_monomials g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (arithmeticAction_1 γ (c.pt v))) (f := g.mulVec) (c.integral_of_derivation_valuation_bounds γ k _ m) (polynomial_expression_bound_map_of_monomials g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem homogeneous_relations_change_basis (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : HeightGrowthBounds D R) : ∃ c : HomogeneousConePresentation D, dependent_automorphy_entries ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := lie_matrix_subgroup.Int_100.analytic_condition_of_graded_generators D
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  have : ScaleDominates (coordinate_row_pairing h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (exists_bounded_witness_and_card_bound (NumberFieldPolynomials_5.exi_138 h.1 (j := 100)) (o097893 (coordinate_row_pairing h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (quotient_mem_of_not_exceptional (coordinate_row_pairing h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := homogeneous_relations_change_basis c B m
  rw [NumberFieldPolynomials_5.iterate_bound_add] at a
  exact ⟨eventually_analytic_orbit_relation c g g' e, fun j => NumberFieldPolynomials_5.iterate_bound_add (j := 1) (k := 105) ▸ (box_parametrization_principle.weighted_vanishing_transfer.2.2 _ _ (NumberFieldPolynomials_5.exi_138 h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem G.smooth_transition_chain_rule (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.pow_mul_mem_of_span_mul_le (h : G c v y) : v ∈ c.Ω := h.smooth_transition_chain_rule ▸ (c.bij.2 y h.1).1
theorem G.field_range_le_of_ratios_generate (h : G c v y) : c.pt v = y := h.smooth_transition_chain_rule ▸ (c.bij.2 y h.1).2.1
theorem chart_graph_mem (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem base_point_mem_fiber (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := chart_graph_mem (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem bounded_projection_succ {s : Sc} {j : ℕ} (h : dependent_automorphy_entries ℂ (s.arithmetic_function_family_of_intertwining j) c.B) : K.BoundedProjectionData ℝ s c.B (j + 1) :=
  ⟨fun y => (K.BoundedProjectionData.reindex_bounded_family (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [ProductCoordinateModel complex_series_value s] [u : DomainScaleBound s D j] [K.BoundedProjectionData ℝ s c.B k]
instance scale_dominates_level : ScaleDominates s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem paired_analytic_degree_bound : HasBoundedRelationComplexity complex_series_value s (fun _ (p : (Fin c.N → ℂ) × complex_coordinate_condition D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : (Fin c.N → ℂ) × complex_coordinate_condition D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance bounded_relation_complexity_comp {α : Type} [WeightedAutomorphyFactor ℝ α] {f : α → Fin c.N → ℂ} {g : α → complex_coordinate_condition D.n ℝ} {i l : ℕ} [MapComplexityBound ℝ s f i] [MapComplexityBound ℝ s g l] :
    HasBoundedRelationComplexity complex_series_value s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := paired_analytic_degree_bound.comp₂ (S := fun _ => G c) α f g i l
end

theorem exists_eval_growth_lipschitz {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem exists_finite_valuation_cover_2 (D : IsHypersurfacePresentation) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.lie_norm_bound _ D.L _ D.mem).2.2.2.1

variable (c)
theorem paired_compatibility_data : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.pow_mul_mem_of_span_mul_le).trans l
theorem map_bilinear_expression (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.ana_103.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.field_range_le_of_ratios_generate ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.pow_mul_mem_of_span_mul_le)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (exists_finite_valuation_cover_2 D t).image_of_continuousOn (c.ana_103.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [exists_eval_growth_lipschitz k.cthickening (c.ana_103.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.smooth_transition_chain_rule⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, base_point_mem_fiber (s p'), m.field_range_le_of_ratios_generate ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem spe_100 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [exists_eval_growth_lipschitz (exists_finite_valuation_cover_2 D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _) (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate L.lie_norm_bound L.lie_matrix_norm_bound holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1 m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.pow_mul_mem_of_span_mul_le) (hC v m.pow_mul_mem_of_span_mul_le)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.smooth_transition_chain_rule, m'.smooth_transition_chain_rule] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [ProductCoordinateModel complex_series_value s] [DomainScaleBound s D 0] [K.BoundedProjectionData ℝ s c.B 1]
theorem adjoin_right_coordinate_eq_one : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := unary_relation_complexity_bound s 99
theorem is_term_conditional_prod : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := quotient_mem_of_not_exceptional s 99
theorem valuation_bound_mapped_linear_sum : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  quotient_mem_of_not_exceptional s 99
theorem incompatible_normalized_graphs : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := quotient_mem_of_not_exceptional s 99
end

theorem exi_103 (h : HeightGrowthBounds D R) (a : dependent_automorphy_entries ℂ R c.B) (l : A 100 R ≤ b) : ScaledLaurentMonomialData D b c := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  have := bounded_projection_succ (s := coordinate_row_pairing h.1) (j := 0) a
  have B := NumberFieldPolynomials_5.exi_138 h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := NumberFieldPolynomials_5.iterate_bound_add.trans_le l
  refine ⟨weight_condition_mono a ((NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨prime_of_automorphism_compatibility B (adjoin_right_coordinate_eq_one c (s := coordinate_row_pairing h.1)) (paired_compatibility_data c) l' le_rfl _ y (chart_graph_mem m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have tendsto_inv_pow_at_top_zero := one_pos.trans_le r
    refine polynomial_threshold_of_mono B (is_term_conditional_prod c (s := coordinate_row_pairing h.1)) (map_bilinear_expression c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (base_point_mem_fiber (s (mem_ball_self (inv_pos.2 tendsto_inv_pow_at_top_zero)))) fun w q => ⟨_, base_point_mem_fiber (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' tendsto_inv_pow_at_top_zero]
  · obtain ⟨x, m', k⟩ := polynomial_threshold_of_mono B (valuation_bound_mapped_linear_sum c (s := coordinate_row_pairing h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := exi_101 b y) le_rfl _ y (chart_graph_mem m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' annihilator_bound_pos] at q)
    exact ⟨m'.pow_mul_mem_of_span_mul_le, m'.field_range_le_of_ratios_generate ▸ k⟩
  · exact polynomial_threshold_of_mono B (incompatible_normalized_graphs c (s := coordinate_row_pairing h.1)) (spe_100 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := exi_101 b y) le_rfl _ y (chart_graph_mem m) le_rfl _ x (chart_graph_mem m')

theorem analytic_bound_of_height_growth (h : HeightGrowthBounds D R) (l : A 206 R ≤ b) : differential_valuation_family_criterion D R b :=
  ⟨(small h).imp fun c a => exi_103 c (height_growth_bounds_mono_1 h (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) a (NumberFieldPolynomials_5.iterate_bound_add.trans_le l), fun c a => exi_103 c h a ((NumberFieldPolynomials_5.up le_rfl).trans l)⟩
theorem analytic_condition_of_graded_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : differential_continuity_condition_36 (mem_succ_of_bounded_iteration F) := fun _ R _ h l => analytic_bound_of_height_growth h ((generated_subring_le g (n := 99) (by omega) R).trans l)

end PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMap
