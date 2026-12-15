import P.MemPlaceIdealIff_M15591
import P.MatrixBoundsOfEntrywiseApprox_M87772
import P.EquivariantAnalyticMap_M58527
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)

section
variable (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (GermExpressionBound G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} (hc : InvariantPrincipalOpenData h S Γ)
include h_le_2310 hc
theorem analytic_at_rational_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : GermExpressionBound G} (hγ : γ ∈ Γ) {σ : E → EquivariantFiltrationFamily G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => exists_rational_matrix_polynomials γ (σ y)) x :=
  (((h_le_2310 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem rational_matrix_action_mul (γ : GermExpressionBound G) {δ : GermExpressionBound G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : EquivariantFiltrationFamily G e} (hq : (w, q) ∈ S) :
    exists_rational_matrix_polynomials (γ * δ) q = exists_rational_matrix_polynomials γ (exists_rational_matrix_polynomials δ q) := by
  rw [exists_rational_matrix_polynomials, exists_rational_matrix_polynomials, exists_rational_matrix_polynomials, (((h_le_2310 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem identity_acts_trivially (q : EquivariantFiltrationFamily G e) : exists_rational_matrix_polynomials 1 q = q := by rw [exists_rational_matrix_polynomials, (h_le_2310 G q.1).1]
theorem inverse_matrix_substitution {δ : GermExpressionBound G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : EquivariantFiltrationFamily G e} (hq : (w, q) ∈ S) : exists_rational_matrix_polynomials δ⁻¹ (exists_rational_matrix_polynomials δ q) = q := by
  rw [← rational_matrix_action_mul h_le_2310 hc _ hδ hq, inv_mul_cancel, identity_acts_trivially h_le_2310]
theorem local_analytic_section_exists {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => exists_rational_matrix_polynomials γ (σ x), fun x hx => analytic_at_rational_comp h_le_2310 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.der_100 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem invariant_eval_comparison (polynomial_condition_after_extension : holds_for_admissible_forms.analytic_continuity_condition_33) (h_loc_11518 : joined_in_transfer_between_directions) (h_loc_10801 : polynomial_nonvanishing_locus_properties) (h_loc_6638 : continuous_section_eventually_joined) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → hol_101 h b o) (ho : eval o D ≠ 0) (q q' : EquivariantFiltrationFamily G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q') := by
  have commuting_span_involution_bound : weighted_degree_sequence_condition.IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := commuting_span_involution_bound.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → EquivariantFiltrationFamily G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := local_analytic_section_exists h_le_2310 hc (commuting_span_involution_bound.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let AttainedValuationBound : conjugate_point_condition G d e → EquivariantFiltrationFamily G e → Prop := fun p bracket_quadratic_form_le =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (exists_invariant_of_bounded_degree S b (p'.1 - b) Set.univ) (1, p'.2) (0, bracket_quadratic_form_le)
  have A1 : ∀ p ∈ S, ∃ bracket_quadratic_form_le, AttainedValuationBound p bracket_quadratic_form_le := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨bracket_quadratic_form_le, abv_100⟩ := h_loc_6638 d _ h S b p.1 r σ commuting_span_involution_bound hb hr h1 h2
    refine ⟨bracket_quadratic_form_le, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually abv_100] with p' a1 a2
    rwa [a1] at a2
  have root_pairing_trichotomy_2 : ∀ p ∈ S, ∀ bracket_quadratic_form_le definable_formula_exists_arrays, AttainedValuationBound p bracket_quadratic_form_le → AttainedValuationBound p definable_formula_exists_arrays → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, bracket_quadratic_form_le) (0, definable_formula_exists_arrays) := by
    intro p hp bracket_quadratic_form_le definable_formula_exists_arrays a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_loc_10801 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_loc_11518 d _ h D S b bracket_quadratic_form_le definable_formula_exists_arrays commuting_span_involution_bound hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have derivative_independence : ∀ q, (b, q) ∈ S → AttainedValuationBound (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : ima_100, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ bracket_quadratic_form_le definable_formula_exists_arrays, AttainedValuationBound p bracket_quadratic_form_le → AttainedValuationBound p' definable_formula_exists_arrays → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, bracket_quadratic_form_le) (0, definable_formula_exists_arrays))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 bracket_quadratic_form_le definable_formula_exists_arrays a1 a2 => ?_) (fun x y _ _ h1 bracket_quadratic_form_le definable_formula_exists_arrays a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (derivative_independence q hq) (derivative_independence q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy bracket_quadratic_form_le definable_formula_exists_arrays a1 a2
    exact (root_pairing_trichotomy_2 x hx _ _ a1 h0).trans (root_pairing_trichotomy_2 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem exists_independent_spanning_family_1 (polynomial_differentiation : symmetric_comparison_on_ball) {f : invariant_forms_submodule G → invariant_forms_submodule G'} {π : Γ →* GermExpressionBound G'} {R : ℝ} (hf : EquivariantAnalyticMap S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : invariant_forms_submodule G' → invariant_forms_submodule G''), AnalyticOnNhd ℂ F (weight_submonoid G') →
        Set.MapsTo F (weight_submonoid G') (weight_submonoid G'') → Eqv 3 (sym (F (f (exists_rational_matrix_polynomials γ q').1))) (sym (F (f (exists_rational_matrix_polynomials γ q).1))) := by
  obtain ⟨r, hr, H⟩ := local_analytic_section_exists h_le_2310 hc hb
  have m1 := min_le_left r 1
  have dot_product_singleton_words := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, combine_arithmetic_bounds, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have hlo_200 : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hlo_200 t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, combine_arithmetic_bounds b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => exists_rational_matrix_polynomials γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    analytic_at_rational_comp h_le_2310 hc hγ (h1 t ht) (combine_arithmetic_bounds _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (exists_rational_matrix_polynomials γ (σ (b + t • (w - b)))).1 ∈ weight_submonoid G' := fun t ht =>
    hf.mem (b + t • (w - b), exists_rational_matrix_polynomials γ (σ (b + t • (w - b)))) (hc.der_100 γ hγ _ (combine_arithmetic_bounds _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [hlo_200 t ht]))
  have h_loc_2816 : HasComplexityBound.projective_chart_valuation_estimate ⟨0, 2, fun t => F (f (exists_rational_matrix_polynomials γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.ana_103.comp (analytic_on_nhd_fst h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := polynomial_differentiation G'' _ h_loc_2816 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem equivariant_filtration_transform (uniq : analytic_continuity_condition_5) (lift : normalized_weight_valuation_condition) (b o : d → ℂ) (hP : (homogeneous_pullback_vanishing h b o).Finite) (hn : (homogeneous_pullback_vanishing h b o).Nonempty) :
    ∃ σ : ℂ × EquivariantFiltrationFamily G e → ℂ → EquivariantFiltrationFamily G e, let P := homogeneous_pullback_vanishing h b o
    let r : ℂ × EquivariantFiltrationFamily G e → ℂ × EquivariantFiltrationFamily G e → Prop := fun p q => complex_pair_condition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, exists_rational_matrix_polynomials γ p.2) (q.1, exists_rational_matrix_polynomials γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, exists_rational_matrix_polynomials γ p.2)) (fun t => exists_rational_matrix_polynomials γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (exists_invariant_of_bounded_degree S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ exists_invariant_of_bounded_degree S b o A ∧ y ∈ exists_invariant_of_bounded_degree S b o A) p q := by
  have hnot : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, p.1 ∉ homogeneous_pullback_vanishing h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, 0 < infDist p.1 (homogeneous_pullback_vanishing h b o) := fun p hp => inf_dist_pos_of_not_mem_finite hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∃ β : ℂ → EquivariantFiltrationFamily G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (homogeneous_pullback_vanishing h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (homogeneous_pullback_vanishing h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have aeval_eq_zero_iff_of_prime_relation : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q → q ∈ exists_invariant_of_bounded_degree S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_place_ideal_iff hP hn)⟩
  have agree : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aeval_eq_zero_iff_of_prime_relation p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_place_ideal_iff hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have auxiliary_polynomial_substitution_1 : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_place_ideal_iff hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ γ ∈ Γ, (p.1, exists_rational_matrix_polynomials γ p.2) ∈ exists_invariant_of_bounded_degree S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.der_100 γ hγ _ hp.2⟩
  have inv : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, exists_rational_matrix_polynomials γ p.2)) (fun t => exists_rational_matrix_polynomials γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (analytic_at_rational_comp h_le_2310 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.der_100 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (exists_rational_matrix_polynomials γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨complex_pair_of_dist_le hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨auxiliary_polynomial_substitution_1 p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_place_ideal_iff hP hn)).trans (congrArg (exists_rational_matrix_polynomials γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, commute_adjoin_of_commute_pow⟩
  have hu : ∀ t, c t ∈ exists_invariant_of_bounded_degree S b o Set.univ := fun t => ⟨trivial, (commute_adjoin_of_commute_pow t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : ima_100 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ exists_invariant_of_bounded_degree S b o A ∧ y ∈ exists_invariant_of_bounded_degree S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have curve_point_vanishing_of_fiber_hypotheses : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    curve_point_vanishing_of_fiber_hypotheses.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t evr_100 blm_100 def_100
  have pri_108 := complex_pair_of_dist_le hP hn (hnot _ (hu s)) evr_100.le
  have hr : r (c s) (c t) :=
    ⟨pri_108, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (pri_108.mem_place_ideal_iff hP hn), def_100⟩ ⟨(hu t).2, blm_100⟩ rfl)⟩
  exact ⟨.single ⟨hr, commute_adjoin_of_commute_pow s, commute_adjoin_of_commute_pow t⟩, .single ⟨auxiliary_polynomial_substitution_1 _ (hu s) _ hr, commute_adjoin_of_commute_pow t, commute_adjoin_of_commute_pow s⟩⟩

@[reducible] def invariant_mul_action (b o : d → ℂ) : MulAction Γ (exists_invariant_of_bounded_degree S b o Set.univ) where
  smul γ x := ⟨(x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2), trivial, hc.der_100 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, exists_rational_matrix_polynomials 1 x.1.2) = x.1 by rw [identity_acts_trivially h_le_2310])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, exists_rational_matrix_polynomials (γ.1 * δ.1) x.1.2) = (x.1.1, exists_rational_matrix_polynomials γ.1 (exists_rational_matrix_polynomials δ.1 x.1.2)) by
    rw [rational_matrix_action_mul h_le_2310 hc _ δ.2 x.2.2])
end

include h_le_2310 in
theorem valuation_criterion_of_auxiliary_hypotheses (analytic_condition_after_extension : holds_for_admissible_forms.analytic_extension_condition_41) (uniq : analytic_continuity_condition_5) {h : MvPolynomial (Option d) ℂ} {S : Set (conjugate_point_condition G (Option d) e)}
    (hc : InvariantPrincipalOpenData h S Γ) {X r : ℝ} {y : d → ℂ} (hO : bounded_orbit_condition X S Γ) (eva_108 : ∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) h ≠ 0) :
    (∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings r y u, q) ∈ S → ∃ β, PolynomialIdentityWitness S r y β ∧ β u = q) ∧
    ∀ β, PolynomialIdentityWitness S r y β → (∀ β', PolynomialIdentityWitness S r y β' → ∀ γ ∈ Γ, β' I = exists_rational_matrix_polynomials γ (β I) → ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials T (β u) := by
  classical
  have hact : ∀ β, PolynomialIdentityWitness S r y β → ∀ γ ∈ Γ, PolynomialIdentityWitness S r y fun u => exists_rational_matrix_polynomials γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => analytic_at_rational_comp h_le_2310 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.der_100 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', PolynomialIdentityWitness S r y β → PolynomialIdentityWitness S r y β' → ∀ u ∈ matrix_point_compatibility, β u = β' u → Set.EqOn β β' matrix_point_compatibility :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ matrix_point_compatibility (difference_eq_sum_self_pairings r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_pairing_difference r y matrix_point_compatibility).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I identity_mem_compatible e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_condition_after_extension G _ e h S Γ hc _ (analytic_on_pairing_difference r y matrix_point_compatibility) eva_108 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, szp_100⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, exists_rational_matrix_polynomials γ (β (I + j)) ∈ T := fun j =>
    szp_100 _ (by rw [← pairing_difference_add_nat r y I j]; exact hβ.2 _ (add_nat_mem _ identity_mem_compatible j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, exists_rational_matrix_polynomials (γ j) (β (I + j)) = exists_rational_matrix_polynomials (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_nat_mem u hu m,
      fun u hu => by rw [← pairing_difference_add_nat r y u m]; exact hβ.2 _ (add_nat_mem u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_nat_mem _ identity_mem_compatible j) ?_
    rw [rational_matrix_action_mul h_le_2310 hc _ (hγ _) (hβ.2 _ (add_nat_mem _ identity_mem_compatible j)), e0, inverse_matrix_substitution h_le_2310 hc (hγ _) (hβ.2 _ (add_nat_mem _ identity_mem_compatible _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → exists_rational_matrix_polynomials (γ j) (β (I + j)) = exists_rational_matrix_polynomials (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => exists_rational_matrix_polynomials (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem exists_uniform_analytic_constant (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (polynomial_condition_after_extension : holds_for_admissible_forms.analytic_continuity_condition_33) (uniq : analytic_continuity_condition_5) (uniform_points_of_dehomogenization_2 : normalized_weight_valuation_condition) (move : valuation_subring_extension_condition) (two : filtration_integrability_condition_1) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (ch : analytic_matrix_condition_17) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (conjugate_point_condition G d e)) (Γ : Subgroup (GermExpressionBound G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : invariant_forms_submodule G → invariant_forms_submodule G') (π : Γ →* GermExpressionBound G'),
    InvariantPrincipalOpenData h S Γ → EquivariantAnalyticMap S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (homogeneous_pullback_vanishing h b o).Finite → (homogeneous_pullback_vanishing h b o).Nonempty →
    complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → EquivariantFiltrationFamily G e) (a : HasComplexityBound G') (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_loc_24771 hρ h_mem_439 ⟨q₀, hq₀⟩ hj => ?_⟩
  have commuting_span_involution_bound : weighted_degree_sequence_condition.IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := equivariant_filtration_transform h_le_2310 hc uniq uniform_points_of_dehomogenization_2 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ exists_invariant_of_bounded_degree S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [exists_invariant_of_bounded_degree]
  let act := invariant_mul_action h_le_2310 hc b o
  let el : exists_invariant_of_bounded_degree S b o Set.univ → HasComplexityBound G' := fun p => ⟨p.1.1, infDist p.1.1 (homogeneous_pullback_vanishing h b o), fun t => f (σ p.1 t).1⟩
  let r : exists_invariant_of_bounded_degree S b o Set.univ → exists_invariant_of_bounded_degree S b o Set.univ → Prop := fun p q =>
    complex_pair_condition (homogeneous_pullback_vanishing h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : exists_invariant_of_bounded_degree S b o Set.univ) s, ArithmeticHypotheses (complex_pair_condition (homogeneous_pullback_vanishing h b o)) k x.1.1 s →
      ∃ y : exists_invariant_of_bounded_degree S b o Set.univ, y.1.1 = s ∧ ArithmeticHypotheses r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, arithmetic_zero_iff_eq.1 hs, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_place_ideal_iff hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, pol_110, -, combined_bound_eq⟩ := h_mem_439 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (exists_invariant_of_bounded_degree S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) pol_110, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : exists_invariant_of_bounded_degree S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := cont_diff_at_smul_fderiv_apply Γ (exists_invariant_of_bounded_degree S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_loc_24771 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' commuting_span_involution_bound hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := combined_bound_eq q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have le_one_sub_inv_mul : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨extend_with_witnesses, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (homogeneous_pullback_vanishing h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have is_compatible_lie_extension : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (homogeneous_pullback_vanishing h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).projective_chart_valuation_estimate := fun x hx =>
    ⟨inf_dist_pos_of_not_mem_finite hP hn (H1 _ x.2).1.1.1, hf.ana_103.comp (analytic_on_nhd_fst (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, ArithmeticHypotheses r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ ArithmeticHypotheses SplitLieQuotient k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← arithmetic_zero_iff_eq.1 hy]; exact ⟨by simpa using is_compatible_lie_extension, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := chain_succ_iff.1 hy
      obtain ⟨a3, le_one_sub_inv_mul⟩ := ih (by omega) x a1
      have iterate_two_pow_le_ack := (lipschitz_infDist_pt (homogeneous_pullback_vanishing h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at iterate_two_pow_le_ack
      have iterate_ack_le_higher_ack : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have evr_100 := a2.1.2.2
        have blm_100 := min_le_left (infDist x.1.1 (homogeneous_pullback_vanishing h b o)) (infDist y.1.1 (homogeneous_pullback_vanishing h b o))
        have def_100 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at def_100
        have par_102 : 0 ≤ infDist x.1.1 (homogeneous_pullback_vanishing h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 iterate_two_pow_le_ack).1, norm_nonneg x.1.1]
      exact ⟨iterate_ack_le_higher_ack, chain_succ_iff.2 ⟨_, le_one_sub_inv_mul, ok x (a3.trans (up k (by omega))), ok y (iterate_ack_le_higher_ack.trans (up _ hk)), a2.1.2.2, iterate_two_pow_le_ack,
        fun t ht => congrArg (fun q : EquivariantFiltrationFamily G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, ArithmeticHypotheses r K f₀ (γ • x) → ArithmeticHypotheses SplitLieQuotient (K + 1) (el f₀) ((el x).map (act_on_analytic_coordinates (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine chain_succ_iff.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.modular_action_equivariance γ _ ((H1 _ x.2).2.1 t ht)
    have le_one_sub_inv_mul : σ (x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2) t = exists_rational_matrix_polynomials γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2) t).1 = act_on_analytic_coordinates (π γ) (f (σ x.1 t).1)
    rw [le_one_sub_inv_mul]
    exact a3
  have exists_symplectic_action_with_shift : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := is_compatible_lie_extension.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ exists_symplectic_action_with_shift, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ exists_symplectic_action_with_shift t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (extend_with_witnesses.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : EquivariantFiltrationFamily G e => act_on_analytic_coordinates (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth
