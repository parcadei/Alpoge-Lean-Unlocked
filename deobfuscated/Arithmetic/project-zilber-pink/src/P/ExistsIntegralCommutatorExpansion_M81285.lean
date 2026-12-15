import P.InvariantSiegelFamily_M34855
import P.ArithmeticAction_M04540
import P.IsConnectedComplexPolynomialNonzeroLoc_M53707
import P.ExistsContinuousPolynomialLift_M05415
import P.ContinuousDifferentialConditionHolds_M74008
import P.ExistsGeometricBoundOfGenerators_M87504
import P.MemPlaceIdealIff_M15591
import P.MatrixBoundsOfEntrywiseApprox_M87772

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 ima_100 IterateGrowthBounds wronskian_bounds_of_group_data complex_pair_condition arithmetic_zero_iff_eq chain_succ_iff inf_dist_pos_of_not_mem_finite complex_pair_of_dist_le analytic_on_pairing_difference pairing_difference_add_nat add_nat_mem identity_mem_compatible)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)

def conjugate_set_condition_1 {g : TranslatedThresholdFamily} {d e : Type} (S : Set (conjugate_point_condition g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem analytic_condition_of_invariant_open {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)}
    (hc : InvariantPrincipalOpenData h S Γ) : conjugate_set_condition_1 S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem polynomial_condition_after_extension : holds_after_finite_extension.analytic_continuity_condition_33 := holds_after_finite_extension.H.analytic_domain_condition_holds holds_after_finite_extension.analytic_criterion
theorem analytic_condition_after_extension : holds_after_finite_extension.analytic_extension_condition_41 := holds_after_finite_extension.H.analytic_family_continuity_1 holds_after_finite_extension.analytic_criterion polynomial_condition_after_extension
theorem analytic_on_nhd_coordinate_action {g : TranslatedThresholdFamily} (γ : GermExpressionBound g) : AnalyticOnNhd ℂ (act_on_analytic_coordinates γ) g.X := fun v h => ((holds_after_finite_extension.analytic_criterion g v).2 γ h).1
theorem act_mem_domain {g : TranslatedThresholdFamily} (γ : GermExpressionBound g) {v : invariant_forms_submodule g} (h : v ∈ g.X) : act_on_analytic_coordinates γ v ∈ g.X := (((holds_after_finite_extension.analytic_criterion g v).2 γ h).2.2.2 1).1
theorem mul_act_coordinates {g : TranslatedThresholdFamily} (γ δ : GermExpressionBound g) {v : invariant_forms_submodule g} (h : v ∈ g.X) : act_on_analytic_coordinates (γ * δ) v = act_on_analytic_coordinates γ (act_on_analytic_coordinates δ v) :=
  (((holds_after_finite_extension.analytic_criterion g v).2 δ h).2.2.2 γ).2
theorem one_act_coordinates {g : TranslatedThresholdFamily} (v : invariant_forms_submodule g) : act_on_analytic_coordinates 1 v = v := (holds_after_finite_extension.analytic_criterion g v).1
def analytic_continuity_condition_5 : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → EquivariantFiltrationFamily g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def normalized_weight_valuation_condition : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def linear_map_analytic_condition : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → hol_101 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')
def joined_points_relation_chain : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → (homogeneous_pullback_vanishing h b o).Finite → (homogeneous_pullback_vanishing h b o).Nonempty →
  ∃ σ : ℂ × EquivariantFiltrationFamily g e → ℂ → EquivariantFiltrationFamily g e, let P := homogeneous_pullback_vanishing h b o
    let el : ℂ × EquivariantFiltrationFamily g e → HasComplexityBound g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × EquivariantFiltrationFamily g e → ℂ × EquivariantFiltrationFamily g e → Prop := fun p q => complex_pair_condition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ SplitLieQuotient (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, exists_rational_matrix_polynomials γ p.2) (q.1, exists_rational_matrix_polynomials γ q.2)) ∧
      ∀ γ ∈ Γ, SplitLieQuotient (el (p.1, exists_rational_matrix_polynomials γ p.2)) ((el p).aeval_preserves_congruence γ)) ∧
    ∀ A p q, JoinedIn (exists_invariant_of_bounded_degree S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ exists_invariant_of_bounded_degree S b o A ∧ y ∈ exists_invariant_of_bounded_degree S b o A) p q
def uniform_orbit_representative_condition : Prop := ∃ C : ℕ, ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ) (ρ Y : ℝ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → (homogeneous_pullback_vanishing h b o).Finite →
  (homogeneous_pullback_vanishing h b o).Nonempty → complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : HasComplexityBound g) (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.aeval_preserves_congruence γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates γ q.1

theorem lift_unique_of_jacobian : analytic_continuity_condition_5 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : normalized_weight_valuation_condition := by
  intro g d e _ _ h S Γ hc c R f hR hf eva_108 q hq
  have hI : ∀ u ∈ matrix_point_compatibility, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ matrix_point_compatibility, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have hlo_118 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ matrix_point_compatibility := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have h_mem_563 : I ∈ matrix_point_compatibility := by show 0 < I.im; simp
  obtain ⟨β, hβ, h_ne_zero_1056, h_loc_5999⟩ := analytic_condition_after_extension g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => eva_108 _ (hφ u hu)) I h_mem_563 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [hlo_118] using h_ne_zero_1056,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := h_loc_5999 _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem analytic_at_weighted_composite {g : TranslatedThresholdFamily} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : GermExpressionBound g)
    {σ : E → EquivariantFiltrationFamily g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => exists_rational_matrix_polynomials γ (σ y)) x :=
  ((analytic_on_nhd_coordinate_action γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem principal_open_analytic_bound {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} (hc : InvariantPrincipalOpenData h S Γ) (hH : conjugate_set_condition_1 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => exists_rational_matrix_polynomials γ (σ x), fun x hx => analytic_at_weighted_composite γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.der_100 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : SiegelGeometry.weighted_degree_sequence_condition.valuation_subring_extension_condition := SiegelGeometry.weighted_degree_sequence_condition.analytic_continuity_hypothesis_holds_1 SiegelGeometry.weighted_degree_sequence_condition.residue_subgroup_theorem SiegelGeometry.weighted_degree_sequence_condition.analytic_polynomial_condition_holds_1

theorem homogeneous_frobenius_lift : linear_map_analytic_condition := by
  have h_loc_11518 := SiegelGeometry.weighted_degree_sequence_condition.analytic_regularity_condition_holds_1 SiegelGeometry.holds_for_admissible_forms.is_connected_complex_polynomial_nonzero_locus SiegelGeometry.weighted_degree_sequence_condition.differential_continuity_condition_holds_1 SiegelGeometry.weighted_degree_sequence_condition.continuous_differential_condition_holds_1 move
  have h_loc_10801 := SiegelGeometry.weighted_degree_sequence_condition.polynomial_continuity_condition_holds
  have h_loc_6638 := SiegelGeometry.weighted_degree_sequence_condition.analytic_continuation_property_1 SiegelGeometry.weighted_degree_sequence_condition.residue_subgroup_theorem SiegelGeometry.weighted_degree_sequence_condition.differential_continuity_condition_holds_1
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have commuting_span_involution_bound : IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := commuting_span_involution_bound.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := principal_open_analytic_bound hc hH (commuting_span_involution_bound.1 p hp)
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
  let AttainedValuationBound : conjugate_point_condition g d e → EquivariantFiltrationFamily g e → Prop := fun p bracket_quadratic_form_le =>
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

theorem polynomial_continuation_holds : joined_points_relation_chain := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, p.1 ∉ homogeneous_pullback_vanishing h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, 0 < infDist p.1 (homogeneous_pullback_vanishing h b o) := fun p hp => inf_dist_pos_of_not_mem_finite hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∃ β : ℂ → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (homogeneous_pullback_vanishing h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (homogeneous_pullback_vanishing h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have aeval_eq_zero_iff_of_prime_relation : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q → q ∈ exists_invariant_of_bounded_degree S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_place_ideal_iff hP hn)⟩
  have agree : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aeval_eq_zero_iff_of_prime_relation p hp q hr
    lift_unique_of_jacobian g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_place_ideal_iff hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have auxiliary_polynomial_substitution_1 : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_place_ideal_iff hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ γ ∈ Γ, (p.1, exists_rational_matrix_polynomials γ p.2) ∈ exists_invariant_of_bounded_degree S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.der_100 γ hγ _ hp.2⟩
  have ana_103 : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ γ : GermExpressionBound g,
      AnalyticOnNhd ℂ (fun t => exists_rational_matrix_polynomials γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analytic_at_weighted_composite γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, exists_rational_matrix_polynomials γ p.2)) (fun t => exists_rational_matrix_polynomials γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    lift_unique_of_jacobian g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (ana_103 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.der_100 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (exists_rational_matrix_polynomials γ) (h2 p hp).symm))
  have ok : ∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, (el p).projective_chart_valuation_estimate := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨complex_pair_of_dist_le hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨auxiliary_polynomial_substitution_1 p hp q hr,
    ⟨ok p hp, ok q (aeval_eq_zero_iff_of_prime_relation p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_place_ideal_iff hP hn)).trans (congrArg (exists_rational_matrix_polynomials γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (ana_103 p hp γ t ht),
      fun t ht => hH _ (hc.der_100 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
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

theorem rational_matrix_action_one {g : TranslatedThresholdFamily} {e : Type} {q : EquivariantFiltrationFamily g e} : exists_rational_matrix_polynomials 1 q = q := by
  rw [exists_rational_matrix_polynomials, one_act_coordinates]
theorem rational_matrix_action_mul_1 {g : TranslatedThresholdFamily} {e : Type} {q : EquivariantFiltrationFamily g e} (hq : q.1 ∈ g.X) (γ δ : GermExpressionBound g) :
    exists_rational_matrix_polynomials (γ * δ) q = exists_rational_matrix_polynomials γ (exists_rational_matrix_polynomials δ q) := by
  rw [exists_rational_matrix_polynomials, exists_rational_matrix_polynomials, exists_rational_matrix_polynomials, mul_act_coordinates γ δ hq]

@[reducible] def principal_open_action {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} (hc : InvariantPrincipalOpenData h S Γ) (hH : conjugate_set_condition_1 S) (b o : d → ℂ) :
    MulAction Γ (exists_invariant_of_bounded_degree S b o Set.univ) where
  smul γ x := ⟨(x.1.1, exists_rational_matrix_polynomials γ.1 x.1.2), trivial, hc.der_100 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, exists_rational_matrix_polynomials 1 x.1.2) = x.1 by rw [rational_matrix_action_one])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, exists_rational_matrix_polynomials (γ.1 * δ.1) x.1.2) = (x.1.1, exists_rational_matrix_polynomials γ.1 (exists_rational_matrix_polynomials δ.1 x.1.2)) by
    rw [rational_matrix_action_mul_1 (q := x.1.2) (hH _ x.2.2)])

theorem adic_lifting_of_orthogonality : uniform_orbit_representative_condition := by
  classical
  obtain ⟨C, two⟩ := SiegelGeometry.weighted_degree_sequence_condition.analytic_continuity_condition_holds_9 SiegelGeometry.weighted_degree_sequence_condition.analytic_induction_bound SiegelGeometry.weighted_degree_sequence_condition.logarithmic_polynomial_estimate
  have cont_diff_at_smul_fderiv_apply := SiegelGeometry.weighted_degree_sequence_condition.arithmetic_estimate_of_core_hypotheses SiegelGeometry.weighted_degree_sequence_condition.analytic_induction_bound
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_loc_24771 hρ h_mem_439 ⟨q₀, hq₀⟩ hj => ?_⟩
  have commuting_span_involution_bound : IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := polynomial_continuation_holds g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ exists_invariant_of_bounded_degree S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [exists_invariant_of_bounded_degree]
  let act := principal_open_action hc hH b o
  let el : exists_invariant_of_bounded_degree S b o Set.univ → HasComplexityBound g := fun p => ⟨p.1.1, infDist p.1.1 (homogeneous_pullback_vanishing h b o), fun t => (σ p.1 t).1⟩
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
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨extend_with_witnesses, G2⟩ := key
  have adj : ∀ x y, r x y → SplitLieQuotient (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, ArithmeticHypotheses r k f₀ (γ • x) → ArithmeticHypotheses SplitLieQuotient (k + 1) (el f₀) ((el x).aeval_preserves_congruence γ.1) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (extend_with_witnesses.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : EquivariantFiltrationFamily g e => act_on_analytic_coordinates γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem polynomial_identity_holds_1 : bounded_orbit_chart_condition := adic_lifting_of_orthogonality.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight =>
  H g d e h S Γ b o ρ Y hc (analytic_condition_of_invariant_open hc) a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight (homogeneous_frobenius_lift g d e h Δ S Γ b o hc (analytic_condition_of_invariant_open hc) hS h1 h2)

variable {g : TranslatedThresholdFamily}
theorem action_mul_apply_of_mem_weight_submonoid {e : Type} (γ δ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) (hq : q.1 ∈ g.X) : exists_rational_matrix_polynomials (γ * δ) q = exists_rational_matrix_polynomials γ (exists_rational_matrix_polynomials δ q) := rational_matrix_action_mul_1 hq γ δ
theorem inverse_matrix_transform_cancel {e : Type} (γ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) (hq : q.1 ∈ g.X) : exists_rational_matrix_polynomials γ⁻¹ (exists_rational_matrix_polynomials γ q) = q := by
  rw [← action_mul_apply_of_mem_weight_submonoid _ _ _ hq, inv_mul_cancel, rational_matrix_action_one]
theorem analytic_on_nhd_fst {e : Type} [Fintype e] {β : ℂ → EquivariantFiltrationFamily g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem exists_integral_commutator_expansion : minor_function_space := by
  classical
  intro g d e _ _ h S Γ X r y hS hO eva_108
  have hH := analytic_condition_of_invariant_open hS
  have hact : ∀ β, PolynomialIdentityWitness S r y β → ∀ γ ∈ Γ, PolynomialIdentityWitness S r y fun u => exists_rational_matrix_polynomials γ (β u) := fun β hβ γ hγ =>
    ⟨((analytic_on_nhd_coordinate_action γ).comp (analytic_on_nhd_fst hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.der_100 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', PolynomialIdentityWitness S r y β → PolynomialIdentityWitness S r y β' → ∀ u ∈ matrix_point_compatibility, β u = β' u → Set.EqOn β β' matrix_point_compatibility :=
    fun β β' h1 h2 => lift_unique_of_jacobian g _ e h S Γ hS ℂ matrix_point_compatibility (difference_eq_sum_self_pairings r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_pairing_difference r y matrix_point_compatibility).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I identity_mem_compatible e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_condition_after_extension g _ e h S Γ hS _ (analytic_on_pairing_difference r y matrix_point_compatibility) eva_108 u hu q hq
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
    rw [action_mul_apply_of_mem_weight_submonoid _ _ _ (hH _ (hβ.2 _ (add_nat_mem _ identity_mem_compatible j))), e0, inverse_matrix_transform_cancel _ _ (hH _ (hβ.2 _ (add_nat_mem _ identity_mem_compatible _))),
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

end finite_scale_index.lie_matrix_subgroup.Int_100
