import P.AnalyticLocalSection_M20876
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.H
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric

variable {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)}
  {Γ : Subgroup (GermExpressionBound g)}

omit [Fintype d] in
theorem analytic_at_weighted_composite (j : analytic_coordinate_action_laws) (γ : GermExpressionBound g) {q : EquivariantFiltrationFamily g e} (hq : projective_chart_valuation_estimate γ q.1) :
    AnalyticAt ℂ (exists_rational_matrix_polynomials (e := e) γ) q :=
  (AnalyticAt.comp (f := fun q : EquivariantFiltrationFamily g e => q.1) ((j g q.1).2 γ hq).1 analyticAt_fst).prod analyticAt_snd

omit [Fintype d] [Fintype e] in
theorem rational_matrix_action_mul_1 (j : analytic_coordinate_action_laws) (γ' γ : GermExpressionBound g) {q : EquivariantFiltrationFamily g e} (hq : projective_chart_valuation_estimate γ q.1) :
    exists_rational_matrix_polynomials (γ' * γ) q = exists_rational_matrix_polynomials γ' (exists_rational_matrix_polynomials γ q) := Prod.ext (((j g q.1).2 γ hq).2.2.2 γ').2 rfl

omit [Fintype d] [Fintype e] in
theorem rational_matrix_action_one (j : analytic_coordinate_action_laws) (q : EquivariantFiltrationFamily g e) : exists_rational_matrix_polynomials 1 q = q := Prod.ext (j g q.1).1 rfl

def FilteredRationalSection (S : Set (conjugate_point_condition g d e)) (D : Set (d → ℂ)) (σ : (d → ℂ) → EquivariantFiltrationFamily g e) : Prop :=
  AnalyticOnNhd ℂ σ D ∧ ∀ w ∈ D, (w, σ w) ∈ S

theorem FilteredRationalSection.arithmeticAction_1 (j : analytic_coordinate_action_laws) (hc : InvariantPrincipalOpenData h S Γ) {D : Set (d → ℂ)} {σ : (d → ℂ) → EquivariantFiltrationFamily g e} (hσ : FilteredRationalSection S D σ)
    {γ : GermExpressionBound g} (hγ : γ ∈ Γ) : FilteredRationalSection S D fun w => exists_rational_matrix_polynomials γ (σ w) :=
  ⟨fun w hw => AnalyticAt.comp (f := σ) (analytic_at_weighted_composite j γ ((hc.mem _ (hσ.2 w hw)).2 γ hγ)) (hσ.1 w hw),
    fun w hw => hc.der_100 γ hγ _ (hσ.2 w hw)⟩

theorem exists_derivations_and_nonzero_family (j : analytic_coordinate_action_laws) (hc : InvariantPrincipalOpenData h S Γ) {wei_121 : d → ℂ} (h0 : MvPolynomial.eval wei_121 h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball wei_121 r → ∃ σ, FilteredRationalSection S (ball wei_121 r) σ ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, hB, hp⟩ := hc.loc wei_121 h0
  refine ⟨r, hr, fun p hS hb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, h1⟩ := hp p hS hb
  exact ⟨_, FilteredRationalSection.arithmeticAction_1 j hc (hB σ hσ) hγ, h1.symm⟩

theorem lattice_product_comparison (hc : InvariantPrincipalOpenData h S Γ) {w : d → ℂ} {σ : (d → ℂ) → EquivariantFiltrationFamily g e} (hσ : ContinuousAt σ w)
    (hS : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S) : ∀ᶠ p in 𝓝 (w, σ w), p ∈ S → σ p.1 = p.2 := by
  obtain ⟨W, hW, hi⟩ := hc.inj _ hS.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S ∩ W :=
    hS.and ((continuousAt_id.prodMk hσ).eventually (p := fun p => p ∈ W) hW)
  have h2 : Tendsto (fun p : conjugate_point_condition g d e => p.1) (𝓝 (w, σ w)) (𝓝 w) := continuousAt_fst
  filter_upwards [hW, h2.eventually h1] with p hp hp' hpS
  exact congrArg Prod.snd (hi hp' ⟨hpS, hp⟩ rfl)

theorem FilteredRationalSection.lattice_product_comparison (hc : InvariantPrincipalOpenData h S Γ) {D : Set (d → ℂ)} (hD : IsOpen D) {σ : (d → ℂ) → EquivariantFiltrationFamily g e} (hσ : FilteredRationalSection S D σ)
    {p : conjugate_point_condition g d e} (hw : p.1 ∈ D) (hp : σ p.1 = p.2) : ∀ᶠ q in 𝓝 p, q ∈ S → q.1 ∈ D ∧ σ q.1 = q.2 := by
  have h1 := H.lattice_product_comparison hc (hσ.1 _ hw).continuousAt (Filter.mem_of_superset (hD.mem_nhds hw) hσ.2)
  rw [hp] at h1
  filter_upwards [h1, (hD.preimage continuous_fst).mem_nhds hw] with q h2 h3 h4
  exact ⟨h3, h2 h4⟩

theorem FilteredRationalSection.lift_unique_of_jacobian (hc : InvariantPrincipalOpenData h S Γ) {wei_121 : d → ℂ} {r : ℝ} {σ σ' : (d → ℂ) → EquivariantFiltrationFamily g e} (hσ : FilteredRationalSection S (ball wei_121 r) σ)
    (hσ' : FilteredRationalSection S (ball wei_121 r) σ') {w : d → ℂ} (hw : w ∈ ball wei_121 r) (he : σ w = σ' w) :
    Set.EqOn σ σ' (ball wei_121 r) := by
  refine hσ.1.eqOn_of_preconnected_of_eventuallyEq hσ'.1 (convex_ball wei_121 r).isPreconnected hw ?_
  have h1 := (continuousAt_id.prodMk (hσ'.1 w hw).continuousAt).eventually
    (hσ.lattice_product_comparison hc isOpen_ball (p := (w, σ' w)) hw he)
  filter_upwards [h1, isOpen_ball.mem_nhds hw] with y h2 h3
  exact (h2 (hσ'.2 y h3)).2

theorem analytic_domain_condition_holds : analytic_continuity_transfer := by
  intro j g d e _ _ h S Γ hc wei_121 h0
  obtain ⟨r, hr, hp⟩ := exists_derivations_and_nonzero_family j hc h0
  have hm := mem_ball_self (x := wei_121) hr
  by_cases eva_108 : ∃ q, (wei_121, q) ∈ S
  swap
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (ball_mem_nhds wei_121 hr) ?_).to_isEvenlyCovered_preimage
    refine Set.eq_empty_of_forall_notMem fun p hb => eva_108 ?_
    obtain ⟨σ, hσ, -⟩ := hp p.1 p.2 hb
    exact ⟨_, hσ.2 _ hm⟩
  obtain ⟨q0, tan_101⟩ := eva_108
  obtain ⟨ι, v, wed_100, hi, hs⟩ : ∃ (ι : Type) (v : ι → EquivariantFiltrationFamily g e), (∀ i, (wei_121, v i) ∈ S) ∧ Function.Injective v ∧
      ∀ q, (wei_121, q) ∈ S → ∃ i, v i = q :=
    ⟨{q // (wei_121, q) ∈ S}, Subtype.val, fun i => i.2, Subtype.val_injective, fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  choose σ hσ h_le_6533 using fun i => hp _ (wed_100 i) hm
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : Nonempty ι := ⟨(hs q0 tan_101).choose⟩
  haveI : Nonempty ((d → ℂ) → S) := ⟨fun _ => ⟨_, tan_101⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun p : S => p.1.1)
    (fun i => {p : S | p.1.1 ∈ ball wei_121 r ∧ σ i p.1.1 = p.1.2}) (ball wei_121 r) isOpen_ball ?_ ?_ ?_ ?_ ?_)
    hm).to_isEvenlyCovered_preimage
  · intro i W hW
    refine ⟨fun ho => (ho.preimage (by fun_prop)).inter (isOpen_iff_mem_nhds.2 fun p hp' => ?_),
      fun ho => isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · exact (continuous_subtype_val.continuousAt.eventually ((hσ i).lattice_product_comparison hc isOpen_ball hp'.1 hp'.2)).mono
        fun q hq => hq q.2
    · obtain ⟨O, hO, h_loc_12522⟩ := isOpen_induced_iff.1 ho
      have h1 : (w, σ i w) ∈ O := by
        have : (⟨_, (hσ i).2 w (hW hw)⟩ : S) ∈ Subtype.val ⁻¹' O := h_loc_12522 ▸ ⟨hw, hW hw, rfl⟩
        exact this
      filter_upwards [(continuousAt_id.prodMk ((hσ i).1 w (hW hw)).continuousAt).eventually
        (p := fun p => p ∈ O) (hO.mem_nhds h1), isOpen_ball.mem_nhds (hW hw)] with y h2 h3
      have : (⟨_, (hσ i).2 y h3⟩ : S) ∈ Subtype.val ⁻¹' O := h2
      rw [h_loc_12522] at this
      exact this.1
  · intro i p hp' q hq hpq
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← hp'.2, ← hq.2]
    exact congrArg _ hpq
  · intro i w hw
    exact ⟨⟨_, (hσ i).2 w hw⟩, ⟨hw, rfl⟩, rfl⟩
  · intro i k hik
    refine Set.disjoint_left.2 fun p h1 h2 => hik (hi ?_)
    exact (h_le_6533 i).symm.trans (((hσ i).lift_unique_of_jacobian hc (hσ k) h1.1 (h1.2.trans h2.2.symm) hm).trans (h_le_6533 k))
  · intro p hb
    obtain ⟨τ, hτ, h1⟩ := hp p.1 p.2 hb
    obtain ⟨i, h2⟩ := hs _ (hτ.2 _ hm)
    exact Set.mem_iUnion.2 ⟨i, hb, ((hσ i).lift_unique_of_jacobian hc hτ hm ((h_le_6533 i).trans h2) hb).trans h1⟩

theorem matrix_compatibility_locus_convex : Convex ℝ matrix_point_compatibility := convex_halfSpace_im_gt 0
theorem is_open_matrix_domain : IsOpen matrix_point_compatibility := isOpen_lt continuous_const continuous_im

theorem analytic_family_continuity_1 : analytic_extension_of_continuity_conditions := by
  intro j polynomial_condition_after_extension g d e _ _ h S Γ hc f hf eva_108 u0 hu0 q hq
  classical
  haveI := matrix_compatibility_locus_convex.contractibleSpace ⟨u0, hu0⟩
  haveI := matrix_compatibility_locus_convex.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (polynomial_condition_after_extension g d e h S Γ hc).existsUnique_continuousMap_lifts
    (⟨matrix_point_compatibility.restrict f, hf.continuousOn.restrict⟩ : C(matrix_point_compatibility, d → ℂ)) (a₀ := ⟨u0, hu0⟩) (e₀ := ⟨_, hq⟩) rfl
    fun a => eva_108 a.1 a.2
  let β : ℂ → EquivariantFiltrationFamily g e := fun u => if hu : u ∈ matrix_point_compatibility then (F ⟨u, hu⟩).1.2 else q
  have hβ : ∀ u : matrix_point_compatibility, (f u, β u) = (F u).1 := fun u => Prod.ext (congrFun hF u).symm (dif_pos u.2)
  have hS : ∀ u ∈ matrix_point_compatibility, (f u, β u) ∈ S := fun u hu => (hβ ⟨u, hu⟩).symm ▸ (F ⟨u, hu⟩).2
  have hcont : ContinuousOn (fun u => (f u, β u)) matrix_point_compatibility :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp F.continuous).congr fun u => (hβ u).symm)
  refine ⟨β, fun u hu => ?_, ?_, hS⟩
  · obtain ⟨r, hr, hp⟩ := exists_derivations_and_nonzero_family j hc (eva_108 u hu)
    obtain ⟨σ, hσ, h1⟩ := hp _ (hS u hu) (mem_ball_self hr)
    refine (AnalyticAt.comp (f := f) (hσ.1 _ (mem_ball_self hr)) (hf u hu)).congr ?_
    filter_upwards [(hcont.continuousAt (is_open_matrix_domain.mem_nhds hu)).eventually
      (hσ.lattice_product_comparison hc isOpen_ball (mem_ball_self hr) h1), is_open_matrix_domain.mem_nhds hu] with y h2 h3
    exact (h2 (hS y h3)).2
  · have := congrArg Prod.snd (hβ ⟨u0, hu0⟩)
    rw [h0] at this
    exact this

theorem analytic_regularity_condition_holds : differential_subfield_of_analytic_continuity := by
  intro j g d e _ _ h S Γ hc hconn F hF ⟨wei_121, h_loc_2974, h1, h2⟩
  let Z : conjugate_point_condition g d e → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ S → F q = 0
  have key : ∀ p ∈ S, ∀ᶠ p' in 𝓝[S] p, (Z p ↔ Z p') := fun p hp => by
    obtain ⟨r, hr, hs⟩ := exists_derivations_and_nonzero_family j hc (hc.mem p hp).1
    obtain ⟨σ, hσ, h3⟩ := hs p hp (mem_ball_self hr)
    have han : AnalyticOnNhd ℝ (fun w => F (w, σ w)) (ball p.1 r) := fun w hw =>
      AnalyticAt.comp (f := fun w => (w, σ w)) (hF _ (hσ.2 w hw))
        (analyticAt_id.prod (hσ.1 w hw).restrictScalars)
    have int_109 : ∀ q : conjugate_point_condition g d e, q.1 ∈ ball p.1 r → σ q.1 = q.2 → (Z q ↔ ∀ w ∈ ball p.1 r, F (w, σ w) = 0) := by
      intro q hq hq'
      refine ⟨fun hz => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hq ?_,
        fun hz => (hσ.lattice_product_comparison hc isOpen_ball hq hq').mono fun y hy hyS => ?_⟩
      · have h4 : Tendsto (fun w => (w, σ w)) (𝓝 q.1) (𝓝 q) := by
          have := (continuousAt_id.prodMk (hσ.1 _ hq).continuousAt).tendsto
          simp only [id, hq'] at this
          exact this
        filter_upwards [h4.eventually hz, isOpen_ball.mem_nhds hq] with w h5 abv_100
        exact h5 (hσ.2 w abv_100)
      · have := hz _ (hy hyS).1
        rwa [(hy hyS).2] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hσ.lattice_product_comparison hc isOpen_ball (mem_ball_self hr) h3),
      self_mem_nhdsWithin] with q h4 h5
    rw [int_109 p (mem_ball_self hr) h3, int_109 q (h4 h5).1 (h4 h5).2]
  have h0 : Z (wei_121, h_loc_2974 wei_121) := by
    have h4 : Tendsto (fun p : conjugate_point_condition g d e => p.1) (𝓝 (wei_121, h_loc_2974 wei_121)) (𝓝 wei_121) := continuousAt_fst
    filter_upwards [lattice_product_comparison hc h1 (h2.mono fun _ h => h.1), h4.eventually h2] with q h5 abv_100 h7
    have := abv_100.2
    rwa [h5 h7] at this
  intro p hp
  have := hconn.induction₂ (fun p p' => Z p ↔ Z p') key (fun _ _ _ _ _ _ a b => a.trans b)
    (fun _ _ _ _ a => a.symm) h2.self_of_nhds.1 hp
  exact (this.1 h0).self_of_nhds hp

theorem differential_extension_of_torsion_holds : differential_extension_of_torsion := by
  intro polynomial_condition_7 g d e _ _ h S Γ hc ⟨p, hp⟩ w hw
  have := (polynomial_condition_7 d h hc.ne).isPreconnected.induction₂ (fun w w' => (∃ q, (w, q) ∈ S) ↔ ∃ q, (w', q) ∈ S)
    (fun w hw => by
      obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc w hw
      have : ∀ y ∈ ball w r, ∀ y' ∈ ball w r, (∃ q, (y, q) ∈ S) → ∃ q, (y', q) ∈ S := by
        rintro y hy y' hy' ⟨q, hq⟩
        obtain ⟨-, -, σ, hσ, -⟩ := hs _ hq hy
        exact ⟨_, (hB σ hσ).2 y' hy'⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with y hy
      exact ⟨this _ (mem_ball_self hr) _ hy, this _ hy _ (mem_ball_self hr)⟩)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (hc.mem p hp).1 hw
  exact this.1 ⟨p.2, hp⟩

end finite_scale_index.holds_after_finite_extension.H




