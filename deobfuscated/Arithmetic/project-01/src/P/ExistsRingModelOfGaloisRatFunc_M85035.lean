import P.ValuationNeighborhoodCondition_M17130

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.I
open Filter Topology Polynomial
open SiegelGeometry.holds_for_admissible_forms
variable {g : ℕ} {μ d e : Type} [Fintype μ] [Fintype d] [Fintype e]

theorem lift (coeff_add_2 : holds_for_admissible_forms.weierstrass_arithmetic_condition_12) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (U : siegel_uniformization_1 g μ)
    (hs : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = act_on_analytic_coordinates γ v) {v₀} (h : v₀ ∈ U.Ω) :
    ∃ ψ : (μ → ℂ) → invariant_forms_submodule g, AnalyticAt ℂ ψ (U.x v₀) ∧ (∀ᶠ v in 𝓝 v₀, ψ (U.x v) = v) ∧
      ∀ᶠ y in 𝓝 (U.x v₀), (∃ v ∈ U.Ω, U.x v = y) → ψ y ∈ U.Ω ∧ U.x (ψ y) = y := by
  let Q : BlockNormalFormConditions μ (μ ⊕ Empty) := ⟨fun j => X - C (j.elim MvPolynomial.X Empty.elim), 1, one_ne_zero,
    fun j => by rw [leadingCoeff_X_sub_C], fun j => ⟨0, 1, by simp⟩⟩
  have hQ : ∀ v ∈ U.Ω, Com_101 U Q (U.x v) (v, Empty.elim) := fun v wed_100 =>
    ⟨by simp [Q], wed_100, by rintro (j | ⟨⟨⟩⟩); simp [residue_weighted_subobject, Q]⟩
  obtain ⟨σ, s1, -, s2⟩ := coeff_add_2 g μ μ Empty U Q _ _ (hQ v₀ h)
  have k : ∀ᶠ v in 𝓝 v₀, (σ (U.x v)).1 = v := by
    filter_upwards [((U.ana_103 v₀ h).continuousAt.prodMk (continuousAt_id.prodMk
      continuousAt_const)).eventually s2, U.isOpen.mem_nhds h] with v h1 h2
    exact (congrArg Prod.fst (h1 (hQ v h2))).symm
  refine ⟨fun y => (σ y).1, analyticAt_fst.comp s1, k, ?_⟩
  obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ := U.proper _ (isCompact_closedBall (U.x v₀) 1)
  have := K2.eventually_forall_of_forall_eventually (x₀ := U.x v₀)
    (P := fun y v => U.x v = y → (σ y).1 ∈ U.Ω ∧ U.x (σ y).1 = y) fun v wed_100 => by
      by_cases h0 : U.x v = U.x v₀
      · obtain ⟨γ, hγ, rfl⟩ := hs v (K1 wed_100) v₀ h h0
        filter_upwards [continuousAt_snd.eventually ((((h_le_2310 g v).2 γ (U.valuation_compatibility_holds_2 γ hγ v
          (K1 wed_100))).1.continuousAt.eventually k).and (U.isOpen.mem_nhds (K1 wed_100)))] with z hz e
        obtain ⟨a, b⟩ := U.der_100 γ hγ _ hz.2
        rw [← e, ← b, hz.1]
        exact ⟨a, rfl⟩
      · exact ((((U.ana_103 v (K1 wed_100)).continuousAt.comp_of_eq (continuousAt_snd (p := (U.x v₀, v)))
          rfl).ne_iff_eventually_ne continuousAt_fst).1 h0).mono fun z h1 h2 => (h1 h2).elim
  filter_upwards [Metric.closedBall_mem_nhds _ one_pos, this] with y mixed_anticommutator_eq_scaled_delta y2
  rintro ⟨v, wed_100, rfl⟩
  obtain ⟨γ, hγ, h⟩ := prime_level_subgroup_1 v wed_100 mixed_anticommutator_eq_scaled_delta
  exact y2 _ h (U.der_100 γ hγ v wed_100).2

omit [Fintype d] [Fintype e] in
theorem exists_integral_polynomial_simple_root (Q : BlockNormalFormConditions d e) {w} (h : MvPolynomial.eval w Q.h ≠ 0) {k y} (hy : residue_weighted_subobject (Q.P k) w y = 0) :
    residue_weighted_subobject (derivative (Q.P k)) w y ≠ 0 := fun h0 => h (by
  obtain ⟨u, v, e⟩ := Q.sep k
  have := congrArg (residue_weighted_subobject · w y) e
  simp only [residue_weighted_subobject] at hy h0 this
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, eval_add, eval_mul, eval_mul, hy, h0,
    mul_zero, mul_zero, add_zero, map_C, eval_C] at this
  exact this.symm)

omit [Fintype d] in
theorem integral_coordinate_specialization (Q : BlockNormalFormConditions d e) {Y} (hY : ∀ k, (Q.P k).natDegree ≤ Y) (w) : ∃ F : Finset (e → ℂ),
    F.card ≤ Y ^ Fintype.card e ∧ (MvPolynomial.eval w Q.h ≠ 0 →
      ∀ s : e → ℂ, (∀ k, residue_weighted_subobject (Q.P k) w (s k) = 0) → s ∈ F) := by
  classical
  refine ⟨Fintype.piFinset fun k => ((Q.P k).map (MvPolynomial.eval w)).roots.toFinset,
    (Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ _ fun k _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hY k)))),
    fun h s hs => Fintype.mem_piFinset.2 fun k => Multiset.mem_toFinset.2
      ((mem_roots fun h0 => exists_integral_polynomial_simple_root Q h (hs k) ?_).2 (hs k))⟩
  rw [residue_weighted_subobject, ← derivative_map, h0, derivative_zero, eval_zero]

structure GaloisRigidEquations (Q : BlockNormalFormConditions d e) (𝒞 : Set ((d → ℂ) × (e → ℂ))) : Prop where
  cl : IsClosed 𝒞
  root : ∀ p ∈ 𝒞, ∀ k, residue_weighted_subobject (Q.P k) p.1 (p.2 k) = 0
  op : ∀ p ∈ 𝒞, ∀ W ∈ 𝓝 p.2, ∀ᶠ w in 𝓝 p.1, ∃ s ∈ W, (w, s) ∈ 𝒞
  norm_sq_mul_pow_le_sum_of_squares : ∀ w₀, ∃ K, IsCompact K ∧ ∀ᶠ w in 𝓝 w₀, ∀ s, (w, s) ∈ 𝒞 → s ∈ K

variable {Q : BlockNormalFormConditions d e} {𝒞 : Set ((d → ℂ) × (e → ℂ))}

theorem GaloisRigidEquations.homogeneous_pullback_comparison (b : GaloisRigidEquations Q 𝒞) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) {p} (hp : p ∈ 𝒞) (h : MvPolynomial.eval p.1 Q.h ≠ 0) :
    ∃ y : (d → ℂ) → e → ℂ, AnalyticAt ℂ y p.1 ∧ (∀ᶠ q in 𝓝 p, q ∈ 𝒞 → q.2 = y q.1) ∧
      ∀ᶠ w in 𝓝 p.1, (w, y w) ∈ 𝒞 := by
  choose y mixed_anticommutator_eq_scaled_delta _ _ y2 using fun k => c0 d (Q.P k) p.1 (p.2 k) (b.root p hp k) (exists_integral_polynomial_simple_root Q h (b.root p hp k))
  have k : ∀ᶠ q in 𝓝 p, q ∈ 𝒞 → q.2 = fun k => y k q.1 := (eventually_all.2 fun k => ((by fun_prop :
    Continuous fun q : (d → ℂ) × (e → ℂ) => (q.1, q.2 k)).tendsto p).eventually (y2 k)).mono
      fun q h1 h2 => funext fun k => h1 k (b.root q h2 k)
  refine ⟨fun w k => y k w, analyticAt_pi_iff.2 mixed_anticommutator_eq_scaled_delta, k, ?_⟩
  obtain ⟨A, hA, B, hB, s⟩ := mem_nhds_prod_iff.1 k
  filter_upwards [hA, b.op p hp B hB] with w h1 ⟨t, h2, h3⟩
  exact (s (Set.mk_mem_prod h1 h2) h3 : t = _) ▸ h3

theorem GaloisRigidEquations.inj (b : GaloisRigidEquations Q 𝒞) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (x : (d → ℂ) × (e → ℂ)) (h : MvPolynomial.eval x.1 Q.h ≠ 0) :
    ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ 𝒞) := by
  by_cases hx : x ∈ 𝒞
  · obtain ⟨y, -, k, -⟩ := b.homogeneous_pullback_comparison c0 hx h
    exact ⟨_, k, fun p hp q hq e => Prod.ext e (by rw [hp.1 hp.2, hq.1 hq.2, e])⟩
  · exact ⟨_, b.cl.isOpen_compl.mem_nhds hx, fun p hp => (hp.1 hp.2).elim⟩

theorem GaloisRigidEquations.exists_ring_model_of_galois_rat_func (b : GaloisRigidEquations Q 𝒞) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (coeff_add_2 : holds_for_admissible_forms.weierstrass_arithmetic_condition_12) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (U : siegel_uniformization_1 g μ) {Γ : Subgroup (GermExpressionBound g)}
    (hΓ : Γ ≤ U.Γ) (hs : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, v' = act_on_analytic_coordinates γ v)
    {h : MvPolynomial d ℂ} {a : ℕ} (hh : Q.h = h ^ (a + 1)) (xs : (e → ℂ) → μ → ℂ)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → AnalyticAt ℂ xs p.2 ∧ ∃ v ∈ U.Ω, U.x v = xs p.2) :
    InvariantPrincipalOpenData h {p : conjugate_point_condition g d e | MvPolynomial.eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ U.Ω ∧
      U.x p.2.1 = xs p.2.2} Γ := by
  have affine_lie_morphism_of_torsion_fixed := fun v₀ => lift coeff_add_2 h_le_2310 U (fun v a v' a' e => (hs v a v' a' e).imp fun γ h => ⟨hΓ h.1, h.2⟩)
    (v₀ := v₀)
  have h1 : ∀ {w}, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  refine ⟨fun h0 => Q.ne (by simp [hh, h0]), fun p hp => ⟨hp.1, fun γ hγ => U.valuation_compatibility_holds_2 γ (hΓ hγ) _ hp.2.2.1⟩,
    fun γ hγ p hp => ⟨hp.1, hp.2.1, (U.der_100 γ (hΓ hγ) _ hp.2.2.1).imp_right (·.trans hp.2.2.2)⟩,
    fun w₀ h0 => ?_, fun p hp => ?_⟩
  · obtain ⟨F, -, hF⟩ := integral_coordinate_specialization Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        MvPolynomial.eval w h ≠ 0 ∧ (w, (σ w).2) ∈ 𝒞 ∧ (σ w).1 ∈ U.Ω ∧ U.x (σ w).1 = xs (σ w).2) ∧
        ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := b.homogeneous_pullback_comparison c0 hs (h1 h0)
      obtain ⟨x1, v, wed_100, deformed_anticommutator⟩ := hx _ hs h0
      obtain ⟨ψ, p1, -, p2⟩ := affine_lie_morphism_of_torsion_fixed v wed_100
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      rw [deformed_anticommutator] at p1 p2
      refine ⟨fun w => (ψ (xs (y w)), y w), ?_, y2⟩
      filter_upwards [((p1.comp_of_eq (x1.comp_of_eq mixed_anticommutator_eq_scaled_delta rfl) rfl).prod mixed_anticommutator_eq_scaled_delta).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, h_le_4472,
        (x1.comp_of_eq mixed_anticommutator_eq_scaled_delta rfl).continuousAt.eventually p2] with w a1 a2 a3 le_one_sub_inv_mul
      exact ⟨a1, a2, a3, le_one_sub_inv_mul (hx _ a3 a2).2⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.norm_sq_mul_pow_le_sum_of_squares w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    obtain ⟨-, -, -, iterate_ack_le_higher_ack, a7⟩ := a1 s le_one_sub_inv_mul
    obtain ⟨γ, hγ, e⟩ := hs _ iterate_ack_le_higher_ack _ hp.2.2.1 (by rw [a7, hp.2.2.2, iterate_two_pow_le_ack])
    exact ⟨γ, hγ, _, ⟨s, le_one_sub_inv_mul, rfl⟩, Prod.ext e iterate_two_pow_le_ack⟩
  · obtain ⟨W, tez_100, twm_100⟩ := b.inj c0 (p.1, p.2.2) (h1 hp.1)
    obtain ⟨ψ, -, p1, -⟩ := affine_lie_morphism_of_torsion_fixed _ hp.2.2.1
    refine ⟨_, (((by fun_prop : Continuous fun q : conjugate_point_condition g d e => (q.1, q.2.2)).tendsto p).eventually tez_100).and
      (((by fun_prop : Continuous fun q : conjugate_point_condition g d e => q.2.1).tendsto p).eventually p1),
      fun q hq q' hq' e => ?_⟩
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (twm_100 ⟨hq.2.1, hq.1.2.1⟩ ⟨hq'.2.1, hq'.1.2.1⟩ e)).2
    exact Prod.ext e (Prod.ext (by rw [← hq.2.2, hq.1.2.2.2, this, ← hq'.1.2.2.2, hq'.2.2]) this)

theorem relation_height_data (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)} {Γ} (c : InvariantPrincipalOpenData h S Γ) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ, InvariantPrincipalOpenData h (connectedComponentIn S p) Γ₁ ∧ ∀ γ ∈ Γ,
      ∀ q ∈ connectedComponentIn S p, (q.1, exists_rational_matrix_polynomials γ q.2) ∈ connectedComponentIn S p → γ ∈ Γ₁ := by
  have sub := connectedComponentIn_subset S p
  have p0 := mem_connectedComponentIn hp
  have j := fun γ hγ q hq => (h_le_2310 g _).2 γ ((c.mem q (sub hq)).2 γ hγ)
  have key : ∀ γ ∈ Γ, ∀ q ∈ connectedComponentIn S p, (q.1, exists_rational_matrix_polynomials γ q.2) ∈ connectedComponentIn S p →
      ∀ r ∈ connectedComponentIn S p, (r.1, exists_rational_matrix_polynomials γ r.2) ∈ connectedComponentIn S p :=
    fun γ hγ q hq h r hr => (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image
      (fun r : conjugate_point_condition g d e => (r.1, exists_rational_matrix_polynomials γ r.2)) fun r hr => (continuousAt_fst.prodMk
        (((j γ hγ r hr).1.continuousAt.comp_of_eq continuousAt_snd.fst rfl).prodMk
          continuousAt_snd.snd)).continuousWithinAt).subset_connectedComponentIn ⟨q, hq, rfl⟩
      (Set.forall_mem_image.2 fun r hr => c.der_100 γ hγ r (sub hr)) ⟨r, hr, rfl⟩)
  obtain ⟨Γ₀, h0, c0⟩ := c2 g d e h S Γ c p hp
  refine ⟨
    { carrier := {γ ∈ Γ | (p.1, exists_rational_matrix_polynomials γ p.2) ∈ connectedComponentIn S p}
      one_mem' := ⟨Γ.one_mem, by rw [exists_rational_matrix_polynomials, (h_le_2310 g _).1]; exact p0⟩
      mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
        rw [exists_rational_matrix_polynomials, ((j b hb.1 p p0).2.2.2 a).2]; exact key a ha.1 p p0 ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, key _ (Γ.inv_mem ha.1) _ ha.2 (by
        simp only [exists_rational_matrix_polynomials]
        rw [← ((j a ha.1 p p0).2.2.2 a⁻¹).2, inv_mul_cancel, (h_le_2310 g _).1]
        exact p0) p p0⟩ }, fun γ h => h.1, ⟨c.ne, fun q hq => ⟨(c0.mem q hq).1, fun γ hγ =>
      (c.mem q (sub hq)).2 γ hγ.1⟩, fun γ hγ => key γ hγ.1 p p0 hγ.2, fun w hw => ?_, c0.inj⟩,
    fun γ hγ q hq h => ⟨hγ, key γ hγ q hq h p p0⟩⟩
  obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := c0.loc w hw
  exact ⟨r, hr, 𝓑, evr_100, blm_100, fun q hq h => (def_100 q hq h).imp fun γ h => ⟨⟨h0 h.1, c0.der_100 γ h.1 p p0⟩, h.2⟩⟩

end SiegelGeometry.weighted_degree_sequence_condition.I
