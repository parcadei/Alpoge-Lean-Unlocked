import P.RationalAdjointSpan_M57200
import P.DirectionalDerivativeComp_M95539
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.CardLeOfLocalFamilyGrowth_M82588
import P.WeierstrassDedekindValuationCondition_M00724
import P.GradedFractionGenerators_M28067
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open is_admissible_matrix.holds_for_admissible_forms.P

theorem analytic_continuation_condition_holds_2 : analytic_continuity_of_differential_subfield := by
  intro analytic_continuity_13 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := analytic_continuity_13 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

theorem coordinate_derivative_of_simple_root : continuous_differential_condition := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.inertia_action_of_finite_order
  have g1 : GradedFractionGenerators fun u => ‖(β u).1‖ := graded_generators_of_exp_bound fun u hu => (hC u hu).1
  have g2 : GradedFractionGenerators fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := graded_generators_of_exp_bound fun u hu => (hC u hu).2
  have lift_compatibility_of_intertwining : ∀ j, GradedFractionGenerators fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((analytic_order_sum (Finset.range (Q.P j).natDegree) _ fun i => graded_generators_eval_norm g1 ((Q.P j).coeff i)).mul
      ((graded_generators_eval_norm g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (graded_generators_const 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := root_abs_le_of_coeff_bound (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.ana_103 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := analytic_order_sum Finset.univ _ fun j : m => lift_compatibility_of_intertwining (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := lift_compatibility_of_intertwining (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem arithmetic_polynomial_hypothesis_holds_3 : arithmetic_polynomial_hypothesis_2 := by
  intro c1 analytic_map_continuity_4 analytic_map_continuity_1 continuity_condition_9 evr_100 blm_100 continuity_condition_5 finite_family_condition_32 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, dif_105, bounded_field_representation_one, h_arg_4291, h_loc_9241⟩ := continuity_condition_9 g m d1 d2 U v1 C α ρ a X
  have abv_100 := analytic_map_continuity_1 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, hsum, h_linIndep_16, hmem⟩ := evr_100 (d1 ⊕ d2) (coordinate_linear_map_2 g) X.c a X.Δ X.D X.analytic_at_orbit_coordinates han dif_105 bounded_field_representation_one h_arg_4291
  have hw0 : a mem_subfield_of_algebraic_sequence ∈ X.D := X.analytic_at_orbit_coordinates.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), w ∈ X.D := X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw0
  have h_loc_19150 := blm_100 (d1 ⊕ d2) (coordinate_linear_map_2 g) X.c X.D _ X.analytic_at_orbit_coordinates.is_open_1 X.analytic_at_orbit_coordinates.conv han dif_105 hmem ⟨a mem_subfield_of_algebraic_sequence, hw0, bounded_field_representation_one mem_subfield_of_algebraic_sequence hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → EquivariantFiltrationFamily g (coordinate_linear_map_2 g × coordinate_linear_map_2 g) := fun w => (X.s w, fun e => X.exists_congruent_lift_of_small_coordinates w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.effective_nullstellensatz_int w hw).prod (analyticAt_pi_iff.2 fun e => X.cyclic_subspace_estimate e.1 e.2 w hw)
  have hme_100 : ∀ w ∈ X.D, Com_101 U X.Q w (σ w) := fun w hw =>
    ⟨(X.exists_polynomial_relations_of_integral w hw).1, C.sub (X.eventually_forall_mem_valuation_ring w hw).1, fun j => by
      have := (X.exists_polynomial_relations_of_integral w hw).2 j
      rw [← (abv_100 w hw).1] at this
      exact this⟩
  have h_loc_20222 : ∀ w ∈ X.D, (w, σ w) ∈ local_trivialization_of_constant_fibers U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw) hme_100⟩
  obtain ⟨Γ, hΓ, hcov⟩ := analytic_map_continuity_4 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a mem_subfield_of_algebraic_sequence, σ (a mem_subfield_of_algebraic_sequence)) (h_loc_20222 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (local_trivialization_of_constant_fibers U X.Q) (a mem_subfield_of_algebraic_sequence, σ (a mem_subfield_of_algebraic_sequence)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.analytic_at_orbit_coordinates.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a mem_subfield_of_algebraic_sequence, σ (a mem_subfield_of_algebraic_sequence))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_loc_20222 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_mem_2487 : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U X.Q) (a mem_subfield_of_algebraic_sequence, σ (a mem_subfield_of_algebraic_sequence)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_loc_20222 _ hw0)
  have hg0 : matrix_analytic_on ℂ X.exists_congruent_lift_of_small_coordinates {a mem_subfield_of_algebraic_sequence} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.cyclic_subspace_estimate i j _ hw0
  have wed_100 : ∀ i : d2, ev (α mem_subfield_of_algebraic_sequence) (exists_integral_adjoint_separator X.c (.inr i) (a mem_subfield_of_algebraic_sequence)) = 0 := fun i => by
    have hz := (abv_100 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_loc_9241 _ hw0 _ hz.2, ← (X.val mem_subfield_of_algebraic_sequence hu2).1]
    exact continuity_condition_5 g _ X.exists_congruent_lift_of_small_coordinates X.σ _ _ hg0 (X.analytic_sigma _ hw0) (hD.mono fun w hw => (abv_100 w hw).2.1) (X.eventually_forall_mem_valuation_ring _ hw0).2.1 hz.1
  obtain ⟨E, hE, exi_115⟩ := finite_family_condition_32 g d1 d2 (α mem_subfield_of_algebraic_sequence) (fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence))
    (fun i => deriv (fun t => a t i) mem_subfield_of_algebraic_sequence) wed_100 hsum (X.eventually_analytic_orbit_relation mem_subfield_of_algebraic_sequence hu2)
  refine ⟨mem_subfield_of_algebraic_sequence, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_mem_2487, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_linIndep_16, ?_, hE, exi_115⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.exists_congruent_lift_of_small_coordinates (a mem_subfield_of_algebraic_sequence) hcov hconn.isPreconnected hΓ h_mem_2487 (X.effective_nullstellensatz_int _ hw0).continuousAt hg0
    (by rw [X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2]; exact (X.val mem_subfield_of_algebraic_sequence hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventually_forall_mem_valuation_ring w hw).1, h_loc_19150 w hw⟩)

theorem analytic_extension_continuous : analytic_family_continuity_condition := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, h_linIndep_45⟩ := f2 m n P i hP hind halg
  have hloc : ∀ wei_121, MvPolynomial.eval wei_121 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball wei_121 r) ∧
        ∀ w ∈ ball wei_121 r, φ w ∈ (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball wei_121 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro wei_121 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc wei_121 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.ana_103 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.der_100 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_le_1240 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_le_1240 y hy f hf)
    h_linIndep_45 (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, hlo_118⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := hlo_118 _ (h_le_1240 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' idempotent_1
    funext k
    rw [← h2 a k, idempotent_1, h2]

theorem analytic_continuity_condition_holds_8 : differential_and_entire_terms_of_lift := by
  intro finite_index_condition_51 polynomial_compatibility_14 c1 analytic_map_continuity_4 analytic_continuity_13 f1 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine g m _ U P hP int_109
  set Z := MvPolynomial.zeroLocus ℂ P with h_arg_7554
  have h_mem_816 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have eva_108 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_mem_816
    exact hP.ne_top h_mem_816.symm
  obtain ⟨s, hind, halg⟩ := (finite_index_condition_51 _ m Z id).1 eva_108
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_inj_21 : analytic_coordinates_on Z fun z => z ∘ i := hind.exists_residue_linear_action e.injective
  have h_loc_1699 : ∀ j, has_polynomial_relation_on Z (fun z => z ∘ i) fun z => z j := fun j =>
    has_polynomial_relation_on.analytic_coordinates_of_reindex e.symm.injective (by simpa [i] using halg j)
  choose R hR hlo_118 using h_loc_1699
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => residue_weighted_subobject A (z ∘ i) (z j)) hc
    have h2 := hlo_118 j z hz
    simp only [residue_weighted_subobject, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_inj_21 heq
  rw [h_mem_816] at hdom
  have nonvanishing_on_closed_ball_of_frequently : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_arg_7554, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨wei_121, σ, hσ, exi_115⟩ := map_ring_bifiltration_exp_mul_exp g m _ U Q Z i nonvanishing_on_closed_ball_of_frequently int_109 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and exi_115.eventually_nhds)
  have h_loc_20222 : ∀ w ∈ ball wei_121 r, (w, σ w) ∈ local_trivialization_of_constant_fibers U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := wei_121) hr
  obtain ⟨Γ, hΓ, hcov⟩ := analytic_map_continuity_4 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (wei_121, σ wei_121) (h_loc_20222 _ h0)
  have hgr : ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball wei_121 r) := (convex_ball wei_121 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (wei_121, σ wei_121)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_loc_20222 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_mem_2487 : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_loc_20222 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121), ∀ j,
      AnalyticAt ℂ (fun q : conjugate_point_condition g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : conjugate_point_condition g (Fin s.card) Empty => q.2.1) (U.ana_103 _ (h_mem_2487 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_mem_2487 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact analytic_continuity_13 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨wei_121, σ, hσ.continuousAt, (hgr.and exi_115).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact analytic_continuity_13 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨wei_121, σ, hσ.continuousAt, (hgr.and exi_115).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    lie_bracket_matrix_intertwine g m U _ P i Q.h _ Γ hP h_inj_21 (fun j => ⟨R j, hR j, hlo_118 j⟩) hΓ hcov hconn.nonempty hS⟩


theorem analytic_map_continuous_1 : local_analyticity_condition := by
  intro _ g d _ exists_congruent_lift_of_small_coordinates σ w z hg hσ hf hd h0
  have hT : ∀ i j, AnalyticAt ℂ (fun v : invariant_forms_submodule g => g.IsTerm.map (MvPolynomial.eval v) i j) (σ w) := fun i j =>
    AnalyticAt.aeval_mvPolynomial (fun q => analyticAt_pi_iff.1 analyticAt_id q) _
  have hT' : ∀ i j, AnalyticAt ℂ (fun y => g.IsTerm.map (MvPolynomial.eval (σ y)) i j) w := fun i j =>
    AnalyticAt.comp (f := σ) (hT i j) hσ
  have hc : ∀ (A : upper_half_plane_relation g ℂ) i j, AnalyticAt ℂ (fun _ : d → ℂ => A i j) w := fun _ _ _ => analyticAt_const
  have c0 : ∀ A : upper_half_plane_relation g ℂ, matrix_directional_derivative ℂ (fun _ : d → ℂ => A) w z = 0 := fun A => by ext i j; simp [matrix_directional_derivative]
  have h1 := (directional_derivative_congr_2 (𝕜 := ℂ) hf z).trans (c0 0)
  have h2 : matrix_directional_derivative ℂ (fun y => g.IsTerm.map (MvPolynomial.eval (σ y))) w z = 0 := by
    rw [directional_derivative_comp_1 (f := fun v : invariant_forms_submodule g => g.IsTerm.map (MvPolynomial.eval v)) (fun i j => (hT i j).differentiableAt)
      hσ.differentiableAt, h0]
    ext i j
    simp [matrix_directional_derivative]
  rw [matrix_directional_derivative_mul (analytic_at_entry_mul (analytic_at_entry_mul (hc _) hT') fun i j => hg i j w rfl) (hc _), matrix_directional_derivative_mul (analytic_at_entry_mul (hc _) hT')
    fun i j => hg i j w rfl, matrix_directional_derivative_mul (hc _) hT', c0, c0, h2] at h1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  set a := g.IsTerm.map (MvPolynomial.eval (σ w))
  set b := g.LocalConjugateCompatibility.map (MvPolynomial.eval (σ w))
  have hab : a * b = 1 := by rw [← Matrix.map_mul, g.inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : (1 - g.E) * (a * exists_congruent_lift_of_small_coordinates w) * g.E = 0 := by rw [← Matrix.mul_assoc]; exact hf.self_of_nhds
  have h4 : a * exists_congruent_lift_of_small_coordinates w * ((exists_congruent_lift_of_small_coordinates w)⁻¹ * b) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd.isUnit, hab]
  have hE := g.inv.2
  generalize a * exists_congruent_lift_of_small_coordinates w = m at h3 h4
  generalize hm' : (exists_congruent_lift_of_small_coordinates w)⁻¹ * b = m' at h4
  have h5 : m * g.E = g.E * m * g.E := by rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h3
  have abv_100 : (g.E * m' * g.E + (1 - g.E)) * (g.E * m * g.E + (1 - g.E)) = 1 := by
    have e1 : g.E * m' * g.E * (g.E * m * g.E) = g.E := by
      rw [Matrix.mul_assoc (g.E * m'), ← Matrix.mul_assoc g.E, ← Matrix.mul_assoc g.E, hE, ← h5, Matrix.mul_assoc,
        ← Matrix.mul_assoc m', mul_eq_one_comm.1 h4, Matrix.one_mul, hE]
    rw [add_mul, mul_add, e1]
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E]
    abel
  have h7 : m * (g.E * m' * g.E) = g.E := by
    have := congrArg (· * g.E) (mul_eq_one_comm.1 abv_100)
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E,
      sub_self, add_zero] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5]
    simpa only [Matrix.mul_assoc] using this
  have h_loc_9582 : m' * g.E = g.E * (m' * g.E) := by
    conv_lhs => rw [← h7, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul, Matrix.mul_assoc]
  show (1 - g.E) * a * (matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates w z * (exists_congruent_lift_of_small_coordinates w)⁻¹) * b * g.E = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ b, hm', Matrix.mul_assoc, h_loc_9582, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

end finite_scale_index.holds_after_finite_extension
