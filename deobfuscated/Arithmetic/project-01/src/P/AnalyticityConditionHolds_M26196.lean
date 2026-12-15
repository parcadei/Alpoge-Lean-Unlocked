import Mathlib
import P.CardLeOfLocalFamilyGrowth_M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analyticity_condition_holds : analyticity_condition := by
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
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    lie_bracket_matrix_intertwine g m U _ P i Q.h _ Γ hP h_inj_21 (fun j => ⟨R j, hR j, hlo_118 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem analytic_continuity_hypothesis_holds : adjoint_span_continuity_hypothesis := by
  intro field_tower_polynomial_criterion deriv_eq_sub_base_value analytic_criterion analytic_independence_3 dot_product_singleton_words bracket_eq_zero_of_fixed bracket_map_of_fixed_vector h_arg_14207 matrix_parameter_continuity mon eq_zero_of_mem_kernel g
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := field_tower_polynomial_criterion g
  refine ⟨M₀, first_period_eq, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_loc_9611 M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ exi_130 g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have h_mem_2216 : ∀ τ ∈ W, sym (scalar_tower_polynomial_comparison τ) = τ ∧ scalar_tower_polynomial_comparison τ ∈ weight_submonoid g := fun τ h => by
    have := (deriv_eq_sub_base_value g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ exi_130 g; rw [this]; exact hWs τ h⟩
  obtain ⟨h_le_5033, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.exists_bounded_eliminant_of_invariant_family h_le_5033 (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, h_mem_2487, hx⟩ := dot_product_singleton_words g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, int_109, hiff⟩ := bracket_map_of_fixed_vector g M 𝒯 hL c₀ T hT W hW ⟨scalar_tower_polynomial_comparison h_le_5033, ⟨(h_mem_2216 _ hτ1).2, by
    rw [(h_mem_2216 _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(h_mem_2216 _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, h_loc_8795⟩ := h_arg_14207 g _ U P hP (by rw [h_mem_2487, hx]; exact int_109)
  rw [h_mem_2487, hx] at hS
  rw [hx] at h_loc_8795
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ weight_submonoid g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (EquivariantAnalyticProjection.equivariant_projection_of_weight_membership S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (bracket_eq_zero_of_fixed g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have h_mem_1894 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_1894 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_1894 p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := h_mem_2216 τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := h_loc_8795 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have abv_100 := h3.2.1
    rw [h1] at abv_100
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨number_field_evaluation_estimate M τ c₀ / number_field_evaluation_estimate M (sym p.2.1) c₀, div_ne_zero abv_100 h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [invariant_form_coefficient, Option.elim, tangent_minor_cross_identity, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ abv_100]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (FiniteRelationWitnesses g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : conjugate_point_condition g (Fin n) Empty => MvPolynomial.eval (number_field_evaluation_estimate M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : conjugate_point_condition g (Fin n) Empty => q.2.1)
        ((analytic_independence_3 g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (matrix_parameter_continuity g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => eq_zero_of_mem_kernel g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [coordinate_composition_expansion] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.der_100 _ hγ p hp, ((analytic_criterion g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end SiegelGeometry.holds_for_admissible_forms
