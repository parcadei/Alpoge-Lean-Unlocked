import Mathlib
import P.AdjointGeneratingTriple_M64212
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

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
  have wed_100 : ∀ i : d2, ev (sym (α mem_subfield_of_algebraic_sequence)) (exists_integral_adjoint_separator X.c (.inr i) (a mem_subfield_of_algebraic_sequence)) = 0 := fun i => by
    have hz := (abv_100 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_loc_9241 _ hw0 _ hz.2, ← (X.val mem_subfield_of_algebraic_sequence hu2).1]
    exact continuity_condition_5 g _ X.exists_congruent_lift_of_small_coordinates X.σ _ _ hg0 (X.analytic_sigma _ hw0) (hD.mono fun w hw => (abv_100 w hw).2.1) (X.eventually_forall_mem_valuation_ring _ hw0).2.1 hz.1
  obtain ⟨E, hE, exi_115⟩ := finite_family_condition_32 g d1 d2 (sym (α mem_subfield_of_algebraic_sequence)) (fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence))
    (fun i => deriv (fun t => a t i) mem_subfield_of_algebraic_sequence) wed_100 hsum (X.eventually_analytic_orbit_relation mem_subfield_of_algebraic_sequence hu2)
  refine ⟨mem_subfield_of_algebraic_sequence, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_mem_2487, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_linIndep_16, ?_, hE, exi_115⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.exists_congruent_lift_of_small_coordinates (a mem_subfield_of_algebraic_sequence) hcov hconn.isPreconnected hΓ h_mem_2487 (X.effective_nullstellensatz_int _ hw0).continuousAt hg0
    (by rw [X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2]; exact (X.val mem_subfield_of_algebraic_sequence hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventually_forall_mem_valuation_ring w hw).1, h_loc_19150 w hw⟩)

def EquivariantAnalyticProjection.equivariant_projection_of_weight_membership {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g))
    (h : ∀ p ∈ S, p.2.1 ∈ weight_submonoid g) : EquivariantAnalyticProjection S Γ g where
  pr := id
  π := Γ.subtype
  ana_103 := fun p hp => ⟨analyticAt_id, h p hp⟩
  modular_action_equivariance := fun _ _ _ => rfl

theorem polynomial_auxiliary_theorem : polynomial_condition_of_generating_triple := by
  intro derivation_coordinate_eq_sum core mon analytic_family_continuity analytic_extension_condition_73 a3 matrix_continuity_4 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, S, Γ, 𝔥, E, -, hcov, hconn, h_mem_2487, hgr, -, h_linIndep_16, h_loc_6271, hE, exi_115⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (EquivariantAnalyticProjection.equivariant_projection_of_weight_membership S Γ fun p hp => hU (h_mem_2487 p hp))
  have combine_arithmetic_bounds : ∀ u ∈ X.Δ, α u ∈ (fun p : conjugate_point_condition g (d1 ⊕ d2) (coordinate_linear_map_2 g × coordinate_linear_map_2 g) =>
      (EquivariantAnalyticProjection.equivariant_projection_of_weight_membership S Γ fun p hp => hU (h_mem_2487 p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.analytic_at_orbit_coordinates.maps hu)).1, X.derivation_bound_of_polynomial_system u hu⟩
  have hH : sym (α mem_subfield_of_algebraic_sequence) ∈ exi_130 g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨mem_subfield_of_algebraic_sequence, X.sub hu2, 𝔫, hn.sp, hn.normal _ (combine_arithmetic_bounds _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (combine_arithmetic_bounds u hu) _ (combine_arithmetic_bounds _ hu2)
  · have hr : (EquivariantAnalyticProjection.equivariant_projection_of_weight_membership S Γ fun p hp => hU (h_mem_2487 p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (upper_half_plane_relation g ℚ)) h_linIndep_16
      (fun γ hγ b hb => h_loc_6271 γ hγ 𝔥 b h_linIndep_16 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((analytic_family_continuity g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (lift_paired_indices (α mem_subfield_of_algebraic_sequence)) _ (derivation_coordinate_eq_sum g _ hH).2.1 ((analytic_extension_condition_73 g 𝔫).2 hn.sp) (analytic_extension_condition_73 g 𝔫).1 (hn.normal _ (combine_arithmetic_bounds _ hu2))
    have h4 := matrix_continuity_4 g _ hH (real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)) ⊓ pp (lift_paired_indices (α mem_subfield_of_algebraic_sequence))) E inf_le_right
      (fun c hc => exi_115 _ (h2 c (h3 hc)))
    omega

theorem arithmetic_analytic_continuity_condition : analytic_polynomial_of_adjoint_generating_triple := by
  intro analytic_extension_condition_73 mixed_sum_le_cube analytic_condition_6 continuity_condition_11 matrix_submodule_bound_combined integral_base_of_positive_level g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := mixed_sum_le_cube g m U α C hα hnc
  obtain ⟨R⟩ := analytic_condition_6 g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := continuity_condition_11 g m s t U _ C α ρ a hP R
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, 𝔫, commuting_matrix_polynomial_relation, h_loc_12790, exi_115, hdim⟩ := integral_base_of_positive_level g m s t U _ C α ρ a hU hP X
  have h := matrix_submodule_bound_combined g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analytic_on_ball (fun u hu => hU (C.sub (hP.mem hu)))
    mem_subfield_of_algebraic_sequence hu2 h_loc_12790 (analytic_extension_condition_73 g 𝔫).1 exi_115
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, commuting_matrix_polynomial_relation, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem analytic_regularity_holds_1 : analytic_regularity_4 := by
  intro derivation_coordinate_eq_sum tensor_valuation_bound connected_invariant_open_comparison finite_differential_condition_8 differential_independence_2 analytic_family_continuity g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : conjugate_point_condition g d e => X.pr p.2.1) '' S with hT
  let A : Set (upper_half_plane_relation g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (lift_paired_indices v - lift_paired_indices v').map l}
  obtain ⟨⟨L, hL⟩, ring_hom_ext_of_surjective_mod⟩ := analytic_family_continuity g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (upper_half_plane_relation g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(differential_independence_2 g' X.π.range _ l).2 ?_, (differential_independence_2 g' X.π.range _ l).1 (connected_invariant_open_comparison g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : upper_half_plane_condition_1 (lift_paired_indices (X.pr q.2.1)) := (derivation_coordinate_eq_sum g' _ (X.ana_103 q hq).2).2.1.2.1
    have h2 : upper_half_plane_condition_1 (lift_paired_indices (X.pr q'.2.1)) := (derivation_coordinate_eq_sum g' _ (X.ana_103 q' hq').2).2.1.2.1
    unfold upper_half_plane_condition_1 at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      lift_paired_indices v - lift_paired_indices v' ∈ real_span_of_rational_matrices (LieSubalgebra.lieSpan ℚ (upper_half_plane_relation g' ℚ) A : Set (upper_half_plane_relation g' ℚ)) := fun v wed_100 v' hv' =>
    (finite_differential_condition_8 g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, wed_100, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (upper_half_plane_relation g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, wed_100, v', hv', l, rfl⟩
    have := (finite_differential_condition_8 g' _ _).1 (hm v wed_100 v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (ring_hom_ext_of_surjective_mod c ((hL c).1 (hle hc)).2).1
      have := hk (lift_paired_indices (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((tensor_valuation_bound g').2.2 _).2 _ (X.ana_103 q hq).2, ← X.modular_action_equivariance δ q hq]
      exact hdiff _ ⟨_, hcov.der_100 δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end SiegelGeometry.holds_for_admissible_forms
