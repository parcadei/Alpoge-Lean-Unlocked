import P.ExistsOpenEmbeddingAroundFiber_M77721
import P.HomogeneousVanishingComparison_M55559

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : BoundaryClosedFlags X n}

theorem covering_of_ultrafilter_lifting [T2Space V.Ω] (hΔ : V.Δ ≠ 0) (h_mem_2487 : ∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0)
    (hl : IsLocalHomeomorph (V.Ω.domRestrict V.p))
    (hp : ∀ (𝒰 : Ultrafilter X) (η : Space_1 n), V.Ω ∈ 𝒰 → MvPolynomial.eval η V.Δ ≠ 0 → Tendsto V.p 𝒰 (𝓝 η) →
      ∃ x ∈ V.Ω, (𝒰 : Filter X) ≤ 𝓝 x) : V.radial_contraction_condition := by
  have hS := is_open_polynomial_nonvanishing V.Δ
  let F : V.Ω → {ξ : Space_1 n | MvPolynomial.eval ξ V.Δ ≠ 0} := fun x => ⟨V.p x, h_mem_2487 x x.2⟩
  have hF : IsLocalHomeomorph F := IsLocalHomeomorph.of_comp (g := Subtype.val) hl
    hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hl.continuous.subtype_mk _)
  have hP : IsProperMap F := by
    refine isProperMap_iff_ultrafilter_of_t2.2 ⟨hF.continuous, fun 𝒰 η hη => ?_⟩
    obtain ⟨x, hx, hle⟩ := hp (𝒰.map Subtype.val) η (Ultrafilter.mem_map.2 (univ_mem' fun x => x.2)) η.2
      (tendsto_map' ((continuous_subtype_val.tendsto η).comp hη))
    exact ⟨⟨x, hx⟩, by rw [nhds_subtype]; exact map_le_iff_le_comap.1 hle⟩
  have hfin : ∀ η, (F ⁻¹' {η}).Finite := fun η => (hP.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph F subset_rfl fun e _ => (hF e).imp fun φ h => ⟨h.1, h.2.symm⟩)
  refine ⟨hΔ, h_mem_2487, .of_isCoveringMap_subtype hS (fun x => h_mem_2487 x x.2) (isCoveringMap_iff_isCoveringMapOn_univ.2
    (hP.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun η _ => hfin η) hF.isLocalHomeomorphOn)), fun ξ => ?_⟩
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · exact finite_empty.subset fun x hx => h_mem_2487 x hx.1 (by rw [show V.p x = ξ from hx.2, hξ])
  · exact ((hfin ⟨ξ, hξ⟩).image Subtype.val).subset fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2, rfl⟩

theorem exists_limit_of_bounded_projection (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (𝒰 : Ultrafilter X) {R c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in 𝒰, x ∈ U.Ω ∧ ‖U.p x‖ ≤ R ∧ c ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖) :
    ∃ x ∈ U.Ω, (𝒰 : Filter X) ≤ 𝓝[U.Ω] x := by
  obtain ⟨ξ, -, hξ⟩ := (isCompact_closedBall (0 : Space_1 n) R).ultrafilter_le_nhds (𝒰.map U.p)
    (le_principal_iff.2 (h.mono fun x hx => mem_closedBall_zero_iff.2 hx.2.1))
  have ht : Tendsto U.p 𝒰 (𝓝 ξ) := hξ
  have hΔ : MvPolynomial.eval ξ U.Δ ≠ 0 := norm_pos_iff.1 (hc.trans_le (ge_of_tendsto
    (((differentiable_mv_polynomial_eval U.Δ).continuous.norm.tendsto ξ).comp ht) (h.mono fun x hx => hx.2.2)))
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_local_evaluation_charts sh hU hΔ
  have he : ∀ᶠ x in 𝒰, ∃ i, σ i (U.p x) = x := by
    filter_upwards [h, ht.eventually (ball_mem_nhds ξ hr)] with x hx hx'
    obtain ⟨i, -, hi⟩ := (hb _ hx').surjOn (show x ∈ U.exists_nearby_value_with_bounded_finset (U.p x) from ⟨hx.1, rfl⟩)
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 he
  refine ⟨σ i ξ, ((hσ i).2.2 ξ (mem_ball_self hr)).1, ?_⟩
  rw [← map_nhds_chart sh hU (hσ i) (mem_ball_self hr)]
  exact tendsto_id'.1 ((tendsto_map.comp ht).congr' hi)

private theorem uniform_bound_of_eval_growth {D : MvPolynomial (Fin n) ℂ} {η : Space_1 n} (hη : MvPolynomial.eval η D ≠ 0)
    (C : ℝ) (M : ℕ) :
    ∃ B > (0 : ℝ), ∀ᶠ t in 𝓝 η, ∀ s : ℝ, ‖MvPolynomial.eval t D‖ * s ≤ C * (1 + exists_bounded_radical_certificate t) ^ M → s ≤ B := by
  have hD := (differentiable_mv_polynomial_eval D).continuous
  have hq : ContinuousAt (fun t : Space_1 n => C * (1 + exists_bounded_radical_certificate t) ^ M / ‖MvPolynomial.eval t D‖) η :=
    (continuous_const.mul ((continuous_const.add continuous_complex_coordinate_function).pow M)).continuousAt.div hD.norm.continuousAt
      (norm_ne_zero_iff.2 hη)
  refine ⟨max 1 (C * (1 + exists_bounded_radical_certificate η) ^ M / ‖MvPolynomial.eval η D‖ + 1), lt_max_of_lt_left one_pos, ?_⟩
  filter_upwards [hq.eventually (gt_mem_nhds (lt_add_one _)), (is_open_polynomial_nonvanishing D).mem_nhds hη] with t h₁ h₂ s hs
  exact le_max_of_le_right (((le_div_iff₀' (norm_pos_iff.2 h₂)).2 hs).trans h₁.le)

theorem continuous_parametrization_off_discriminant (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) {H : X → ℂ} (hH : U.DifferentiablePointGerm H) (hΔ : V.Δ ≠ 0)
    (h_mem_2487 : V.Ω = {x ∈ U.Ω | H x ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0})
    (hc : ∀ x ∈ U.Ω, H x ≠ 0 → ContinuousWithinAt V.p U.Ω x) (hl : IsLocalHomeomorph (V.Ω.domRestrict V.p))
    {C : ℝ} {M : ℕ} (hb : ∀ x ∈ V.Ω, valuation_subring_derivation_family_condition U H V.Δ C M (V.p x) x) : V.radial_contraction_condition := by
  have hm : ∀ x, x ∈ V.Ω ↔ x ∈ U.Ω ∧ H x ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0 := Set.ext_iff.1 h_mem_2487
  have := ContinuousMeasureBounds.t_two_space_of_radial_contraction hU
  have : T2Space V.Ω := (IsEmbedding.inclusion fun x hx => ((hm x).1 hx).1).t2Space
  refine covering_of_ultrafilter_lifting hΔ (fun x hx => ((hm x).1 hx).2.2) hl fun 𝒰 η hV hη ht => ?_
  obtain ⟨B, hB, hle⟩ := uniform_bound_of_eval_growth hη C M
  have hinv : ∀ a : ℂ, a ≠ 0 → ‖a⁻¹‖ ≤ B → B⁻¹ ≤ ‖a‖ := fun a ha h =>
    inv_le_of_inv_le₀ (norm_pos_iff.2 ha) (norm_inv a ▸ h)
  have he : ∀ᶠ x in 𝒰, (x ∈ U.Ω ∧ ‖U.p x‖ ≤ B ∧ B⁻¹ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖) ∧ B⁻¹ ≤ ‖H x‖ := by
    filter_upwards [hV, ht.eventually hle] with x hx h
    obtain ⟨h₁, h₂, h₃⟩ := hb x hx
    exact ⟨⟨((hm x).1 hx).1, (pi_norm_le_iff_of_nonneg hB.le).2 fun j => h _ (h₁ j),
      hinv _ (hU.2.1 x ((hm x).1 hx).1) (h _ h₂)⟩, hinv _ ((hm x).1 hx).2.1 (h _ h₃)⟩
  obtain ⟨x, hx, hlim⟩ := exists_limit_of_bounded_projection sh hU 𝒰 (inv_pos.2 hB) (he.mono fun x hx => hx.1)
  have h_loc_107 : H x ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hB).trans_le (ge_of_tendsto
    (((sh n X U hU).2.2.2.2.2.1 H hH x hx).norm.tendsto.mono_left hlim) (he.mono fun x hx => hx.2)))
  have hp : V.p x = η := tendsto_nhds_unique ((hc x hx h_loc_107).tendsto.mono_left hlim) ht
  exact ⟨x, (hm x).2 ⟨hx, h_loc_107, hp ▸ hη⟩, hlim.trans nhdsWithin_le_nhds⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
