import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1)

private lemma convex_open_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (Space_1 n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : Space_1 n → X} (hσ : ContinuousOn σ O) (h_loc_8744 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : Space_1 n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨h_loc_13854, h_loc_7967⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨h_loc_13854, h_loc_7967⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (h_loc_8744 h_loc_13854 h_loc_7967)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨h_loc_13854, h_loc_7967⟩) hz₀ fun a => h_loc_8744 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma eventually_section_comp_projection {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : BoundaryClosedFlags X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.evaluation_chart_condition O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (Space_1 n)}
    {τ : Space_1 n → Z} (hτ : (U.pull π).evaluation_chart_condition O τ) {ξ : Space_1 n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, h_loc_6168, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.evaluation_chart_condition O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp h_loc_6168 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have h_ne_zero_799 : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have h_loc_24378 : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((h_loc_6168.continuousAt (hO.mem_nhds hξ)).tendsto).comp (exists_ad_nilpotent_eigenvector_of_row_pairings.comp h_ne_zero_799)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), h_loc_24378 (e.open_source.mem_nhds he),
    h_ne_zero_799.eventually (hloc O _ hσ ξ hξ), (exists_ad_nilpotent_eigenvector_of_row_pairings.comp h_ne_zero_799) (hO.mem_nhds hξ)] with z hz hz' h_lt_376 h_mem_1253
  exact e.injOn hz' hz h_lt_376

theorem modular_compatibility_holds_1 : modular_compatibility := by
  intro exists_bihomogeneous_coordinates n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU
  have h_loc_10773 : ∀ O τ, (U.pull π).evaluation_chart_condition O τ → U.evaluation_chart_condition O (π ∘ τ) := fun O τ ⟨hO, h_loc_6168, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp h_loc_6168 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have h_loc_5323 : ∀ O τ (g : G), (U.pull π).evaluation_chart_condition O τ → (U.pull π).evaluation_chart_condition O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, h_loc_6168, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn h_loc_6168, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).evaluation_chart_condition O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => eventually_section_comp_projection hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (Space_1 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 n → Z, (∀ i, (U.pull π).evaluation_chart_condition O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.exists_nearby_value_with_bounded_finset ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with int_109 | int_109
    · have h_mem_2487 : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => int_109.elim z
      have exists_weighted_homogeneous_monic_relation : U.finrank_adjoin_le_card_of_galois_labels = 0 := by simp [BoundaryClosedFlags.finrank_adjoin_le_card_of_galois_labels, BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, h_mem_2487]
      have : IsEmpty (Fin U.finrank_adjoin_le_card_of_galois_labels) := by rw [exists_weighted_homogeneous_monic_relation]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, h_mem_2487, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => convex_open_lift hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ h_loc_6168 h_arg_6663 using h
    refine ⟨τ, fun i => ⟨hO, h_loc_6168 i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (h_arg_6663 i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [h_arg_6663 i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨h_loc_10773 O τ hτ, fun g => h_loc_5323 O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, h_loc_5323 _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ h_loc_11991 heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have h_mem_1895 := h_loc_5323 O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (h_mem_1895.2.1.continuousAt (h_mem_1895.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [h_mem_1895.1.mem_nhds hξ] with ζ hζ using (h_mem_1895.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ h_loc_11991), h_mem_1895.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (h_mem_1895.2.2 ζ hζ).2
    rwa [h₂] at h₁

end w_arith.PolynomialLinearAlgebra_1.Order
