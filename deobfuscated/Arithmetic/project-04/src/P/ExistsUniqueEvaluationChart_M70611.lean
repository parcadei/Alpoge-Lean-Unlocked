import P.TranscendenceBasisComparison_M67718

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

omit [TopologicalSpace X] in
private theorem ncard_eq_of_bij_on {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem fiber_card_eq_degree (hU : U.radial_contraction_condition) (hc : IsPreconnected {ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : Space_1 n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.exists_nearby_value_with_bounded_finset ξ).ncard = U.finrank_adjoin_le_card_of_galois_labels := by
  have hcont : ContinuousOn (fun ζ => (U.exists_nearby_value_with_bounded_finset ζ).ncard) {ζ : Space_1 n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := exists_ball_evaluation_charts hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.exists_nearby_value_with_bounded_finset ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (ncard_eq_of_bij_on (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.exists_nearby_value_with_bounded_finset ζ).ncard) ⟨(U.exists_nearby_value_with_bounded_finset ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.exists_nearby_value_with_bounded_finset ζ).ncard ≤ (U.exists_nearby_value_with_bounded_finset ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.exists_nearby_value_with_bounded_finset ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem exists_unique_evaluation_chart (hU : U.radial_contraction_condition) {O : Set (Space_1 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.evaluation_chart_condition O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.evaluation_chart_condition O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem exists_local_fiber_enumeration (hU : U.radial_contraction_condition)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.exists_nearby_value_with_bounded_finset ξ).ncard = U.finrank_adjoin_le_card_of_galois_labels) {O : Set (Space_1 n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 n → X,
      (∀ i, U.evaluation_chart_condition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.exists_nearby_value_with_bounded_finset ξ) := by
  obtain ⟨h_loc_13854, h_loc_7967, h₀⟩ : ∃ h_loc_13854, MvPolynomial.eval h_loc_13854 U.Δ ≠ 0 ∧ (O.Nonempty → h_loc_13854 ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 h_loc_13854).to_subtype
  let e : Fin U.finrank_adjoin_le_card_of_galois_labels ≃ U.exists_nearby_value_with_bounded_finset h_loc_13854 := (Finite.equivFinOfCardEq (hd h_loc_13854 h_loc_7967)).symm
  rcases O.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = h_loc_13854 := fun i => (e i).2.2
  choose σ hσ h_le_6533 h_loc_20974 using fun i => exists_unique_evaluation_chart hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ eva_108)
  simp only [hp] at h_le_6533 h_loc_20974
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := exists_unique_evaluation_chart hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ eva_108)).trans (hτ _ (hσ j) hij.symm (h₀ eva_108)).symm
    rw [h_le_6533, h_le_6533] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, h_le_367, -⟩ := exists_unique_evaluation_chart hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ h_loc_13854, hτ.2.2 h_loc_13854 (h₀ eva_108)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at h_le_367
    exact (h_loc_20974 i τ hτ (by rw [hi]) hξ).symm.trans h_le_367

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
