import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1)

variable {n : ℕ}

private theorem convex_open_lift {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space_1 n)} (hO : Convex ℝ O) {f : Space_1 n → B}
    (hf : ContinuousOn f O) (pairing_sub_left : MapsTo f O s) {h_loc_4676 : Space_1 n} (h₀ : h_loc_4676 ∈ O) {e₀ : E} (he : p e₀ = f h_loc_4676) :
    ∃ g : Space_1 n → E, ContinuousOn g O ∧ g h_loc_4676 = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨h_loc_4676, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨h_loc_4676, h₀⟩) he (fun a => pairing_sub_left a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem continuous_lift_comparison {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (Space_1 n)} (hO : Convex ℝ O) {g₁ g₂ : Space_1 n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : Space_1 n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem polynomial_differential_continuity_1 : differentiable_chart_condition_1 := by
  intro hconn n d e X X' _ _ V y π O ι Y h_loc_4676 z₀ hcov hlift hO hconv h_exists_69 hY h_arg_4965 h_loc_21639 h_loc_20836 hz₀
  obtain ⟨E, κ, hκ, h_loc_11424, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have h_loc_12522 : IsOpen O' := h_exists_69.1
  have h_subset_106 : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => h_loc_20836 (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : h_loc_4676 ∈ O' := ⟨h_loc_21639, h_loc_20836⟩
  have h_loc_14519 : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (h_arg_4965 ζ h.1).2 h.2
  obtain ⟨Ŷ, h_arg_4565, h_arg_2722, h_arg_6107⟩ := convex_open_lift E.covering hconv hY (fun ζ hζ => (h_arg_4965 ζ hζ).1) h_loc_21639
    (e₀ := κ z₀) (by rw [h_loc_11424, hz₀, h_loc_14519 h_loc_4676 h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : Space_1 n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_mem_2136⟩ := Metric.isOpen_iff.1 h_loc_12522 ζ₁ hζ₁
    refine ⟨r, hr, h_mem_2136, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, h_cont_80, h_lt_1193, hσ⟩ := convex_open_lift hcov.1 (convex_ball ζ₁ r) (h_exists_69.2.1.mono h_mem_2136)
      (fun ζ hζ => (h_exists_69.2.2 ζ (h_mem_2136 hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine continuous_lift_comparison E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn h_cont_80)
        (h_arg_4565.mono (h_mem_2136.trans h_subset_106)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [h_lt_1193, hκ₂])
      · rw [h_loc_11424, hσ ζ hζ, ← h_loc_14519 ζ (h_mem_2136 hζ)]
        exact (h_arg_4965 ζ (h_subset_106 (h_mem_2136 hζ))).1
      · rw [h_loc_11424, hσ ζ hζ, h_arg_6107 ζ (h_subset_106 (h_mem_2136 hζ)), h_loc_14519 ζ (h_mem_2136 hζ)]
    exact ⟨σ, h_cont_80, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have h_le_7551 : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have h_mem_2040 : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨h_loc_4676, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := h_le_7551 h_loc_4676 h₀'
      exact h ⟨h_loc_4676, mem_ball_self hr, z₀, hz₀, h_arg_2722.symm⟩
    · rintro ζ ⟨nonvanishing_on_closed_ball_of_frequently, hζ⟩
      obtain ⟨r, hr, h⟩ := h_le_7551 ζ hζ
      obtain ⟨ζ₂, h_arg_1057, hζ₂⟩ := Metric.mem_closure_iff.1 nonvanishing_on_closed_ball_of_frequently r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset h_arg_1057⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (h_mem_2040 h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : Space_1 n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have h_loc_6168 : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_mem_2136, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, h_cont_80, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have exi_115 : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (h_mem_2136 hζ)).1 (hτ ζ (h_mem_2136 hζ)).2
    exact ((h_cont_80.continuousAt (ball_mem_nhds ζ₁ hr)).congr exi_115).continuousWithinAt
  refine ⟨τ, ⟨h_loc_12522, h_loc_6168, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have h_loc_19928 := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [h_loc_19928]
      exact (h_exists_69.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [h_loc_19928]
      exact (h_exists_69.2.2 ξ hξ).2
  · exact huniq h_loc_4676 _ _ (hτ h_loc_4676 h₀').1 (hτ h_loc_4676 h₀').2 hz₀ h_arg_2722.symm

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
