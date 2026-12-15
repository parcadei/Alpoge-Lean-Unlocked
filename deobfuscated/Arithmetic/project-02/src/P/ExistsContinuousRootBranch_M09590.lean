import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomial_1

variable {k d : ℕ}

theorem exists_continuous_root_branch (hP : IndexedResidueComparison) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) {T₀ y₀ : ℂ}
    (hs : (u.F T₀).Separable) (hr : (u.F T₀).IsRoot y₀) :
    ∃ g : ℂ → ℂ, ∃ ε > 0, ContinuousOn g (ball T₀ ε) ∧ g T₀ = y₀ ∧
      (∀ T ∈ ball T₀ ε, (u.F T).IsRoot (g T)) ∧
      ∀ᶠ z in 𝓝 (T₀, y₀), (u.F z.1).IsRoot z.2 → z.2 = g z.1 := by
  classical
  obtain ⟨hcov, -⟩ := hP k d hk
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hcov (u, T₀) hs
  let e₀ : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u, T₀), y₀), hr⟩
  have he₀ : e₀ ∈ (fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hxU
  set i₁ := (H ⟨e₀, he₀⟩).2 with hi₁
  set V : Set ℂ := {T | (u, T) ∈ U} with h_arg_11849
  have hV : IsOpen V := hU.preimage (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨ε, hε, h_mem_244⟩ := Metric.isOpen_iff.mp hV T₀ hxU
  let sec : ℂ → {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := fun T =>
    if hT : (u, T) ∈ U then (H.symm (⟨(u, T), hT⟩, i₁)).1 else e₀
  have h_loc_2874 : ∀ T (hT : (u, T) ∈ U), sec T = (H.symm (⟨(u, T), hT⟩, i₁)).1 := fun T hT => by simp [sec, hT]
  have h_mem_932 : ∀ T, (u, T) ∈ U → (sec T).1.1 = (u, T) := by
    intro T hT
    rw [h_loc_2874 T hT]
    have := hH (H.symm (⟨(u, T), hT⟩, i₁))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_loc_11088 : H.symm (⟨(u, T₀), hxU⟩, i₁) = ⟨e₀, he₀⟩ := by
    apply H.injective
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (hH ⟨e₀, he₀⟩).symm
  refine ⟨fun T => (sec T).1.2, ε, hε, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun T => (sec T).1.2) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : V.domRestrict (fun T => (sec T).1.2) =
          fun T : V => ((H.symm (⟨(u, T.1), T.2⟩, i₁)).1).1.2 := by
        funext T
        simp only [Set.domRestrict_apply]
        rw [h_loc_2874 T.1 T.2]
      rw [this]
      fun_prop
    exact hc.mono h_mem_244
  · show (sec T₀).1.2 = y₀
    rw [h_loc_2874 T₀ hxU, h_loc_11088]
  · intro T hT
    have h1 := (sec T).2
    rw [h_mem_932 T (h_mem_244 hT)] at h1
    exact h1
  · set W : Set ((fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U) :=
      {e | (H e).2 = i₁} with h_arg_5154
    have hW : IsOpen W := (isOpen_discrete {i₁}).preimage (continuous_snd.comp H.continuous)
    have hW' : IsOpen (Subtype.val '' W) := hpU.isOpenMap_subtype_val W hW
    obtain ⟨N, hN, h_loc_12515⟩ := isOpen_induced_iff.mp hW'
    have h_mem_1083 : e₀ ∈ Subtype.val '' W := ⟨⟨e₀, he₀⟩, rfl, rfl⟩
    have hN₀ : ((u, T₀), y₀) ∈ N := by
      rw [← h_loc_12515] at h_mem_1083
      exact h_mem_1083
    have hφ : Continuous fun z : ℂ × ℂ => ((u, z.1), z.2) := by fun_prop
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (hN.mem_nhds hN₀)] with z hz scaled_root_bound
    have hz' : (⟨((u, z.1), z.2), scaled_root_bound⟩ : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2})
        ∈ Subtype.val '' W := by
      rw [← h_loc_12515]
      exact hz
    obtain ⟨e', h_mem_2401, lie_bracket_eq_zero_of_ne⟩ := hz'
    have hU' : (u, z.1) ∈ U := by
      have := e'.2
      simp only [Set.mem_preimage] at this
      rw [lie_bracket_eq_zero_of_ne] at this
      exact this
    have h_loc_4296 : H e' = (⟨(u, z.1), hU'⟩, i₁) := by
      refine Prod.ext (Subtype.ext ?_) h_mem_2401
      rw [hH e', lie_bracket_eq_zero_of_ne]
    have : sec z.1 = ⟨((u, z.1), z.2), scaled_root_bound⟩ := by
      rw [h_loc_2874 z.1 hU', ← h_loc_4296, Homeomorph.symm_apply_apply, lie_bracket_eq_zero_of_ne]
    show z.2 = (sec z.1).1.2
    rw [this]

theorem analytic_root_comparison (hP : IndexedResidueComparison) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) {P : Set ℂ}
    (hPc : IsPreconnected P) (hreg : ∀ T ∈ P, (u.F T).Separable) {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ P) (h₂ : ContinuousOn g₂ P) (r₁ : ∀ T ∈ P, (u.F T).IsRoot (g₁ T))
    (r₂ : ∀ T ∈ P, (u.F T).IsRoot (g₂ T)) {T₀ : ℂ} (hT₀ : T₀ ∈ P) (he : g₁ T₀ = g₂ T₀) :
    EqOn g₁ g₂ P := by
  classical
  have key : ∀ T ∈ P, ∀ᶠ T' in 𝓝[P] T, (g₁ T' = g₂ T' ↔ g₁ T = g₂ T) := by
    intro T hT
    by_cases he : g₁ T = g₂ T
    · obtain ⟨g, ε, -, -, -, -, hg⟩ := exists_continuous_root_branch hP hk u (hreg T hT) (r₁ T hT)
      have c₁ : Tendsto (fun T' => (T', g₁ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) :=
        (continuousWithinAt_id.prodMk (h₁ T hT)).tendsto
      have c₂ : Tendsto (fun T' => (T', g₂ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) := by
        rw [he]
        exact (continuousWithinAt_id.prodMk (h₂ T hT)).tendsto
      filter_upwards [c₁.eventually hg, c₂.eventually hg, self_mem_nhdsWithin] with T' e₁ e₂ hT'
      simp only [he, iff_true]
      rw [e₁ (r₁ T' hT'), e₂ (r₂ T' hT')]
    · have eva_108 : ∀ᶠ T' in 𝓝[P] T, g₁ T' ≠ g₂ T' :=
        ((h₁ T hT).prodMk (h₂ T hT)).tendsto.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
      filter_upwards [eva_108] with T' hT'
      simp only [hT', he]
  have hf : ContinuousOn (fun T => decide (g₁ T = g₂ T)) P := by
    intro T hT
    unfold ContinuousWithinAt
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [key T hT] with T' hT'
    exact decide_eq_decide.mpr hT'
  intro T hT
  have := hPc.constant hf hT hT₀
  simpa [he] using this

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomial_1
