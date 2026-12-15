import P.ExistsUniversalChartOverlap_M96177

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.IntegralSubmodules

open w_arith.IntermediateFieldIndependence_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def UniformTestBounds (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem exists_separating_span_element (hlo_136 : Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : UniformTestBounds V) {v : F} (wed_100 : v ∈ V) (h_le_18 : v ∉ W) :
    ∃ w ∈ exists_universal_chart_overlap Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (exists_universal_chart_overlap Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : exists_universal_chart_overlap Ω F => (u : F))
  have hex : ∃ n, ∃ c : exists_universal_chart_overlap Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : exists_universal_chart_overlap Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact hlo_136 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have h_le_1258 : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, h_le_1258 ▸ wed_100, h_le_1258 ▸ h_le_18⟩
  obtain ⟨c, uniform_point_valuation_bound, h_mem_256, h_loc_17032⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ e : exists_universal_chart_overlap Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he h_mem_1664 => by
    by_contra h_le_6316
    exact Nat.find_min hex he ⟨e, rfl, h_mem_1664, h_le_6316⟩
  obtain ⟨u₀, h_mem_1062⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact h_loc_17032 (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 h_mem_1062
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have h_mem_1614 : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ h_mem_256
  have h_loc_25122 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply h_loc_17032
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, h_mem_1614, h_loc_25122⟩
  intro j σ hj
  have hact : ∀ e : exists_universal_chart_overlap Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : exists_universal_chart_overlap Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have h_loc_3627 : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [h_loc_3627, h, map_zero, sub_zero]
  have h_loc_22623 : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have h_mem_1413 : comb d ∈ V := h_loc_22623 ▸ V.sub_mem (hV j σ hj _ h_mem_1614) h_mem_1614
  have hlt : ∀ e : exists_universal_chart_overlap Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← uniform_point_valuation_bound, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have h_loc_4118 : comb d ∈ W := by
    refine stable_subspace_of_commuting_span d (hlt d u₀ (hbs ▸ h_mem_1062) fun u hu => ?_) h_mem_1413
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [h_loc_3627, hb₁, map_one, sub_self])
  have has_matrix_derivative_at_ratio : d = 0 := by
    by_contra eva_108
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 eva_108
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have h_loc_14017 : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have h_mem_1664 : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem h_mem_1614 (V.smul_mem _ h_mem_1413)
    have h_le_6316 : comb e ∈ W := by
      have h_mem_1156 : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine stable_subspace_of_commuting_span e (hlt e u₁ h_mem_1156 fun u hu => ?_) h_mem_1664
      rw [Finsupp.mem_support_iff] at hu
      have hu' := h_loc_14017 u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply h_loc_25122
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem h_le_6316 (W.smul_mem _ h_loc_4118)
  have : j (comb b) - comb b = 0 := by rw [← h_loc_22623, has_matrix_derivative_at_ratio, map_zero]
  exact sub_eq_zero.1 this

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.IntegralSubmodules
