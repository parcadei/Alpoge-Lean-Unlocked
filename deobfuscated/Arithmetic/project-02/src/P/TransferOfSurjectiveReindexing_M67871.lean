import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

namespace ValuationBaseChange

open Filter IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem transfer_of_surjective_reindexing (i : K →+* Ω) (b : AbsoluteValueExtensionPoint L t) (a : K) :
    (⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ : supported_on K).v ((⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ : supported_on K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem directional_estimate_change_basis (i : K →+* Ω) (S : Finset K) (b b' : AbsoluteValueExtensionPoint L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S = supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ : supported_on K).v ((⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ : supported_on K).φ a)) =
    ⨆ a : S, (⟨Ω, i, measure_estimate_of_continuous_graph b'.1⟩ : supported_on K).v ((⟨Ω, i, measure_estimate_of_continuous_graph b'.1⟩ : supported_on K).φ a)
  congr 1
  funext a
  rw [transfer_of_surjective_reindexing, transfer_of_surjective_reindexing, h a a.2]

theorem eventually_trivial_on_finite_set (hM : ValuationActionHypotheses L t) (i : K →+* Ω) (S : Finset K) :
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem valuation_action_estimate (hM : ValuationActionHypotheses L t) (hU : radial_contraction_valuation_extension_condition) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : Isn_100 fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) = Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b'.1⟩ S)
    rw [directional_estimate_change_basis i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := eventually_trivial_on_finite_set hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have dedekind_valuation := (hU K S S).1 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩
    obtain ⟨a, ha, he⟩ := dedekind_valuation.2.2.2.2 ⟨s, hs⟩
    have hle := dedekind_valuation.2.2.1 s hs
    rw [transfer_of_surjective_reindexing, h1 s hs hs0, he, transfer_of_surjective_reindexing] at hle
    have hsup : supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S = 1 := by
      rw [he, transfer_of_surjective_reindexing]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem valuation_coe_pos_of_ne_zero (i : K →+* Ω) (b : AbsoluteValueExtensionPoint L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem directional_estimate_basis_independent (hU : radial_contraction_valuation_extension_condition) (i : K →+* Ω) (b : AbsoluteValueExtensionPoint L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (ValuativeSubspaces.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) - eta_100 (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have eva_108 : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : ValuativeSubspaces.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold ValuativeSubspaces.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ eva_108 fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 eva_108
      rw [he, transfer_of_surjective_reindexing]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (holds_of_eventually_generic i (hU K ({s⁻¹} : Finset K) S).2 (measure_estimate_of_continuous_graph b.1)).1
  have bounded_field_representation_one := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩).2.2.2.1 s⁻¹
  rw [transfer_of_surjective_reindexing] at bounded_field_representation_one
  have hpos : 0 < supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩).2.2.1 s hs
    rw [transfer_of_surjective_reindexing] at this
    exact lt_of_lt_of_le (valuation_coe_pos_of_ne_zero i b hs0) this
  rw [hsize, hcoe, hmul, bounded_field_representation_one, Real.log_mul (valuation_coe_pos_of_ne_zero i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold eta_100
  ring

theorem valuation_matrix_of_block_normal_form (hA : ValuationNormMeanHypotheses) (hU : radial_contraction_valuation_extension_condition) : exists_valued_linear_form_bounds := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨valuation_action_estimate hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, exi_115⟩ := hf
    have he : (fun b : AbsoluteValueExtensionPoint L t => f ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) = fun b =>
        Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) - Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T) :=
      funext fun b => holds_of_eventually_generic i exi_115 (measure_estimate_of_continuous_graph b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (valuation_action_estimate hM hU i S hS)
      (valuation_action_estimate hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, h_ne_zero_999⟩ := hM.product _ hs'
    have hφ : Isn_100 fun b : AbsoluteValueExtensionPoint L t =>
        Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) - eta_100 (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (valuation_action_estimate hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S)) =
        (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) - eta_100 (b.1 (i s⁻¹))) +
          fun b => eta_100 (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.valuation_extension_condition_77.add _ _ hφ hψ, h_ne_zero_999, add_zero]
    unfold ValuativeSubspaces.ht
    congr 1
    funext b
    exact (directional_estimate_basis_independent hU i b S hs hs0).symm

end ValuationBaseChange

theorem absolute_value_extension_bound_9 : valuation_normalization_condition_4 := fun hA hU => ValuationBaseChange.valuation_matrix_of_block_normal_form hA hU

end w_arith.ValuedFieldExtensions_5.RingExpr
