import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

theorem valuation_independence_bound : valuation_norm_condition_7 := by
  intro k h_loc_7295 L Ω F _ _ _ _ _ _ t hB C N ν W h_loc_12504 h_loc_22492 hG
  have hM := k.valuation_matrix_of_block_normal_form hB
  obtain ⟨b₀⟩ := k.exists_weighted_extension hB
  obtain ⟨r, e, hlo_136, h_loc_1051⟩ := h_loc_12504 b₀
  have hli : LinearIndependent Ω e := h_loc_1051.integral_extension_map
  have h_le_6316 : ∀ i, e i ∈ W := fun i => hlo_136 ▸ Submodule.subset_span ⟨i, rfl⟩
  choose UnitRatioConditions h_le_2560 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (UnitRatioConditions i).1 := fun i => (UnitRatioConditions i).2
  let N' : IterateUpperBound L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (UnitRatioConditions i).1, inferInstance⟩
  refine ⟨h_loc_12504, N', r, e, hlo_136, ?_, ?_⟩
  · intro γ b b' h_cont_63 a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have h_mem_131 : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have h_loc_13368 : b.TranslatedFrame γ' b' := fun c => by rw [hγ']; exact h_cont_63 c
    have h_loc_4956 : ∀ i, C.ρ γ' (e i) = e i := fun i => h_le_2560 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (UnitRatioConditions j).1) i).trans le_sup_right : (UnitRatioConditions i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, h_loc_4956, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_le_6316 i)
    have h := h_loc_22492 γ' b b' h_mem_131 h_loc_13368 _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (h_loc_7295 L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, h_loc_11341⟩, hw'⟩ := hab b hb
    intro a'
    rw [h_loc_11341 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_le_6316 i))]
    exact hw' w hw a'

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
