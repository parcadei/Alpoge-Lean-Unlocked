import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem valuation_extension_law_1 : valued_extension_of_normal_level_subgroup := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, h_loc_6318⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : AbsoluteValueExtensionPoint L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ affine_relation_bifiltration_transfer b.1 (S : Set Y) p.2
  have hμA : is_bounded_subspace μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => affine_relation_bifiltration_transfer b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have hlo_100 := ((hB.2.degree L Ω t ht (Y × Y) Y Y).derivation_ratio_eq_shift μ g (U.prod W) hμA).1
  have h_loc_5653 : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : AbsoluteValueExtensionPoint L t, affine_relation_bifiltration_transfer b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (h_loc_6318 b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → exists_factor_cyclic_quotient (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => exists_factor_cyclic_quotient (μ b) g (U.prod W), (U.prod W).map g, hlo_100, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [h_loc_5653]; positivity) ?_)
    refine (h_loc_6318 b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have h_loc_3002 : PeriodPairCorrespondence b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, wed_100, h_loc_6259, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).period_pair_map (μ b) g (U.prod W) h_loc_3002).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨h_loc_14326, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, h_le_18⟩ := Submodule.mem_prod.1 wed_100
    obtain ⟨c, hc, hcs⟩ := (h_loc_6318 b v.2 h_le_18 1).1 hga
    exact ⟨v.1, hvU, h_loc_14326, c, hc, by rw [← h_loc_6259, hg, hcs]⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
