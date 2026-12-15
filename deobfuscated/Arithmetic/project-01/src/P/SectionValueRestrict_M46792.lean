module

public import P.PeriodPointOpenSetCondition_M48316

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety_1

private theorem top_le_preimage_of_le {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem section_value_restrict {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    sectionValue_1 P V (Y.presheaf.map (homOfLE hVU).op s) = sectionValue_1 P U s := by
  simp only [sectionValue_1, hV, top_le_preimage_of_le P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem section_value_sub {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    sectionValue_1 P U (a - b) = sectionValue_1 P U a - sectionValue_1 P U b := by
  simp only [sectionValue_1, hU, ↓reduceDIte, map_sub]

private theorem section_value_ne_zero {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : sectionValue_1 P U s ≠ 0 := by
  rw [← section_value_restrict P (Y.basicOpen_le s) s hs]
  simp only [sectionValue_1, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end AbelianVariety_1

open AbelianVariety_1 in
public theorem scheme_differential_property : scheme_differential_compatibility := by
  intro hD F _ A σ U t u N M hM parabolic_lie_automorphism_exp_of_nilpotent_ad hN f f' h V hV h_ne_zero_681 hf hf'
  obtain ⟨U₁, hU₁, s₁, rfl, hs₁⟩ := hf
  obtain ⟨U₂, hU₂, s₂, rfl, hs₂⟩ := hf'
  have hx₀ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨_, hU₁.some.2⟩
    ⟨_, hU₂.some.2⟩
  have hg : genericPoint A.toOver.left ∈ U₁ ⊓ U₂ :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff (U₁ ⊓ U₂).isOpen).mpr
      (by simpa using hx₀)
  have e₁ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
    (genericPoint A.toOver.left) hg s₁
  have e₂ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
    (genericPoint A.toOver.left) hg s₂
  by_contra eva_108
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with h_arg_1849
  have hr : r ≠ 0 := by
    intro h0
    apply eva_108
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM parabolic_lie_automorphism_exp_of_nilpotent_ad hN _ ⟨⟨x, hx⟩⟩ V hV h_ne_zero_681
  have h_loc_23649 := top_le_preimage_of_le _ (A.toOver.left.basicOpen_le r) hz
  apply section_value_ne_zero _ r hz
  rw [h_arg_1849, section_value_sub _ h_loc_23649, section_value_restrict _ _ _ h_loc_23649, section_value_restrict _ _ _ h_loc_23649,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end w_arith.AbelianHeights_1
