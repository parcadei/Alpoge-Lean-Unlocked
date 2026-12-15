module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module

namespace section_frame_local_dedekind_condition

variable {E H : Type} [Field E] [Algebra base_field E] [AddCommGroup H] (Θ : AdditiveFieldAction E H)

private theorem zero_action_apply : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.period_condition_add 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem theta_t_add (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.period_condition_add a b)

private theorem translation_neg (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← theta_t_add, neg_add_cancel, zero_action_apply])

private theorem eq_of_action_eq : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, theta_t_add, translation_neg, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def subgroup_of_field_automorphisms (G : AddSubgroup H) : Subgroup (E ≃ₐ[base_field] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [theta_t_add]⟩
  one_mem' := ⟨0, by simp [zero_action_apply]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [translation_neg]⟩

private theorem mem_automorphism_image_iff {G : AddSubgroup H} {σ : E ≃ₐ[base_field] E} :
    σ ∈ subgroup_of_field_automorphisms Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def translation_subgroup_equiv (G : AddSubgroup H) : G ≃ subgroup_of_field_automorphisms Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (mem_automorphism_image_iff Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (eq_of_action_eq Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (mem_automorphism_image_iff Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem mem_fixed_subfield_iff_forall_action_eq {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (subgroup_of_field_automorphisms Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (subgroup_of_field_automorphisms Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((mem_automorphism_image_iff Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (mem_automorphism_image_iff Θ).mp hσ
    exact h a ha

private theorem finrank_fixed_field_eq_card [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (subgroup_of_field_automorphisms Θ G) E) E = Nat.card G := by
  have : Finite (subgroup_of_field_automorphisms Θ G) := Finite.of_equiv G (translation_subgroup_equiv Θ G)
  have := Fintype.ofFinite (subgroup_of_field_automorphisms Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (translation_subgroup_equiv Θ G).symm]

private theorem finrank_eq_subgroup_card [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (h_le_5530 : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (subgroup_of_field_automorphisms Θ G) E := fun x =>
    (mem_fixed_subfield_iff_forall_action_eq Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (subgroup_of_field_automorphisms Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((mem_fixed_subfield_iff_forall_action_eq Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_le_5530]; rfl),
    finrank_fixed_field_eq_card]

end section_frame_local_dedekind_condition

open section_frame_local_dedekind_condition in
public theorem fixed_field_criterion : admissibility_structural_hypothesis := by
  unfold admissibility_structural_hypothesis section_frame_local_dedekind_condition additive_field_action_principle
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (subgroup_of_field_automorphisms Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((mem_automorphism_image_iff Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (mem_automorphism_image_iff Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := finrank_eq_subgroup_card Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := finrank_eq_subgroup_card Θ j'.toRingHom rfl hj'
    have h_loc_3154 := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h_lt_1150 : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at h_loc_3154
      exact Nat.eq_of_mul_eq_mul_right hpos h_loc_3154
    have h_lt_1325 : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ h_lt_1325), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.period_condition_add, add_comm, Θ.period_condition_add, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.period_condition_add, add_neg_cancel, zero_action_apply, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end w_arith.AbelianHeights_1.Dual
