import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Opens

theorem range_eq_univ_of_contains_sigma_ranges {ι : Type u} (A : ι → Scheme.{u})
    (W : (∐ A).Opens)
    (hW : ∀ j : ι, Set.range (Sigma.ι A j).base ⊆ Set.range W.ι.base) :
    Set.range W.ι.base = Set.univ := by
  have hsplit :
      (Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)) ≫ W.ι = 𝟙 (∐ A) := by
    refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun j => ?_
    simp [IsOpenImmersion.lift_fac]
  refine Set.eq_univ_of_forall fun x => ?_
  refine ⟨(Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)).base x, ?_⟩
  simpa using congrArg (fun f : (∐ A) ⟶ (∐ A) => f.base x) hsplit

end AlgebraicGeometry.Scheme.Opens

namespace SchemeGeometry_7

theorem right_injection_range_equals_left_complement (X Y : Scheme.{u}) :
    Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base
      = (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr ..
  exact h.compl_eq.symm

theorem is_closed_range_coprod_inl (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr X Y
  have hopen : IsOpen (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) :=
    (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range
  rw [← isOpen_compl_iff, h.compl_eq]
  exact hopen

private theorem is_open_range_coprod_inl (X Y : Scheme.{u}) :
    IsOpen (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) :=
  (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range

theorem is_closed_range_coprod_inr (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := by
  rw [right_injection_range_equals_left_complement X Y, isClosed_compl_iff]
  exact is_open_range_coprod_inl X Y

instance closed_immersion_coprod_inl (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    is_closed_range_coprod_inl X Y⟩

instance closed_immersion_coprod_inr (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    is_closed_range_coprod_inr X Y⟩

private theorem closed_embedding_coprod_inl (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
  ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, is_closed_range_coprod_inl X Y⟩

instance quasi_compact_coprod_inl (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (closed_embedding_coprod_inl X Y).isCompact_preimage hU

private theorem closed_embedding_coprod_inr (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
  ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, is_closed_range_coprod_inr X Y⟩

instance quasi_compact_coprod_inr (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (closed_embedding_coprod_inr X Y).isCompact_preimage hU

section Indexed

variable {ι : Type u} (X : ι → Scheme.{u}) [HasCoproduct X]

theorem sigma_inclusions_ne {i j : ι} (hij : i ≠ j) (x : ↥(X i)) (y : ↥(X j)) :
    (Sigma.ι X i).base x ≠ (Sigma.ι X j).base y := by
  intro h
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff X i j x y).mp h))

private def coproduct_open {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y] : (∐ Y).Opens :=
  ⟨⋃ i, Set.range ⇑(Sigma.ι Y i).base,
    isOpen_iUnion fun i => (Sigma.ι Y i).isOpenEmbedding.isOpen_range⟩

private theorem sigma_inclusion_range_subset {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (i : κ) : Set.range ⇑(Sigma.ι Y i).base ⊆ Set.range ⇑(coproduct_open Y).ι.base := by
  rw [Scheme.Opens.range_ι]
  intro z hz
  show z ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

private theorem surjective_base_of_section {A B : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ A)
    (hgh : g ≫ h = 𝟙 A) : Function.Surjective ⇑h.base := by
  intro x
  refine ⟨g.base x, ?_⟩
  have h1 := congrArg (fun m : A ⟶ A => m.base x) hgh
  simpa using h1

private theorem exists_coproduct_preimage {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (x : ↥(∐ Y)) : ∃ (i : κ) (y : ↥(Y i)), (Sigma.ι Y i).base y = x := by
  have local_valuation_transfer_of_variable_family : (Sigma.desc fun i =>
      IsOpenImmersion.lift (coproduct_open Y).ι (Sigma.ι Y i) (sigma_inclusion_range_subset Y i)) ≫
        (coproduct_open Y).ι = 𝟙 (∐ Y) := by
    apply Sigma.hom_ext
    intro i
    have hfac := IsOpenImmersion.lift_fac (coproduct_open Y).ι (Sigma.ι Y i)
      (sigma_inclusion_range_subset Y i)
    simp [hfac]
  obtain ⟨w, hw⟩ := surjective_base_of_section _ _ local_valuation_transfer_of_variable_family x
  have hmem : x ∈ Set.range ⇑(coproduct_open Y).ι.base := ⟨w, hw⟩
  rw [Scheme.Opens.range_ι] at hmem
  have h_mem_378 : x ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base := hmem
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h_mem_378
  exact ⟨i, y, hy⟩

theorem sigma_inclusion_range_closed (j : ι) : IsClosed (Set.range ⇑(Sigma.ι X j).base) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [Set.mem_compl_iff] at hx
  obtain ⟨i, y, rfl⟩ := exists_coproduct_preimage X x
  have hij : i ≠ j := by
    intro h
    subst h
    exact hx ⟨y, rfl⟩
  refine ⟨Set.range ⇑(Sigma.ι X i).base, ?_,
    (Sigma.ι X i).isOpenEmbedding.isOpen_range, Set.mem_range_self y⟩
  intro u hu
  obtain ⟨z, rfl⟩ := hu
  rw [Set.mem_compl_iff]
  intro hmem
  obtain ⟨w, hw⟩ := hmem
  exact sigma_inclusions_ne X hij z w hw.symm

theorem is_closed_immersion_sigma_inclusion (j : ι) : IsClosedImmersion (Sigma.ι X j) := by
  constructor
  exact ⟨(Sigma.ι X j).isOpenEmbedding.toIsEmbedding, sigma_inclusion_range_closed X j⟩

instance closed_immersion_sigma_inclusion (j : ι) : IsClosedImmersion (Sigma.ι X j) :=
  is_closed_immersion_sigma_inclusion X j

private theorem closed_embedding_sigma_of_closed_range {κ : Type u} (Y : κ → Scheme.{u})
    [HasCoproduct Y] (j : κ) (hc : IsClosed (Set.range ⇑(Sigma.ι Y j).base)) :
    Topology.IsClosedEmbedding ⇑(Sigma.ι Y j).base :=
  ⟨(Sigma.ι Y j).isOpenEmbedding.toIsEmbedding, hc⟩

theorem quasi_compact_sigma_inclusion_1 (j : ι) : QuasiCompact (Sigma.ι X j) := by
  constructor
  intro U _ hU
  exact (closed_embedding_sigma_of_closed_range X j (sigma_inclusion_range_closed X j)).isCompact_preimage hU

instance quasi_compact_sigma_inclusion (j : ι) : QuasiCompact (Sigma.ι X j) :=
  quasi_compact_sigma_inclusion_1 X j

end Indexed

end SchemeGeometry_7
