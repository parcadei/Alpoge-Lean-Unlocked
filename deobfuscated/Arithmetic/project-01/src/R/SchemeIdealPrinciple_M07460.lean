import Mathlib
import R.ComapSupportComplementEqTop_M17303
import R.IrreducibleComponentNotSubsetSupport_M07676
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeTowerOver_M88987
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def scheme_resolution_hypothesis : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), ideal_sheaf_condition_3 D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem scheme_ideal_principle : scheme_resolution_hypothesis.{u} :=
  fun _ _ hD _ hC => hD.irreducible_component_not_subset_support hC

theorem admissible_center_comap_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : is_admissible_center I) : is_admissible_center (I.comap f.hom) :=
  SchemeResolution.admissible_center_comap_iso_1 f I h

private theorem preirreducible_inter_open {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW h_ne_zero_681 h_loc_8593
  obtain ⟨a, h_arg_12060, h_subset_92⟩ := h_ne_zero_681
  obtain ⟨b, h_arg_10372, h_loc_25122⟩ := h_loc_8593
  obtain ⟨x, h_loc_6446, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, h_arg_12060.1, h_subset_92, h_arg_12060.2⟩ ⟨b, h_arg_10372.1, h_loc_25122, h_arg_10372.2⟩
  exact ⟨x, ⟨h_loc_6446, hx1.2⟩, hx1.1, hx2.1⟩

private theorem is_preirreducible_subtype_preimage {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ h_loc_11790 h_loc_12713 h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp h_loc_11790
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp h_loc_12713
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem preirreducible_of_continuous_section {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (mem_bot_of_is_algebraic : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (h_mem_825 : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have h_loc_18062 : IsIrreducible C := hC.1
  have h_loc_3359 : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have h_loc_8593 : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, h_mem_825⟩
  have h_irred_26 : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨h_loc_8593, preirreducible_inter_open h_loc_18062.2 h_loc_3359⟩
  have h_irred_7 : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := h_irred_26.image f hf.continuousOn
  obtain ⟨T, hT, h_mem_2282⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h_irred_7
  have h_irred_5 : IsIrreducible T := hT.1
  have h_mem_2275 : f x₀ ∈ T := h_mem_2282 ⟨x₀, ⟨hx₀, h_mem_825⟩, rfl⟩
  have h_loc_22759 : (T ∩ Uc).Nonempty := ⟨f x₀, h_mem_2275, h_mem_825⟩
  have h_irred_38 : IsIrreducible (T ∩ Uc) := ⟨h_loc_22759, preirreducible_inter_open h_irred_5.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, h_mem_825⟩, h_mem_2275, h_mem_825⟩, is_preirreducible_subtype_preimage (fun y hy => hy.2) h_irred_38.2⟩
  have h_loc_21031 : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hgs x hx.2
      refine ⟨y, ?_, hy⟩
      have h3 : f (g y) = (y : β) := hgf y
      rw [hy] at h3
      show (y : β) ∈ T ∩ Uc
      rw [← h3]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show f (g y) ∈ T ∩ Uc
      rw [hgf y]
      exact hy
  have h_irred_3 : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [h_loc_21031]
    exact hpre.image g mem_bot_of_is_algebraic.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨h_mem_2282 ⟨x, hx, rfl⟩, hx.2⟩
  have h_subset_110 : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_loc_18062.2 h_loc_3359 h_loc_8593
  have h_subset_27 : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 h_irred_3.closure (h_subset_110.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨h_subset_27 hx, hx.2⟩
  have h_subset_45 : T ∩ Uc ⊆ K := by
    intro y hy
    have hx : g ⟨y, hy.2⟩ ∈ C ∩ f ⁻¹' Uc := by
      refine hVW ?_
      show f (g ⟨y, hy.2⟩) ∈ T ∩ Uc
      rw [hgf ⟨y, hy.2⟩]
      exact hy
    have h5 : f (g ⟨y, hy.2⟩) ∈ K := hCK hx.1
    rw [hgf ⟨y, hy.2⟩] at h5
    exact h5
  refine ⟨T, hT, ?_⟩
  have hd : T ⊆ closure (T ∩ Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_irred_5.2 hUc h_loc_22759
  exact hd.trans (closure_minimal h_subset_45 hK)

private theorem support_comap_1 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem exists_section_off_center {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : ideal_morphism_condition π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := scheme_resolution_property_2 X X' π Z hπ
  have h_loc_10370 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have h_loc_495 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
    intro A B f z
    simp
  let e := asIso (π ∣_ Z.support.compl)
  have hmem : ∀ y : ↥(((Z.support : Set ↥X))ᶜ), (y : ↥X) ∈ Z.support.compl := fun y => y.2
  have hcont : Continuous (⇑e.inv.base) := e.inv.continuous
  refine ⟨fun y => (e.inv.base ⟨(y : ↥X), hmem y⟩).1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp
      (hcont.comp (continuous_subtype_val.subtype_mk hmem))
  · intro y
    have h1 : e.hom.base (e.inv.base ⟨(y : ↥X), hmem y⟩) = ⟨(y : ↥X), hmem y⟩ :=
      h_loc_10370 _ _ e _
    have h2 := morphismRestrict_base_coe π Z.support.compl (e.inv.base ⟨(y : ↥X), hmem y⟩)
    show ⇑π.base (e.inv.base ⟨(y : ↥X), hmem y⟩).1 = (y : ↥X)
    rw [← h2]
    exact congrArg Subtype.val h1
  · intro x hx
    have hx' : x ∈ π ⁻¹ᵁ Z.support.compl := hx
    refine ⟨⟨⇑π.base x, hx⟩, ?_⟩
    have hb : e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme)
        = ⟨⇑π.base x, hmem ⟨⇑π.base x, hx⟩⟩ :=
      Subtype.ext (morphismRestrict_base_coe π Z.support.compl ⟨x, hx'⟩)
    have hc : e.inv.base (e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme))
        = ⟨x, hx'⟩ := h_loc_495 _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem admissible_transform_of_factorization (h_loc_21380 : scheme_resolution_hypothesis.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (trace_bound_of_entry_bounds : (Z.comap π) ^ m * I' = I.comap π)
    (hI : is_admissible_center I) : is_admissible_center I' := by
  rw [admissible_center_iff] at hI ⊢
  intro C hC hsub
  have h_loc_20309 : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : ideal_sheaf_stalk I' x ≠ ⊤ := (mem_support_iff_stalk_ne_top I' x).mp (hsub hx)
    refine (mem_support_iff_stalk_ne_top (I.comap π) x).mpr ?_
    rw [← trace_bound_of_entry_bounds, ideal_sheaf_stalk_mul]
    intro hcon
    have hle : ideal_sheaf_stalk ((Z.comap π) ^ m) x * ideal_sheaf_stalk I' x ≤ ideal_sheaf_stalk I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, h_arg_1257, h_arg_5340⟩ := Set.not_subset.mp (h_loc_21380 X' (Z.comap π) hπ.1 C hC)
  have h_mem_825 : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine h_arg_5340 ?_
    rw [support_comap_1 π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← support_comap_1 π I]
    exact h_loc_20309
  obtain ⟨g, mem_bot_of_is_algebraic, hgf, hgs⟩ := exists_section_off_center π Z hπ
  obtain ⟨T, h_arg_4066, hTK⟩ :=
    preirreducible_of_continuous_section (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g mem_bot_of_is_algebraic hgf hgs C hC x₀ h_arg_1257 h_mem_825
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T h_arg_4066 hTK

namespace IdealBoundarySequence

theorem admissible_center_tower_invariant (h_loc_21380 : scheme_resolution_hypothesis.{u})
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) :
    ∀ t : ℕ, t ≤ s.toBlowupSequence_1.length → is_admissible_center (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.eq_zero_of_pderiv_closed]
    exact admissible_center_comap_iso s.toBlowupSequence_1.isoZero T.ideal hT.sheaf_membership_identity
  | succ n ih =>
    intro hn
    have hlt : n < s.toBlowupSequence_1.length := hn
    refine admissible_transform_of_factorization h_loc_21380 (s.toBlowupSequence_1.transition_map n)
      (s.toBlowupSequence_1.center n) (s.toBlowupSequence_1.transition_is_blowup n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : pullback_ideal_sheaf (s.toBlowupSequence_1.transition_map n) (s.toBlowupSequence_1.center n)
        = (s.toBlowupSequence_1.center n).comap (s.toBlowupSequence_1.transition_map n) := s.exceptional_ideal_eq_comap n
    rw [← he]
    exact s.boundary_index_lt_1 n hlt

theorem compatible_tower_admissible_1 (h_loc_21380 : scheme_resolution_hypothesis.{u})
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower := by
  intro i hi W hW hsub
  have hlt : i < s.toBlowupSequence_1.length := hi
  have hnz := admissible_center_tower_invariant h_loc_21380 hT s i (Nat.le_of_lt hlt)
  rw [admissible_center_iff] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ order_at_least_locus (s.ideal i) T.mult := s.invariant_boundary_lt_eq i hlt hx
  exact (order_one_locus_iff_support (s.ideal i) x).mp
    (order_locus_antitone (s.ideal i) hT.one_le_mult h2)

end IdealBoundarySequence

end SchemeGeometry_7

end
