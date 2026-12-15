import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.PlaneInterpolationBound_M40628
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem range_iso_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem comap_iso_hom_inv_2 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem exists_subscheme_point {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem exists_pullback_point {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem exists_lift_of_mem_range {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact range_iso_comp h.isoPullback _
  obtain ⟨z, hz⟩ := exists_pullback_point s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def ideal_resolution_condition : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), ideal_morphism_condition π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, ideal_morphism_condition ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              pullback_ideal_sheaf ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure BlowupComparisonIsomorphism (C : BlowupSequence_1 V) (B₁ B₂ : BlowupSequence_1 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₁.extend_by_product i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₂.extend_by_product i))
    (a : ∀ i : ℕ, (C.extend_by_product i).IdealSheafData) (i : ℕ) where
  iso : B₁.extend_by_product i ≅ B₂.extend_by_product i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure CommonBlowupLift (f g : V ⟶ P) (C : BlowupSequence_1 V) (B₁ B₂ : BlowupSequence_1 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₁.extend_by_product i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₂.extend_by_product i))
    (a : ∀ i : ℕ, (C.extend_by_product i).IdealSheafData) : Prop where
  eq_on_initial_subscheme :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  transition_center_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (B₁.transition_map i) (B₁.center i)
  right_center_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (B₂.transition_map i) (B₂.center i)
  comparison_center_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (C.transition_map i) (C.center i)
  boundary_index_lt_1 : ∀ i : ℕ, i < L →
    pullback_ideal_sheaf (C.transition_map i) (C.center i) * a (i + 1) = (a i).comap (C.transition_map i)
  ideal_le_center : ∀ i : ℕ, i < L → a i ≤ C.center i
  center_eq_comap_left : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  center_eq_comap_right : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  left_support_condition : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.structure_morphism_to_spec i).base x ∈ Set.range f.base
  right_support_condition : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.structure_morphism_to_spec i).base x ∈ Set.range g.base
  ideal_resolution_condition_holds : ideal_resolution_condition.{u}
  left_product_ideal_condition : ∀ i : ℕ, i < L → ∀ J : (B₁.extend_by_product i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  right_product_ideal_condition : ∀ i : ℕ, i < L → ∀ J : (B₂.extend_by_product i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.transition_map i) (B₁.transition_map i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.transition_map i) (B₂.transition_map i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : BlowupSequence_1 V} {B₁ B₂ : BlowupSequence_1 P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₁.extend_by_product i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.extend_by_product i ⟶ B₂.extend_by_product i)}
  {a : ∀ i : ℕ, (C.extend_by_product i).IdealSheafData}

theorem CommonBlowupLift.exists_left_center_lift (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.extend_by_product i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.extend_by_product i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.structure_morphism_to_spec i) (B₁.structure_morphism_to_spec i) f :=
    tower_map_compatibility f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact exists_lift_of_mem_range hsq x (hd.left_support_condition i hi x hx)

theorem CommonBlowupLift.exists_right_center_lift (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.extend_by_product i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.extend_by_product i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.structure_morphism_to_spec i) (B₂.structure_morphism_to_spec i) g :=
    tower_map_compatibility g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact exists_lift_of_mem_range hsq x (hd.right_support_condition i hi x hx)

theorem comparison_zero_comm (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.eq_on_initial_subscheme
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def initial_blowup_comparison (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a) :
    BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := comparison_zero_comm hd

theorem comparison_iso_zero (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a) :
    (initial_blowup_comparison hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem BlowupComparisonIsomorphism.stage_iso_compatibility (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have hlo_102 : ∀ y : ↥(C.extend_by_product i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := mem_support_of_le (hd.ideal_le_center i hi) y hy
    obtain ⟨z, hz⟩ := exists_subscheme_point (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_left_center_lift i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_eq_comap_left i hi, Scheme.IdealSheafData.mem_support_comap_of_mem_support, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.center_eq_comap_right i hi, Scheme.IdealSheafData.mem_support_comap_of_mem_support] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap_of_mem_support]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact hlo_102 y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_right_center_lift i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_eq_comap_right i hi, Scheme.IdealSheafData.mem_support_comap_of_mem_support, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.center_eq_comap_left i hi, Scheme.IdealSheafData.mem_support_comap_of_mem_support] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap_of_mem_support, ← hy, ← hlo_102 y hyc]
    exact hy1
  have h_le_3549 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.left_product_ideal_condition i hi _ h1
  have h_loc_10168 : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.right_product_ideal_condition i hi _ h2
  have h_loc_17431 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom h_loc_10168
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm h_le_3549 h_loc_17431

theorem BlowupComparisonIsomorphism.tower_map_congr (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.extend_by_product (i + 1) ≅ B₂.extend_by_product (i + 1),
      e.hom ≫ B₂.transition_map i ≫ st.iso.inv = B₁.transition_map i := by
  have h2 : ideal_morphism_condition (B₂.transition_map i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.right_center_condition i hi).ideal_morphism_comp_iso st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, BlowupComparisonIsomorphism.stage_iso_compatibility hd hi st] at h2
  exact (hd.transition_center_condition i hi).uniformization_comparison_of_kernel_and_action h2

theorem BlowupComparisonIsomorphism.exists_tower_iso_family {i : ℕ} (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.extend_by_product (i + 1) ≅ B₂.extend_by_product (i + 1))
    (he : e.hom ≫ B₂.transition_map i ≫ st.iso.inv = B₁.transition_map i) :
    e.hom ≫ B₂.transition_map i = B₁.transition_map i ≫ st.iso.hom := by
  rw [← he]
  simp

def BlowupComparisonIsomorphism.successor_product_iso (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.extend_by_product (i + 1) ≅ B₂.extend_by_product (i + 1) :=
  (BlowupComparisonIsomorphism.tower_map_congr hd hi st).choose

theorem BlowupComparisonIsomorphism.comparison_comp_transition_inv (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    (BlowupComparisonIsomorphism.successor_product_iso hd hi st).hom ≫ B₂.transition_map i ≫ st.iso.inv = B₁.transition_map i :=
  (BlowupComparisonIsomorphism.tower_map_congr hd hi st).choose_spec

theorem BlowupComparisonIsomorphism.comparison_succ_comm (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (BlowupComparisonIsomorphism.successor_product_iso hd hi st).inv := by
  intro hj
  have h_loc_5017 : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.center_eq_comap_left i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := BlowupComparisonIsomorphism.stage_iso_compatibility hd hi st
    rw [← h, comap_iso_hom_inv_2]
  have h_loc_9728 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.center_eq_comap_right i hi]
  have h_loc_625 : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← h_loc_5017, h_loc_9728]
  have hρ : ideal_morphism_condition (C.transition_map i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← h_loc_5017]
    exact hd.comparison_center_condition i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.transition_map i = C.transition_map i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := BlowupComparisonIsomorphism.comparison_comp_transition_inv hd hi st
  have exists_norm_reduction : σ₂ (i + 1) hj ≫ B₂.transition_map i = C.transition_map i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (BlowupComparisonIsomorphism.successor_product_iso hd hi st).inv) ≫ B₁.transition_map i
      = C.transition_map i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (BlowupComparisonIsomorphism.successor_product_iso hd hi st).inv) ≫ B₁.transition_map i
        = σ₂ (i + 1) hj ≫ (BlowupComparisonIsomorphism.successor_product_iso hd hi st).inv ≫ B₁.transition_map i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.transition_map i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.transition_map i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.transition_map i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [exists_norm_reduction, Category.assoc]
  have hc : pullback_ideal_sheaf (C.transition_map i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.transition_map i) := by
    rw [← h_loc_5017]
    exact hd.boundary_index_lt_1 i hi
  exact hd.ideal_resolution_condition_holds (B₁.extend_by_product i) (B₁.extend_by_product (i + 1)) (C.extend_by_product i) (C.extend_by_product (i + 1)) (B₁.transition_map i)
    (B₁.center i) (hd.transition_center_condition i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) h_loc_625
    (C.transition_map i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (BlowupComparisonIsomorphism.successor_product_iso hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def BlowupComparisonIsomorphism.resolution_step_of_smooth (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i) :
    BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := BlowupComparisonIsomorphism.successor_product_iso hd hi st
  compat := BlowupComparisonIsomorphism.comparison_succ_comm hd hi st

private def successive_comparison_iso (hd : CommonBlowupLift f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → BlowupComparisonIsomorphism C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => initial_blowup_comparison hd
  | (i + 1), h =>
      BlowupComparisonIsomorphism.resolution_step_of_smooth hd (Nat.lt_of_succ_le h) (successive_comparison_iso hd i (Nat.le_of_succ_le h))

theorem BlowupSequence_1.blowup_comparison_of_center_cover (B B' : BlowupSequence_1 P)
    {φ ψ : V ⟶ P} {D : BlowupSequence_1 V}
    (hlift : ideal_resolution_condition.{u})
    (h₁ : scheme_data_compatible φ D B) (h₂ : scheme_data_compatible ψ D B')
    (h_arg_5120 : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.structure_morphism_to_spec i).base x ∈ Set.range φ.base)
    (h_arg_8565 : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.structure_morphism_to_spec i).base x ∈ Set.range ψ.base)
    (h_le_7156 : ∀ i : ℕ, i < B.length → ∀ J : (B.extend_by_product i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (h_loc_6869 : ∀ i : ℕ, i < B'.length → ∀ J : (B'.extend_by_product i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.extend_by_product i).IdealSheafData)
    (house_zero_2 : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      pullback_ideal_sheaf (D.transition_map i) (D.center i) * b (i + 1) = (b i).comap (D.transition_map i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.isomorphic_blowup_sequences B' := by
  unfold scheme_data_compatible at h₁ h₂
  obtain ⟨h_loc_842, s₁, coordinate_height_bound_one, h_loc_2784, hc1⟩ := h₁
  obtain ⟨h_loc_9391, s₂, hz2, h_loc_13393, nor_101⟩ := h₂
  have hd : CommonBlowupLift φ ψ D B B' D.length s₁ s₂ b :=
    { eq_on_initial_subscheme := house_zero_2
      transition_center_condition := fun i hi => B.transition_is_blowup i (by rw [← h_loc_842]; exact hi)
      right_center_condition := fun i hi => B'.transition_is_blowup i (by rw [← h_loc_9391]; exact hi)
      comparison_center_condition := fun i hi => D.transition_is_blowup i hi
      boundary_index_lt_1 := hsucc
      ideal_le_center := hle
      center_eq_comap_left := fun i hi => hc1 i hi
      center_eq_comap_right := fun i hi => nor_101 i hi
      left_support_condition := fun i hi => h_arg_5120 i (by rw [← h_loc_842]; exact hi)
      right_support_condition := fun i hi => h_arg_8565 i (by rw [← h_loc_9391]; exact hi)
      ideal_resolution_condition_holds := hlift
      left_product_ideal_condition := fun i hi => h_le_7156 i (by rw [← h_loc_842]; exact hi)
      right_product_ideal_condition := fun i hi => h_loc_6869 i (by rw [← h_loc_9391]; exact hi)
      pullback₁ := h_loc_2784
      pullback₂ := h_loc_13393
      zero₁ := coordinate_height_bound_one
      zero₂ := hz2 }
  unfold BlowupSequence_1.isomorphic_blowup_sequences
  refine ⟨h_loc_842.symm.trans h_loc_9391,
    fun i hi => (successive_comparison_iso hd i (le_of_le_of_eq hi h_loc_842.symm)).iso, ?_, ?_, ?_⟩
  · exact comparison_iso_zero hd
  · intro i hi
    have reduce_prime_power : i < D.length := by rw [h_loc_842]; exact hi
    exact BlowupComparisonIsomorphism.exists_tower_iso_family (successive_comparison_iso hd i reduce_prime_power.le)
      (BlowupComparisonIsomorphism.successor_product_iso hd reduce_prime_power (successive_comparison_iso hd i reduce_prime_power.le))
      (BlowupComparisonIsomorphism.comparison_comp_transition_inv hd reduce_prime_power (successive_comparison_iso hd i reduce_prime_power.le))
  · intro i hi
    have reduce_prime_power : i < D.length := by rw [h_loc_842]; exact hi
    exact BlowupComparisonIsomorphism.stage_iso_compatibility hd reduce_prime_power (successive_comparison_iso hd i reduce_prime_power.le)

end SchemeGeometry_7

end
