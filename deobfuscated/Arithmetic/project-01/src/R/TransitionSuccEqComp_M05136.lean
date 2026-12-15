import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.TransitionIsBlowup_M98547
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

instance closed_immersion_emb_iso_zero_inv (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.blowup_sequence_1.isoZero.inv) :=
  inferInstance

def stage_transition_morphism (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.stage_scheme_1 s ⟶ T.stage_scheme i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.stage_scheme_1 hs) ≫
          (coprod.inr : T.stage_scheme_1 i ⟶ T.stage_scheme i ⨿ T.stage_scheme_1 i)
      else
        stage_transition_morphism T s i (by omega) ≫
          (coprod.inl : T.stage_scheme i ⟶ T.stage_scheme i ⨿ T.stage_scheme_1 i)

variable (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)

def transition_morphism_1 {a b : ℕ} (h : a ≤ b) : S.indexed_scheme b ⟶ S.indexed_scheme a :=
  Nat.leRec (motive := fun n _ => S.indexed_scheme n ⟶ S.indexed_scheme a)
    (𝟙 (S.indexed_scheme a)) (fun n _ f => S.stage_transition n ≫ f) h

@[simp] theorem transition_refl_3 (a : ℕ) :
    S.transition_morphism_1 (le_refl a) = 𝟙 (S.indexed_scheme a) := by
  exact Nat.leRec_self ..

private theorem transition_succ_factor (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.transition_morphism_1 h' = T.stage_transition b ≫ T.transition_morphism_1 h := by
  exact Nat.leRec_succ ..

theorem stage_morphism_descend {a b : ℕ} (h : a ≤ b) :
    S.transition_morphism_1 h ≫ S.stage_morphism a = S.stage_morphism b ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.transition_morphism_1 (Nat.le_refl a) = 𝟙 (S.indexed_scheme a) := by
        simp [AffineSchemeModel.transition_morphism_1, Nat.leRec_self]
      have e2 : S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.le_refl a) = 𝟙 (S.blowup_sequence_1.extend_by_product a) := by
        simp [BlowupSequence_1.descend_eq_tower_map]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.transition_morphism_1 (Nat.le_succ_of_le hb) = S.stage_transition b ≫ S.transition_morphism_1 hb :=
        transition_succ_factor S hb
      have e2 : S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ_of_le hb)
          = S.blowup_sequence_1.transition_map b ≫ S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem hb := by
        rw [BlowupSequence_1.transition_map_eq_descend]
        exact (BlowupSequence_1.transition_comp_1 S.blowup_sequence_1 hb (Nat.le_succ b)).symm
      have spe_100 : S.stage_transition b ≫ S.stage_morphism b
          = S.stage_morphism (b + 1) ≫ S.blowup_sequence_1.transition_map b := S.transition_comp_stage b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, spe_100]
      simp only [Category.assoc]

theorem transition_succ {a b : ℕ} (h : a ≤ b) :
    S.transition_morphism_1 (h.trans (Nat.le_succ b)) = S.stage_transition b ≫ S.transition_morphism_1 h := by
  simp [transition_morphism_1, Nat.leRec_succ, h]

theorem transition_morphism_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.transition_morphism_1 hbc ≫ S.transition_morphism_1 hab = S.transition_morphism_1 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.indexed_scheme b ⟶ S.indexed_scheme b => f ≫ S.transition_morphism_1 hab)
        (S.transition_refl_3 b)).trans (Category.id_comp _)
  | succ n admissible_forms_criterion ih =>
      rw [transition_succ_factor S admissible_forms_criterion, transition_succ_factor S (hab.trans admissible_forms_criterion),
        Category.assoc, ih]

private theorem exists_coprod_inl_iso_of_initial {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem exists_iso_of_coprod_initial {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := exists_coprod_inl_iso_of_initial (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem comp_inv_hom_cancel {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem exists_initial_stage_iso :
    ∃ e : S.indexed_scheme 0 ≅ Y, e.hom ≫ S.emb = S.stage_morphism 0 ≫ S.blowup_sequence_1.isoZero.hom := by
  obtain ⟨e, he⟩ := exists_iso_of_coprod_initial (A := S.indexed_scheme 0)
    (B := S.stage_scheme 0) (Z := Y) initialIsInitial S.initial_scheme_iso
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom ≫
          (S.emb ≫ S.blowup_sequence_1.isoZero.inv)) ≫ S.blowup_sequence_1.isoZero.hom :=
        (comp_inv_hom_cancel (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0)
          S.initial_scheme_iso.hom S.emb S.blowup_sequence_1.isoZero).symm
    _ = S.stage_morphism 0 ≫ S.blowup_sequence_1.isoZero.hom :=
        congrArg (fun t => t ≫ S.blowup_sequence_1.isoZero.hom) S.initial_comp_embedding_eq_stage

def initial_scheme_iso_1 : S.indexed_scheme 0 ≅ Y := S.exists_initial_stage_iso.choose

theorem initial_iso_comp_emb :
    S.initial_scheme_iso_1.hom ≫ S.emb = S.stage_morphism 0 ≫ S.blowup_sequence_1.isoZero.hom :=
  S.exists_initial_stage_iso.choose_spec

theorem initial_inv_stage_zero :
    S.initial_scheme_iso_1.inv ≫ S.stage_morphism 0 = S.emb ≫ S.blowup_sequence_1.isoZero.inv := by
  have h : S.initial_scheme_iso_1.hom ≫ S.emb = S.stage_morphism 0 ≫ S.blowup_sequence_1.isoZero.hom :=
    S.initial_iso_comp_emb
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem initial_stage_iso_inv :
    S.initial_scheme_iso.inv =
      S.initial_scheme_iso_1.inv ≫ (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) := by
  have h2 : S.initial_scheme_iso_1.hom ≫ (S.emb ≫ S.blowup_sequence_1.isoZero.inv) = S.stage_morphism 0 := by
    rw [← Category.assoc, S.initial_iso_comp_emb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom =
      S.initial_scheme_iso_1.hom := by
    refine (cancel_mono (S.emb ≫ S.blowup_sequence_1.isoZero.inv)).mp ?_
    rw [Category.assoc, S.initial_comp_embedding_eq_stage, h2]
  refine (cancel_mono S.initial_scheme_iso.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem initial_iso_hom_eq :
    (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom =
      S.initial_scheme_iso_1.hom := by
  have h : S.initial_scheme_iso_1.hom ≫ S.initial_scheme_iso.inv =
      (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) := by
    rw [S.initial_stage_iso_inv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def stage_morphism_2 (i : ℕ) : S.indexed_scheme i ⟶ Y :=
  S.transition_morphism_1 (Nat.zero_le i) ≫ S.initial_scheme_iso_1.hom

theorem stage_embedding_commutes (i : ℕ) :
    S.stage_morphism_2 i ≫ S.emb = S.stage_morphism i ≫ S.blowup_sequence_1.structure_morphism_to_spec i := by
  have h1 : S.stage_morphism_2 i = S.transition_morphism_1 (Nat.zero_le i) ≫ S.initial_scheme_iso_1.hom := rfl
  have h2 : S.blowup_sequence_1.structure_morphism_to_spec i
      = S.blowup_sequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ S.blowup_sequence_1.isoZero.hom :=
    BlowupSequence_1.structure_morphism_eq_descend S.blowup_sequence_1 i
  rw [h1, Category.assoc, S.initial_iso_comp_emb, ← Category.assoc,
    S.stage_morphism_descend (Nat.zero_le i), Category.assoc, h2]

theorem stage_projection_zero : S.stage_morphism_2 0 = S.initial_scheme_iso_1.hom := by
  have h : S.transition_morphism_1 (Nat.zero_le 0) = 𝟙 (S.indexed_scheme 0) := S.transition_refl_3 0
  show S.transition_morphism_1 (Nat.zero_le 0) ≫ S.initial_scheme_iso_1.hom = S.initial_scheme_iso_1.hom
  rw [h, Category.id_comp]

theorem stage_projection_succ_1 (i : ℕ) :
    S.stage_morphism_2 (i + 1) = S.stage_transition i ≫ S.stage_morphism_2 i := by
  have h : S.transition_morphism_1 (Nat.zero_le (i + 1)) = S.stage_transition i ≫ S.transition_morphism_1 (Nat.zero_le i) :=
    transition_succ_factor S (Nat.zero_le i)
  show S.transition_morphism_1 (Nat.zero_le (i + 1)) ≫ S.initial_scheme_iso_1.hom
      = S.stage_transition i ≫ (S.transition_morphism_1 (Nat.zero_le i) ≫ S.initial_scheme_iso_1.hom)
  rw [h, Category.assoc]

theorem transition_stage_projection {a b : ℕ} (h : a ≤ b) :
    S.transition_morphism_1 h ≫ S.stage_morphism_2 a = S.stage_morphism_2 b := by
  calc S.transition_morphism_1 h ≫ S.stage_morphism_2 a
      = (S.transition_morphism_1 h ≫ S.transition_morphism_1 (Nat.zero_le a)) ≫ S.initial_scheme_iso_1.hom :=
        (Category.assoc _ _ _).symm
    _ = S.transition_morphism_1 (Nat.zero_le b) ≫ S.initial_scheme_iso_1.hom :=
        congrArg (fun t : S.indexed_scheme b ⟶ S.indexed_scheme 0 => t ≫ S.initial_scheme_iso_1.hom)
          (S.transition_morphism_comp (Nat.zero_le a) h)
    _ = S.stage_morphism_2 b := rfl

def successor_morphism (i : ℕ) : S.stage_scheme i ⟶ S.stage_scheme (i + 1) :=
  (coprod.inl : S.stage_scheme i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i)

theorem successor_morphism_eq_inl (i : ℕ) :
    S.successor_morphism i = (coprod.inl : S.stage_scheme i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i) :=
  rfl

theorem inr_comp_stage_transition (i : ℕ) :
    S.successor_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i =
      (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) :=
  S.stage_inclusion_eq_inr i

theorem transition_comp_eq_inr (i : ℕ) {T : Scheme.{u}}
    (g : S.stage_scheme_2 i ⟶ T) :
    S.successor_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i ≫ g =
      (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫ g := by
  have h : S.successor_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
      S.uniform_bound_of_monic_family i = (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) :=
    S.inr_comp_stage_transition i
  calc S.successor_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i ≫ g
      = (S.successor_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
          S.uniform_bound_of_monic_family i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫ g := by rw [h]

def next_stage_morphism (i : ℕ) : S.stage_scheme_1 i ⟶ S.stage_scheme (i + 1) :=
  (coprod.inr : S.stage_scheme_1 i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i)

theorem aux_stage_inclusion_eq_inr (i : ℕ) :
    S.next_stage_morphism i = (coprod.inr : S.stage_scheme_1 i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i) :=
  rfl

theorem stage_transition_on_structure_map (i : ℕ) :
    S.next_stage_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i =
      S.stage_structure_map_1 i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) :=
  S.stage_map_eq_comp_inl i

theorem stage_inl_comp_eq (i : ℕ) {T : Scheme.{u}}
    (g : S.stage_scheme_2 i ⟶ T) :
    S.next_stage_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i ≫ g =
      S.stage_structure_map_1 i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ g := by
  have h : S.next_stage_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
      S.uniform_bound_of_monic_family i = S.stage_structure_map_1 i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) :=
    S.stage_transition_on_structure_map i
  calc S.next_stage_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
        S.uniform_bound_of_monic_family i ≫ g
      = (S.next_stage_morphism i ≫ (coprod.inr : S.stage_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫
          S.uniform_bound_of_monic_family i) ≫ g := by simp only [Category.assoc]
    _ = (S.stage_structure_map_1 i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) ≫ g := by rw [h]
    _ = S.stage_structure_map_1 i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ g :=
        Category.assoc _ _ _

theorem hom_ext_of_components (i : ℕ) {T : Scheme.{u}}
    {f g : S.stage_scheme (i + 1) ⟶ T}
    (hl : S.successor_morphism i ≫ f = S.successor_morphism i ≫ g)
    (hr : S.next_stage_morphism i ≫ f = S.next_stage_morphism i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem transition_succ_eq_comp (s i : ℕ) (h : s < i) :
    S.stage_transition_morphism s (i + 1) (Nat.lt_succ_of_lt h) = S.stage_transition_morphism s i h ≫ S.successor_morphism i := by
  have eva_108 : ¬ (s = i) := by omega
  exact dif_neg eva_108

theorem transition_adjacent_eq_successor (i : ℕ) :
    S.stage_transition_morphism i (i + 1) (Nat.lt_succ_self i) = S.next_stage_morphism i := by
  rw [stage_transition_morphism]
  simp [aux_stage_inclusion_eq_inr]

private theorem stage_transition_hom_ext (W : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.stage_scheme i ⟶ Z),
      (∀ s (hs : s < i), W.stage_transition_morphism s i hs ≫ f = W.stage_transition_morphism s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.stage_scheme 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.hom_ext_of_components i ?_ ?_
      · refine ih Z (W.successor_morphism i ≫ f) (W.successor_morphism i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.transition_succ_eq_comp s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.transition_adjacent_eq_successor i] at h
        exact h

theorem stage_morphism_ext (i : ℕ) {T : Scheme.{u}} {f g : S.stage_scheme i ⟶ T}
    (hf : ∀ s (hs : s < i), S.stage_transition_morphism s i hs ≫ f = S.stage_transition_morphism s i hs ≫ g) : f = g :=
  stage_transition_hom_ext S i T f g hf

theorem inl_comp_stage_transition (i : ℕ) :
    (coprod.inl : S.indexed_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫ S.uniform_bound_of_monic_family i =
      S.stage_transition i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) :=
  S.coprod_inl_transition i

theorem stage_transition_inl_comp (i : ℕ) {T : Scheme.{u}} (g : S.stage_scheme_2 i ⟶ T) :
    (coprod.inl : S.indexed_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫ S.uniform_bound_of_monic_family i ≫ g =
      S.stage_transition i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ g := by
  rw [← Category.assoc, S.coprod_inl_transition i, Category.assoc]

def inverse_transition {a b : ℕ} (h : a ≤ b) : S.stage_scheme_2 b ⟶ S.stage_scheme_2 a :=
  Nat.leRec (motive := fun n _ => S.stage_scheme_2 n ⟶ S.stage_scheme_2 a)
    (𝟙 (S.stage_scheme_2 a)) (fun n _ f => S.uniform_bound_of_monic_family n ≫ f) h

@[simp] theorem inverse_transition_refl (a : ℕ) :
    S.inverse_transition (le_refl a) = 𝟙 (S.stage_scheme_2 a) := by
  exact Nat.leRec_self ..

theorem inverse_transition_succ_1 {a b : ℕ} (h : a ≤ b) :
    S.inverse_transition (h.trans (Nat.le_succ b)) = S.uniform_bound_of_monic_family b ≫ S.inverse_transition h := by
  simp [inverse_transition, Nat.leRec_succ, h]

private theorem inverse_transition_succ (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.inverse_transition h' = T.uniform_bound_of_monic_family b ≫ T.inverse_transition h := by
  exact Nat.leRec_succ ..

theorem inverse_transition_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.inverse_transition hbc ≫ S.inverse_transition hab = S.inverse_transition (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.stage_scheme_2 b ⟶ S.stage_scheme_2 b => f ≫ S.inverse_transition hab)
        (S.inverse_transition_refl b)).trans (Category.id_comp _)
  | succ n admissible_forms_criterion ih =>
      rw [inverse_transition_succ S admissible_forms_criterion, inverse_transition_succ S (hab.trans admissible_forms_criterion),
        Category.assoc, ih]

theorem forward_transition_inl {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.indexed_scheme b ⟶ S.stage_scheme_2 b) ≫ S.inverse_transition h =
      S.transition_morphism_1 h ≫ (coprod.inl : S.indexed_scheme a ⟶ S.stage_scheme_2 a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.inverse_transition_refl a, S.transition_refl_3 a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [inverse_transition_succ S hb, transition_succ_factor S hb,
        ← Category.assoc, S.inl_comp_stage_transition b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem stage_structure_transition_comm (W : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (is_unit_of_invertible_change : a ≤ s) (qua_113 : s < b),
      W.stage_transition_morphism s b qua_113 ≫ (coprod.inr : W.stage_scheme b ⟶ W.stage_scheme_2 b) ≫ W.inverse_transition hab =
        W.stage_structure_map_1 s ≫ W.transition_morphism_1 is_unit_of_invertible_change ≫ (coprod.inl : W.indexed_scheme a ⟶ W.stage_scheme_2 a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ qua_113 => absurd qua_113 (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab is_unit_of_invertible_change qua_113
      by_cases h : s = b
      · subst h
        have hd : W.inverse_transition hab = W.uniform_bound_of_monic_family s ≫ W.inverse_transition is_unit_of_invertible_change := W.inverse_transition_succ_1 is_unit_of_invertible_change
        have pairing_sub_left : W.stage_transition_morphism s (s + 1) qua_113 = W.next_stage_morphism s := W.transition_adjacent_eq_successor s
        rw [pairing_sub_left, hd, W.stage_inl_comp_eq s (W.inverse_transition is_unit_of_invertible_change),
          W.forward_transition_inl is_unit_of_invertible_change]
      · have h_loc_6774 : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp qua_113) h
        have hab' : a ≤ b := is_unit_of_invertible_change.trans h_loc_6774.le
        have hd : W.inverse_transition hab = W.uniform_bound_of_monic_family b ≫ W.inverse_transition hab' := W.inverse_transition_succ_1 hab'
        have hf : W.stage_transition_morphism s (b + 1) qua_113 = W.stage_transition_morphism s b h_loc_6774 ≫ W.successor_morphism b :=
          W.transition_succ_eq_comp s b h_loc_6774
        rw [hf, hd, Category.assoc,
          W.transition_comp_eq_inr b (W.inverse_transition hab')]
        exact ih a s hab' is_unit_of_invertible_change h_loc_6774

theorem inl_comp_descend {a b s : ℕ} (hab : a ≤ b) (is_unit_of_invertible_change : a ≤ s) (qua_113 : s < b) :
    S.stage_transition_morphism s b qua_113 ≫ (coprod.inr : S.stage_scheme b ⟶ S.stage_scheme_2 b) ≫ S.inverse_transition hab =
      S.stage_structure_map_1 s ≫ S.transition_morphism_1 is_unit_of_invertible_change ≫ (coprod.inl : S.indexed_scheme a ⟶ S.stage_scheme_2 a) :=
  stage_structure_transition_comm S b a s hab is_unit_of_invertible_change qua_113

def forward_transition {a b : ℕ} (h : a ≤ b) : S.stage_scheme a ⟶ S.stage_scheme b :=
  Nat.leRec (motive := fun n _ => S.stage_scheme a ⟶ S.stage_scheme n)
    (𝟙 (S.stage_scheme a)) (fun n _ f => f ≫ S.successor_morphism n) h

@[simp] theorem forward_transition_refl (a : ℕ) :
    S.forward_transition (le_refl a) = 𝟙 (S.stage_scheme a) := by
  exact Nat.leRec_self ..

theorem forward_transition_succ {a b : ℕ} (h : a ≤ b) :
    S.forward_transition (h.trans (Nat.le_succ b)) = S.forward_transition h ≫ S.successor_morphism b := by
  exact Nat.leRec_succ ..

private theorem forward_transition_succ_1 (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.forward_transition h' = T.forward_transition h ≫ T.successor_morphism b := by
  exact Nat.leRec_succ ..

theorem stage_transition_comp_forward {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.stage_transition_morphism s a hsa ≫ S.forward_transition hab = S.stage_transition_morphism s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.stage_scheme a ⟶ S.stage_scheme a => S.stage_transition_morphism s a hsa ≫ t)
          (S.forward_transition_refl a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.forward_transition (Nat.le_succ_of_le hb) = S.forward_transition hb ≫ S.successor_morphism b :=
        forward_transition_succ_1 S hb
      calc S.stage_transition_morphism s a hsa ≫ S.forward_transition (Nat.le_succ_of_le hb)
          = S.stage_transition_morphism s a hsa ≫ (S.forward_transition hb ≫ S.successor_morphism b) :=
            congrArg
              (fun t : S.stage_scheme a ⟶ S.stage_scheme (b + 1) => S.stage_transition_morphism s a hsa ≫ t) h1
        _ = (S.stage_transition_morphism s a hsa ≫ S.forward_transition hb) ≫ S.successor_morphism b :=
            (Category.assoc _ _ _).symm
        _ = S.stage_transition_morphism s b (lt_of_lt_of_le hsa hb) ≫ S.successor_morphism b :=
            congrArg (fun t : S.stage_scheme_1 s ⟶ S.stage_scheme b => t ≫ S.successor_morphism b) ih
        _ = S.stage_transition_morphism s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.transition_succ_eq_comp s b (lt_of_lt_of_le hsa hb)).symm

theorem inverse_transition_inr {a b : ℕ} (hab : a ≤ b) :
    S.forward_transition hab ≫ (coprod.inr : S.stage_scheme b ⟶ S.stage_scheme_2 b) ≫ S.inverse_transition hab =
      (coprod.inr : S.stage_scheme a ⟶ S.stage_scheme_2 a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.forward_transition_refl a, S.inverse_transition_refl a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [forward_transition_succ_1 S hb, inverse_transition_succ S hb, Category.assoc,
        S.transition_comp_eq_inr b (S.inverse_transition hb), ih]

theorem stage_ideal_sheaf_le (i : ℕ) :
    S.stage_ideal_sheaf i ≤ S.stage_ideal_2 i := by
  have h : S.stage_ideal_2 i =
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).map (S.indexed_open i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem stage_support_preimage (i : ℕ) :
    ((S.stage_ideal_2 i).support : Set ↥(S.indexed_scheme i)) ⊆
      ⇑(S.stage_morphism i).base ⁻¹' ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
  have h1 : (S.stage_ideal_sheaf_2 i).comap (S.stage_morphism i) ≤ S.stage_ideal_2 i :=
    S.stage_ideal_sheaf_le i
  have h2 : S.stage_ideal_sheaf_2 i ≤ (S.stage_ideal_2 i).map (S.stage_morphism i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.stage_ideal_2 i).subschemeMap (S.stage_ideal_sheaf_2 i) (S.stage_morphism i) h2 ≫
        (S.stage_ideal_sheaf_2 i).subschemeι =
      (S.stage_ideal_2 i).subschemeι ≫ S.stage_morphism i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.stage_ideal_2 i).subschemeMap (S.stage_ideal_sheaf_2 i) (S.stage_morphism i) h2 ≫
        (S.stage_ideal_sheaf_2 i).subschemeι).base z =
      ⇑((S.stage_ideal_2 i).subschemeι ≫ S.stage_morphism i).base z := by
    rw [hu]
  rw [comp_base_apply, comp_base_apply] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

theorem blowup_sequence_transition (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) (i : ℕ) :
    (S.blowup_sequence h).transition_map i = S.uniform_bound_of_monic_family i := by
  have h1 : (S.blowup_sequence h).transition_map i = (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i) :=
    BlowupSequence_1.transition_map_eq_descend (S.blowup_sequence h) i
  have h2 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i)
      = (S.blowup_sequence h).tower_1.map (homOfLE (Nat.le_succ i)).op :=
    BlowupSequence_1.descend_eq_tower_map (S.blowup_sequence h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.tower_map_succ_op i

theorem blowup_descent_eq_inverse_transition (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) {a b : ℕ}
    (hab : a ≤ b) : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem hab = S.inverse_transition hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_refl a) = 𝟙 ((S.blowup_sequence h).tower_1.obj (op a)) :=
        (BlowupSequence_1.descend_eq_tower_map (S.blowup_sequence h) (Nat.le_refl a)).trans
          ((S.blowup_sequence h).tower_1.map_id (op a))
      exact h1.trans (S.inverse_transition_refl a).symm
  | succ b hb ih =>
      have e1 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (hb.trans (Nat.le_succ b))
          = (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ b) ≫ (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem hb :=
        (BlowupSequence_1.transition_comp_1 (S.blowup_sequence h) hb (Nat.le_succ b)).symm
      have e2 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ b) = S.uniform_bound_of_monic_family b :=
        (BlowupSequence_1.transition_map_eq_descend (S.blowup_sequence h) b).symm.trans (blowup_sequence_transition S h b)
      have spe_100 : S.inverse_transition (hb.trans (Nat.le_succ b)) = S.uniform_bound_of_monic_family b ≫ S.inverse_transition hb :=
        S.inverse_transition_succ_1 hb
      have finite_prime_condition_of_max_valuation_diff : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ b) ≫ (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem hb
          = S.uniform_bound_of_monic_family b ≫ S.inverse_transition hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans finite_prime_condition_of_max_valuation_diff).trans spe_100.symm

theorem tower_structure_morphism_eq (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition)
    (s i : ℕ) (hs : s < i) :
    S.stage_transition_morphism s i hs ≫ (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫
        (S.blowup_sequence h).structure_morphism_to_spec i =
      S.stage_structure_map_1 s ≫ S.stage_morphism_2 s := by
  have h_loc_3218 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) = S.inverse_transition (Nat.zero_le i) :=
    blowup_descent_eq_inverse_transition S h (Nat.zero_le i)
  have h_loc_4400 : (S.blowup_sequence h).structure_morphism_to_spec i
      = S.inverse_transition (Nat.zero_le i) ≫ S.initial_scheme_iso.hom :=
    Eq.trans (BlowupSequence_1.structure_morphism_eq_descend (S.blowup_sequence h) i)
      (congrArg (fun t : S.stage_scheme_2 i ⟶ S.stage_scheme_2 0 => t ≫ S.initial_scheme_iso.hom) h_loc_3218)
  have hlo_102 := S.inl_comp_descend (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.stage_transition_morphism s i hs ≫ (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫
        (S.blowup_sequence h).structure_morphism_to_spec i
      = (S.stage_transition_morphism s i hs ≫ (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫
          S.inverse_transition (Nat.zero_le i)) ≫ S.initial_scheme_iso.hom := by
        rw [h_loc_4400]; simp only [Category.assoc]
    _ = (S.stage_structure_map_1 s ≫ S.transition_morphism_1 (Nat.zero_le s) ≫
          (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0)) ≫ S.initial_scheme_iso.hom := by
        rw [hlo_102]
    _ = S.stage_structure_map_1 s ≫ S.transition_morphism_1 (Nat.zero_le s) ≫
          ((coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom) := by
        simp only [Category.assoc]
    _ = S.stage_structure_map_1 s ≫ S.transition_morphism_1 (Nat.zero_le s) ≫ S.initial_scheme_iso_1.hom := by
        rw [S.initial_iso_hom_eq]
    _ = S.stage_structure_map_1 s ≫ S.stage_morphism_2 s := rfl

theorem stage_inclusion_comp_projection (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) (i : ℕ) :
    (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ (S.blowup_sequence h).structure_morphism_to_spec i =
      S.stage_morphism_2 i := by
  have h_loc_3218 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) = S.inverse_transition (Nat.zero_le i) :=
    blowup_descent_eq_inverse_transition S h (Nat.zero_le i)
  have h_loc_4400 : (S.blowup_sequence h).structure_morphism_to_spec i
      = S.inverse_transition (Nat.zero_le i) ≫ S.initial_scheme_iso.hom :=
    Eq.trans (BlowupSequence_1.structure_morphism_eq_descend (S.blowup_sequence h) i)
      (congrArg (fun t : S.stage_scheme_2 i ⟶ S.stage_scheme_2 0 => t ≫ S.initial_scheme_iso.hom) h_loc_3218)
  calc (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ (S.blowup_sequence h).structure_morphism_to_spec i
      = ((coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ S.inverse_transition (Nat.zero_le i)) ≫
          S.initial_scheme_iso.hom := by
        rw [h_loc_4400]; simp only [Category.assoc]
    _ = (S.transition_morphism_1 (Nat.zero_le i) ≫ (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0)) ≫
          S.initial_scheme_iso.hom := by
        rw [S.forward_transition_inl (Nat.zero_le i)]
    _ = S.transition_morphism_1 (Nat.zero_le i) ≫
          ((coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom) :=
        Category.assoc _ _ _
    _ = S.transition_morphism_1 (Nat.zero_le i) ≫ S.initial_scheme_iso_1.hom := by
        rw [S.initial_iso_hom_eq]
    _ = S.stage_morphism_2 i := rfl

end SchemeGeometry_7

end
