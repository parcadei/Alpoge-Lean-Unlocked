import Mathlib
import R.TransitionIsBlowup_M98547
import R.ResolutionIffForallReduced_M57058
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section h_arg_10081

variable {X : Scheme.{u}}

theorem BlowupSequence_1.transition_refl (s : BlowupSequence_1 X) (i : ℕ) :
    s.exists_prime_le_of_derivative_det_not_mem (le_refl i) = 𝟙 (s.extend_by_product i) := by
  rw [s.descend_eq_tower_map]
  simp

def BlowupSequence_1.stage_iso_of_eq (s : BlowupSequence_1 X) {i j : ℕ} (h : i = j) : s.extend_by_product i ≅ s.extend_by_product j :=
  eqToIso (congrArg s.extend_by_product h)

theorem BlowupSequence_1.stage_iso_comp_structure_1 (s : BlowupSequence_1 X) {i j : ℕ} (h : i = j) :
    (s.stage_iso_of_eq h).hom ≫ s.structure_morphism_to_spec j = s.structure_morphism_to_spec i := by
  subst h
  simp [BlowupSequence_1.stage_iso_of_eq]

end h_arg_10081

structure BlowupSequenceComparison_1 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSequence_1 T)
    (s : BlowupSequence_1 S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.extend_by_product i ≅ (pullback φ (s.structure_morphism_to_spec (reindex i)) : Scheme.{u}))
  root_index_at_length : reindex s'.length = s.length
  tower_step_condition : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.structure_morphism_to_spec (reindex i)) = s'.structure_morphism_to_spec i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (reindex i)))

theorem comparison_of_compatible_sequences {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSequence_1 T)
    (s : BlowupSequence_1 S) (h : compatible_blowup_sequences φ s' s) : Nonempty (BlowupSequenceComparison_1 φ s' s) := by
  unfold compatible_blowup_sequences at h
  obtain ⟨r, e, hlt, hmono, hlen, h_loc_15107, hfst, ideal_condition_of_lt_length, center_eq_comap_1⟩ := h
  have h_loc_4201 : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support) := by
    intro i hi
    refine ⟨fun hj => (h_loc_15107 i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (h_loc_15107 i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, h_loc_4201, hfst, center_eq_comap_1⟩⟩

structure BlowupSequenceOpenCover (k : Type u) [h_arg_4687 : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : BlowupSequence_1 X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, BlowupSequence_1 (cover.X i)
  isPullback : ∀ i : cover.I₀, compatible_blowup_sequences (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  morphism_compatibility : ∀ i : cover.I₀,
    @admissible_blowup_sequence k h_arg_4687 (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] BlowupSequenceOpenCover.finiteType

namespace BlowupSequenceOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence_1 X}

def cover_sequence_comparison (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    BlowupSequenceComparison_1 (d.cover.f i) (d.seq i) s :=
  (comparison_of_compatible_sequences (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def exists_integral_reindexing (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.cover_sequence_comparison i).reindex

def local_stage_eq_pullback (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).extend_by_product j ≅ (pullback (d.cover.f i) (s.structure_morphism_to_spec (d.exists_integral_reindexing i j)) : Scheme.{u})) :=
  (d.cover_sequence_comparison i).iso j hj

theorem root_index_at_length (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    d.exists_integral_reindexing i (d.seq i).length = s.length :=
  (d.cover_sequence_comparison i).root_index_at_length

theorem reindexed_structure_morphism (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.local_stage_eq_pullback i j hj).hom ≫ pullback.fst (d.cover.f i) (s.structure_morphism_to_spec (d.exists_integral_reindexing i j))
      = (d.seq i).structure_morphism_to_spec j :=
  (d.cover_sequence_comparison i).iso_hom_fst j hj

theorem reindexed_center_comap (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.exists_integral_reindexing i j)).comap
        ((d.local_stage_eq_pullback i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.structure_morphism_to_spec (d.exists_integral_reindexing i j))) :=
  (d.cover_sequence_comparison i).center_eq j hj

theorem cover_center_support (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.exists_integral_reindexing i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.structure_morphism_to_spec j))).support) :=
  (d.cover_sequence_comparison i).tower_step_condition j hj

theorem cover_stage_eq_pullback (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.structure_morphism_to_spec (d.exists_integral_reindexing i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.terminal_tower_map : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.structure_morphism_to_spec (d.exists_integral_reindexing i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.structure_morphism_to_spec s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.structure_morphism_to_spec n) : Scheme.{u}))
      (d.root_index_at_length i)
  have h2 : (pullback (d.cover.f i) (s.structure_morphism_to_spec s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.terminal_tower_map : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.terminal_tower_map_eq_structure_morphism.symm
  exact h1.trans h2

def local_top_pullback_iso (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.terminal_tower_map : Scheme.{u})) :=
  (d.local_stage_eq_pullback i (d.seq i).length le_rfl).trans (eqToIso (d.cover_stage_eq_pullback i))

private theorem eq_to_hom_comp_pullback_fst {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem cover_terminal_map_eq_projection (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    (d.local_top_pullback_iso i).hom ≫ pullback.fst (d.cover.f i) s.terminal_tower_map = (d.seq i).terminal_tower_map := by
  have hg : eqToHom (congrArg s.extend_by_product (d.root_index_at_length i)) ≫ s.terminal_tower_map
      = s.structure_morphism_to_spec (d.exists_integral_reindexing i (d.seq i).length) := by
    rw [s.terminal_tower_map_eq_structure_morphism]
    exact s.stage_iso_comp_structure_1 (d.root_index_at_length i)
  have key := eq_to_hom_comp_pullback_fst (d.cover.f i)
    (congrArg s.extend_by_product (d.root_index_at_length i)) hg (d.cover_stage_eq_pullback i)
  have e1 : (d.local_top_pullback_iso i).hom
      = (d.local_stage_eq_pullback i (d.seq i).length le_rfl).hom ≫ eqToHom (d.cover_stage_eq_pullback i) := rfl
  rw [e1, Category.assoc, key, d.reindexed_structure_morphism i (d.seq i).length le_rfl,
    (d.seq i).terminal_tower_map_eq_structure_morphism]

def cover_top_map (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.local_top_pullback_iso i).hom ≫ pullback.snd (d.cover.f i) s.terminal_tower_map

theorem cover_top_map_eq_comp (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    d.cover_top_map i = (d.local_top_pullback_iso i).hom ≫ pullback.snd (d.cover.f i) s.terminal_tower_map :=
  rfl

theorem open_immersion_cover_top_1 (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.cover_top_map i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.cover_top_map_eq_comp i]
  infer_instance

instance open_immersion_cover_top (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.cover_top_map i) :=
  d.open_immersion_cover_top_1 i

theorem cover_top_map_commutes (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    d.cover_top_map i ≫ s.terminal_tower_map = (d.seq i).terminal_tower_map ≫ d.cover.f i := by
  rw [d.cover_top_map_eq_comp i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.cover_terminal_map_eq_projection i]

theorem cover_top_jointly_surjective_1 (d : BlowupSequenceOpenCover k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.cover_top_map i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.terminal_tower_map.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.terminal_tower_map.base x), (d.local_top_pullback_iso _).inv.base p, ?_⟩
  have h2 : (d.local_top_pullback_iso (d.cover.idx (s.terminal_tower_map.base x))).inv ≫
      d.cover_top_map (d.cover.idx (s.terminal_tower_map.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.terminal_tower_map.base x))) s.terminal_tower_map := by
    rw [d.cover_top_map_eq_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.terminal_tower_map.base x))) s.terminal_tower_map : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [scheme_comp_base_apply] at h3
  exact h3.trans hp2

private theorem cover_top_jointly_surjective (d : BlowupSequenceOpenCover k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.cover_top_map i) y = x :=
  fun x => d.cover_top_jointly_surjective_1 x

def witt_root_open_cover (d : BlowupSequenceOpenCover k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.cover_top_map i) d.cover_top_jointly_surjective
    (fun i => d.open_immersion_cover_top_1 i)

theorem smooth_locus_open_cover (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem nonsmooth_locus_on_cover (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((nonsmooth_locus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((nonsmooth_locus (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.smooth_locus_open_cover i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end BlowupSequenceOpenCover

end SchemeGeometry_7

end
