import Mathlib
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

abbrev projective_affine_coordinate (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def EtaleCoordinateChart.etale_coordinate (c : EtaleCoordinateChart q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (projective_affine_coordinate k m j)

end Coord

def point_of_mem_open {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def residue_field_point {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev chart_overlap (c₁ c₂ : EtaleCoordinateChart q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev chart_overlap_to_base (c₁ c₂ : EtaleCoordinateChart q V n) : chart_overlap c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev chart_overlap_map (c₁ c₂ : EtaleCoordinateChart q V n) : chart_overlap c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem etale_chart_pullback_fst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.scheme_compatibility_2
  infer_instance

instance etale_overlap_fst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  etale_chart_pullback_fst c₁ c₂

theorem etale_chart_pullback_snd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.scheme_compatibility_2
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.scheme_compatibility_2
  exact inferInstance

instance etale_overlap_snd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  etale_chart_pullback_snd c₁ c₂

private theorem etale_comp_1 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem etale_chart_overlap_to_base (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (chart_overlap_to_base c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    etale_chart_pullback_fst c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact etale_comp_1 _ _ h₁ h₂

instance etale_overlap_to_base (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (chart_overlap_to_base c₁ c₂) :=
  etale_chart_overlap_to_base c₁ c₂

theorem etale_chart_overlap_map_1 (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (chart_overlap_map c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    etale_chart_pullback_snd c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact etale_comp_1 _ _ h₁ h₂

instance etale_chart_overlap_map (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (chart_overlap_map c₁ c₂) :=
  etale_chart_overlap_map_1 c₁ c₂

theorem chart_overlap_comm (c₁ c₂ : EtaleCoordinateChart q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem comp_app_top_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem chart_overlap_coordinate_eq (c₁ c₂ : EtaleCoordinateChart q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.etale_coordinate j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.etale_coordinate j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (projective_affine_coordinate k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (projective_affine_coordinate k n j) := by
    rw [pullback.condition]
  rw [comp_app_top_apply, comp_app_top_apply] at h
  exact h

theorem chart_overlap_over_base (c₁ c₂ : EtaleCoordinateChart q V n) :
    chart_overlap_to_base c₁ c₂ ≫ q = chart_overlap_map c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ structure_morphism k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ structure_morphism k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.scheme_relation, c₂.scheme_relation] at h
  simpa only [Category.assoc] using h

theorem coordinate_stratum_comap_eq (c₁ c₂ : EtaleCoordinateChart q V n) (S : Finset (Fin n)) :
    (c₁.coordinate_stratum_ideal_1 S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.coordinate_stratum_ideal_1 S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.coordinate_ideal_eq_comap S, c₂.coordinate_ideal_eq_comap S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev etale_charts_compatible_at (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ c₂.map

def residue_point_to_overlap (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (point_of_mem_open V p hp)) ⟶ chart_overlap c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp))
    (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp)) h

@[simp] theorem overlap_point_comp_snd (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem overlap_point_comp_snd_1 (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem overlap_point_comp_snd_assoc {W : Scheme.{u}} (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : etale_charts_compatible_at c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ g := by
  rw [← Category.assoc, overlap_point_comp_snd]

@[simp] theorem open_residue_field_map_comp {W : Scheme.{u}} (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : etale_charts_compatible_at c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ g := by
  rw [← Category.assoc, overlap_point_comp_snd_1]

def chart_overlap_point (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) : ↥(chart_overlap c₁ c₂) :=
  (residue_point_to_overlap c₁ c₂ p hp h).base (residue_field_point (point_of_mem_open V p hp))

theorem chart_overlap_point_base (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ p hp h) = p := by
  have pairing_sub_left : (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp)).base
      (residue_field_point (point_of_mem_open V p hp)) = point_of_mem_open V p hp := by
    simp
  have e : (residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (residue_field_point (point_of_mem_open V p hp)) = point_of_mem_open V p hp := by
    rw [overlap_point_comp_snd]
    exact pairing_sub_left
  have key : (pullback.fst c₁.map c₂.map).base (chart_overlap_point c₁ c₂ p hp h)
      = point_of_mem_open V p hp := e
  have grading_compatibility_of_conjugation : V.ι.base ((pullback.fst c₁.map c₂.map).base (chart_overlap_point c₁ c₂ p hp h))
      = V.ι.base (point_of_mem_open V p hp) := by rw [key]
  exact grading_compatibility_of_conjugation

private theorem comp_base_apply_1 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem chart_overlap_point_maps_to (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    (chart_overlap_map c₁ c₂).base (chart_overlap_point c₁ c₂ p hp h) = p := by
  have key := open_residue_field_map_comp c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp)).base
      (residue_field_point (point_of_mem_open V p hp)) = point_of_mem_open V p hp := by
    simp
  have e2 : V.ι.base (point_of_mem_open V p hp) = p := rfl
  have hA := comp_base_apply_1 (residue_point_to_overlap c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (residue_field_point (point_of_mem_open V p hp))
  have hB := comp_base_apply_1
      (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp)) V.ι
      (residue_field_point (point_of_mem_open V p hp))
  have h3 : (residue_point_to_overlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (residue_field_point (point_of_mem_open V p hp))
      = (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ V.ι).base
        (residue_field_point (point_of_mem_open V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem exists_field_point_overlap (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ chart_overlap c₁ c₂) (y : ↥(Spec K)),
        f.base y = chart_overlap_point c₁ c₂ p hp h ∧
          f ≫ chart_overlap_to_base c₁ c₂ = f ≫ chart_overlap_map c₁ c₂ := by
  refine ⟨V.toScheme.residueField (point_of_mem_open V p hp), Field.toIsField _,
    residue_point_to_overlap c₁ c₂ p hp h, residue_field_point (point_of_mem_open V p hp), rfl, ?_⟩
  show residue_point_to_overlap c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      residue_point_to_overlap c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [overlap_point_comp_snd_assoc, open_residue_field_map_comp]

private theorem affine_space_hom_ext {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ coordinate_space K m)
    (h₁ : f ≫ structure_morphism K m = g ≫ structure_morphism K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem not_unit_of_mem_maximal_ideal {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem residue_section_eq_zero_of_nonunit {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra eva_108
  have h_ne_zero_207 : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply eva_108
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr h_ne_zero_207
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem residue_map_eq_zero_of_germ_mem {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    not_unit_of_mem_maximal_ideal hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (residue_field_point x) = x := by simp
  have h_loc_50 : residue_field_point x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : residue_field_point x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (residue_field_point x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have h_loc_6260 : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply h_loc_50
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (residue_field_point x) (by trivial)).hom
  exact residue_section_eq_zero_of_nonunit x _ h_loc_6260

theorem coordinate_difference_mem_maximal_ideal (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (point_of_mem_open V p hp) (by trivial)).hom
          (c₁.etale_coordinate j - c₂.etale_coordinate j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (point_of_mem_open V p hp))) :
    etale_charts_compatible_at c₁ c₂ p hp := by
  have over_object : (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ c₁.map) ≫
        structure_morphism k n =
      (V.toScheme.fromSpecResidueField (point_of_mem_open V p hp) ≫ c₂.map) ≫
        structure_morphism k n := by
    rw [Category.assoc, Category.assoc, c₁.scheme_relation, c₂.scheme_relation]
  refine affine_space_hom_ext _ _ over_object ?_
  rintro ⟨j⟩
  have h0 := residue_map_eq_zero_of_germ_mem (point_of_mem_open V p hp) (by trivial)
    (c₁.etale_coordinate j - c₂.etale_coordinate j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [comp_app_top_apply, comp_app_top_apply]
  exact h0

end Pair

theorem ideal_map_le_of_sub_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem map_ideal_eq_of_sub_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (ideal_map_le_of_sub_mem φ ψ J h₁) (ideal_map_le_of_sub_mem ψ φ J h₂)

section h_arg_11573

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def coordinate_change_stalk_map (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (chart_overlap_point_base c₁ c₂ p hp h).symm) ≫
    (chart_overlap_to_base c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ p hp h)

def etale_chart_stalk_map (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (chart_overlap_point_maps_to c₁ c₂ p hp h).symm) ≫
    (chart_overlap_map c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ p hp h)

theorem change_stalk_map_eq (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    coordinate_change_stalk_map c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (chart_overlap_point_base c₁ c₂ p hp h).symm) ≫
        (chart_overlap_to_base c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ p hp h) := rfl

theorem chart_stalk_map_eq (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) :
    etale_chart_stalk_map c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (chart_overlap_point_maps_to c₁ c₂ p hp h).symm) ≫
        (chart_overlap_map c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ p hp h) := rfl

theorem chart_stalk_difference_mem (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : etale_charts_compatible_at c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (coordinate_change_stalk_map c₁ c₂ p hp h).hom a
        - (etale_chart_stalk_map c₁ c₂ p hp h).hom a
        ∈ Ideal.map (etale_chart_stalk_map c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (etale_chart_stalk_map c₁ c₂ p hp h).hom a
        - (coordinate_change_stalk_map c₁ c₂ p hp h).hom a
        ∈ Ideal.map (coordinate_change_stalk_map c₁ c₂ p hp h).hom J) :
    Ideal.map (coordinate_change_stalk_map c₁ c₂ p hp h).hom J
      = Ideal.map (etale_chart_stalk_map c₁ c₂ p hp h).hom J :=
  map_ideal_eq_of_sub_mem _ _ J h₁ h₂

theorem coordinate_change_stalk_ideal (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : etale_charts_compatible_at c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (coordinate_change_stalk_map c₁ c₂ p hp h).hom a
        - (etale_chart_stalk_map c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (etale_chart_stalk_map c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (coordinate_change_stalk_map c₁ c₂ p hp h).hom J) :
    Ideal.map (coordinate_change_stalk_map c₁ c₂ p hp h).hom J
      = Ideal.map (etale_chart_stalk_map c₁ c₂ p hp h).hom J := by
  refine chart_stalk_difference_mem c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((coordinate_change_stalk_map c₁ c₂ p hp h).hom a
      - (etale_chart_stalk_map c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end h_arg_11573

end SchemeGeometry_7
