import Mathlib
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure MarkedScheme (k : Type u) [Field k] where
  embedding_comparison_of_general_type : Scheme.{u}
  ideal : embedding_comparison_of_general_type.IdealSheafData
  boundary : List embedding_comparison_of_general_type.IdealSheafData
  structure_morphism_to_spec : embedding_comparison_of_general_type ⟶ Spec (CommRingCat.of k)
  center : embedding_comparison_of_general_type.IdealSheafData

private theorem comap_iso_hom_inv_1 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace MarkedScheme

variable {k : Type u} [Field k]

def eventually_siegel_family_estimate (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) : MarkedScheme k where
  embedding_comparison_of_general_type := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  structure_morphism_to_spec := e.hom ≫ D.structure_morphism_to_spec
  center := D.center.comap e.hom

@[simp]
theorem comparison_transport_embedding (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).embedding_comparison_of_general_type = A := rfl

@[simp]
theorem transport_ideal_1 (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem transport_boundary (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem transport_structure_morphism (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).structure_morphism_to_spec = e.hom ≫ D.structure_morphism_to_spec := rfl

@[simp]
theorem transport_center_eq_comap (D : MarkedScheme k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).center = D.center.comap e.hom := rfl

private theorem ideal_sheaf_data_congr {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (MarkedScheme.mk A I B f C : MarkedScheme K) = MarkedScheme.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem transport_refl (D : MarkedScheme k) : D.eventually_siegel_family_estimate (Iso.refl D.embedding_comparison_of_general_type) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact ideal_sheaf_data_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end MarkedScheme

def marked_scheme_property {k : Type u} [Field k] (P : MarkedScheme.{u} k → Prop) : Prop :=
  ∀ (D : MarkedScheme.{u} k) (A : Scheme.{u}) (e : A ≅ D.embedding_comparison_of_general_type), P D → P (D.eventually_siegel_family_estimate e)

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def exp_bound_of_based_comparison (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) : MarkedScheme.{u} k where
  embedding_comparison_of_general_type := s.toSchemeTowerOver.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  structure_morphism_to_spec := s.proj i ≫ p
  center := s.toSchemeTowerOver.center i

@[simp]
theorem stage_comparison_embedding (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).embedding_comparison_of_general_type = s.toSchemeTowerOver.obj i := rfl

@[simp]
theorem stage_ideal_1 (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).ideal = s.ideal i := rfl

@[simp]
theorem stage_boundary (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).boundary = s.boundary i := rfl

@[simp]
theorem stage_structure_map_2 (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).structure_morphism_to_spec = s.proj i ≫ p := rfl

@[simp]
theorem stage_center (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).center = s.toSchemeTowerOver.center i := rfl

private theorem stage_congr {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : IdealSheafTowerWithProjections q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toSchemeTowerOver.obj a) (h2 : Z = d.toSchemeTowerOver.obj b) :
    (d.exp_bound_of_based_comparison a).eventually_siegel_family_estimate (eqToIso h1) = (d.exp_bound_of_based_comparison b).eventually_siegel_family_estimate (eqToIso h2) := by
  subst hab
  rfl

variable (s : IdealSheafTowerWithProjections p I m E)
  (t : IdealSheafTowerWithProjections (s.proj s.toSchemeTowerOver.length ≫ p) (s.ideal s.toSchemeTowerOver.length) m
    (s.boundary s.toSchemeTowerOver.length))

theorem extend_stage_of_lt (hinv : IdealSheafLocusInvariance.{u}) {i : ℕ} (h : i < s.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison i =
      (s.exp_bound_of_based_comparison i).eventually_siegel_family_estimate (eqToIso (extend_obj_of_le_length s t (le_of_lt h))) := by
  have hle : i ≤ s.toSchemeTowerOver.length := le_of_lt h
  have h1 : s.initial_tower_ideal t i =
      (s.ideal i).comap (eqToHom (extend_obj_of_le_length s t hle)) :=
    extend_ideal_of_le_length s t hle
  have h2 : s.initial_tower_boundary t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (extend_obj_of_le_length s t hle))) :=
    extend_boundary_of_le s t hle
  have h3 : s.tower_projection t i ≫ p =
      eqToHom (extend_obj_of_le_length s t hle) ≫ (s.proj i ≫ p) := by
    rw [extend_proj_of_le_length s t hle, Category.assoc]
  have h4 : (s.initial_scheme_tower t).center i =
      (s.toSchemeTowerOver.center i).comap (eqToHom (extend_obj_of_le_length s t hle)) :=
    append_center_of_lt_length s t h
  exact MarkedScheme.ideal_sheaf_data_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem extend_stage_at_length (hinv : IdealSheafLocusInvariance.{u}) :
    (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison s.toSchemeTowerOver.length =
      ((t.exp_bound_of_based_comparison 0).eventually_siegel_family_estimate t.toSchemeTowerOver.isoZero.symm).eventually_siegel_family_estimate
        (eqToIso (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))) := by
  have h1 : s.initial_tower_ideal t s.toSchemeTowerOver.length =
      ((t.ideal 0).comap t.toSchemeTowerOver.isoZero.inv).comap
        (eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))) := by
    rw [extend_ideal_of_le_length s t (le_refl s.toSchemeTowerOver.length), t.eq_zero_of_pderiv_closed, comap_iso_hom_inv_1]
  have h2 : s.initial_tower_boundary t s.toSchemeTowerOver.length =
      ((t.boundary 0).map (fun J => J.comap t.toSchemeTowerOver.isoZero.inv)).map
        (fun J => J.comap (eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length)))) := by
    rw [extend_boundary_of_le s t (le_refl s.toSchemeTowerOver.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, comap_iso_hom_inv_1]
  have h3 : s.tower_projection t s.toSchemeTowerOver.length ≫ p =
      eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length)) ≫
        (t.toSchemeTowerOver.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toSchemeTowerOver.length ≫ p))) := by
    rw [extend_proj_of_le_length s t (le_refl s.toSchemeTowerOver.length), t.proj_zero]
    simp
  have h4 : (s.initial_scheme_tower t).center s.toSchemeTowerOver.length =
      ((t.toSchemeTowerOver.center 0).comap t.toSchemeTowerOver.isoZero.inv).comap
        (eqToHom (extend_obj_of_le_length s t (le_refl s.toSchemeTowerOver.length))) :=
    append_center_at_length_2 s t
  exact MarkedScheme.ideal_sheaf_data_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_stage_iso (hinv : IdealSheafLocusInvariance.{u}) {i : ℕ} (h : s.toSchemeTowerOver.length < i) :
    (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison i =
      (t.exp_bound_of_based_comparison (i - s.toSchemeTowerOver.length)).eventually_siegel_family_estimate
        (eqToIso (concat_obj_of_length_lt_1 s t h)) := by
  have h1 : s.initial_tower_ideal t i =
      (t.ideal (i - s.toSchemeTowerOver.length)).comap (eqToHom (concat_obj_of_length_lt_1 s t h)) :=
    concat_ideal_after_length s t h
  have h2 : s.initial_tower_boundary t i =
      (t.boundary (i - s.toSchemeTowerOver.length)).map
        (fun J => J.comap (eqToHom (concat_obj_of_length_lt_1 s t h))) :=
    concat_boundary_of_length_lt s t h
  have h3 : s.tower_projection t i ≫ p =
      eqToHom (concat_obj_of_length_lt_1 s t h) ≫
        (t.proj (i - s.toSchemeTowerOver.length) ≫ (s.proj s.toSchemeTowerOver.length ≫ p)) := by
    rw [concat_proj_of_length_lt s t h]
    simp only [Category.assoc]
  have h4 : (s.initial_scheme_tower t).center i =
      (t.toSchemeTowerOver.center (i - s.toSchemeTowerOver.length)).comap
        (eqToHom (concat_obj_of_length_lt_1 s t h)) :=
    concat_center_of_length_lt s t h
  exact MarkedScheme.ideal_sheaf_data_congr _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem tower_terminal_iso_compatibility (hinv : IdealSheafLocusInvariance.{u}) (h : 0 < t.toSchemeTowerOver.length) :
    (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison ((s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.length) =
      (t.exp_bound_of_based_comparison t.toSchemeTowerOver.length).eventually_siegel_family_estimate
        (eqToIso (append_obj_last s t h)) := by
  have hgt : s.toSchemeTowerOver.length < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := by omega
  have key : (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison (s.toSchemeTowerOver.length + t.toSchemeTowerOver.length) =
      (t.exp_bound_of_based_comparison t.toSchemeTowerOver.length).eventually_siegel_family_estimate
        (eqToIso (append_obj_last s t h)) := by
    rw [concat_stage_iso s t hinv hgt]
    exact stage_congr t (by omega) _ _
  exact key

theorem append_preserves_stage_property (hinv : IdealSheafLocusInvariance.{u}) (P : MarkedScheme.{u} k → Prop)
    (hP : marked_scheme_property P)
    (hs : ∀ i < s.toSchemeTowerOver.length, P (s.exp_bound_of_based_comparison i))
    (ht : ∀ i < t.toSchemeTowerOver.length, P (t.exp_bound_of_based_comparison i))
    (i : ℕ) (hi : i < (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.length) :
    P ((s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison i) := by
  have hN : i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length := hi
  rcases lt_trichotomy i s.toSchemeTowerOver.length with hlt | heq | hgt
  · rw [extend_stage_of_lt s t hinv hlt]
    exact hP (s.exp_bound_of_based_comparison i) _ _ (hs i hlt)
  · subst heq
    rw [extend_stage_at_length s t hinv]
    exact hP _ _ _ (hP (t.exp_bound_of_based_comparison 0) _ _ (ht 0 (by omega)))
  · rw [concat_stage_iso s t hinv hgt]
    exact hP (t.exp_bound_of_based_comparison (i - s.toSchemeTowerOver.length)) _ _
      (ht (i - s.toSchemeTowerOver.length) (by omega))

end IdealSheafTowerWithProjections

end SchemeGeometry_7

end
