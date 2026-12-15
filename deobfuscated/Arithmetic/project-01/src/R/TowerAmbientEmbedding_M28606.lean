import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.MapComapClosedImmersion_M18840
import R.SchemeTowerOver_M88987
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def noetherian_of_ideal_morphism_condition : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), ideal_morphism_condition π Z → AlgebraicGeometry.IsNoetherian X'

structure TowerAmbientEmbedding {S : Scheme.{u}} (s : SchemeTowerOver S) (n : ℕ) : Type (u + 1) where
  embedding_comparison_of_general_type : Scheme.{u}
  emb : s.obj n ⟶ embedding_comparison_of_general_type
  is_closed_immersion_emb : AlgebraicGeometry.IsClosedImmersion emb
  noetherian_of_le_length : n ≤ s.length → AlgebraicGeometry.IsNoetherian embedding_comparison_of_general_type

private theorem closed_immersion_iso_zero_comp {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : SchemeTowerOver S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem extended_model_noetherian (hno : noetherian_of_ideal_morphism_condition.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (exists_extended_bound_model Z) := by
  have := hA
  exact hno A (exists_extended_bound_model Z) (exists_extended_bound_model.proj Z) Z (exists_extended_bound_model.projection_ideal_compatible Z)

private theorem comap_image_closed_immersion {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (ideal_sheaf_image_1 σ J).comap σ = J := by
  have h : ideal_sheaf_image_1 σ J = J.map σ := rfl
  rw [h]
  exact map_comap_closed_immersion σ J

private theorem preimage_support_subset_comap {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem lift_of_ideal_morphism (hres : scheme_resolution_property_3.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : ideal_morphism_condition f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ exists_extended_bound_model (ideal_sheaf_image_1 σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ exists_extended_bound_model.proj (ideal_sheaf_image_1 σ J) = f ≫ σ ∧
      τ.ker = transform_ideal_sheaf (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ J)) (ideal_sheaf_image_1 σ J) σ.ker := by
  have hπ : ideal_morphism_condition (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ J)) (ideal_sheaf_image_1 σ J) :=
    exists_extended_bound_model.projection_ideal_compatible _
  have hcomap : (ideal_sheaf_image_1 σ J).comap σ = J := comap_image_closed_immersion σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((ideal_sheaf_image_1 σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (preimage_support_subset_comap σ (ideal_sheaf_image_1 σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, h_loc_9372, h_loc_2490⟩ := hres A (exists_extended_bound_model (ideal_sheaf_image_1 σ J)) S' σ
    (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ J)) (ideal_sheaf_image_1 σ J) hπ hsupp
  rw [hcomap] at h_loc_2490
  have hab : h_loc_2490.lift f hf.1 ≫ ψ = f := h_loc_2490.free_algebra_lift_comp f hf.1
  have hba : hf.lift ψ h_loc_2490.1 ≫ f = ψ := hf.free_algebra_lift_comp ψ h_loc_2490.1
  have h_loc_16513 : h_loc_2490.lift f hf.1 ≫ hf.lift ψ h_loc_2490.1 = 𝟙 S'' := by
    refine hf.scheme_lift_unique hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have h_loc_23853 : hf.lift ψ h_loc_2490.1 ≫ h_loc_2490.lift f hf.1 = 𝟙 _ := by
    refine h_loc_2490.scheme_lift_unique h_loc_2490.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (h_loc_2490.lift f hf.1) := ⟨⟨hf.lift ψ h_loc_2490.1, h_loc_16513, h_loc_23853⟩⟩
  refine ⟨h_loc_2490.lift f hf.1 ≫
      (transform_ideal_sheaf (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ J)) (ideal_sheaf_image_1 σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← h_loc_9372, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem closed_stage_resolution (hres : scheme_resolution_property_3.{u})
    (h_arg_6242 : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ exists_extended_bound_model (ideal_sheaf_image_1 σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ exists_extended_bound_model.proj (ideal_sheaf_image_1 σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = transform_ideal_sheaf (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ (s.center n)))
          (ideal_sheaf_image_1 σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact lift_of_ideal_morphism hres σ (s.center n) (s.map n) (s.boundary_lt_eq n hn) hc

private def closed_stage_resolution_data (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ exists_extended_bound_model (ideal_sheaf_image_1 σ (s.center n)) :=
  (closed_stage_resolution hres hno s n hn A σ hσ hA hc).choose

private theorem ambient_resolution_of_closed_immersion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (closed_stage_resolution_data hres hno s n hn A σ hσ hA hc) :=
  (closed_stage_resolution hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem ambient_center_of_closed_immersion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    closed_stage_resolution_data hres hno s n hn A σ hσ hA hc ≫ exists_extended_bound_model.proj (ideal_sheaf_image_1 σ (s.center n)) =
      s.map n ≫ σ :=
  (closed_stage_resolution hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem ambient_lift_of_closed_immersion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (closed_stage_resolution_data hres hno s n hn A σ hσ hA hc).ker =
      transform_ideal_sheaf (exists_extended_bound_model.proj (ideal_sheaf_image_1 σ (s.center n)))
        (ideal_sheaf_image_1 σ (s.center n)) σ.ker :=
  (closed_stage_resolution hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def initial_ambient_embedding {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) : TowerAmbientEmbedding s 0 where
  embedding_comparison_of_general_type := X
  emb := s.isoZero.hom ≫ ι
  is_closed_immersion_emb := closed_immersion_iso_zero_comp ι s
  noetherian_of_le_length := fun _ => inferInstance

private def ambient_tower_extension (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : TowerAmbientEmbedding s n) :
    Σ t : TowerAmbientEmbedding s (n + 1), (t.embedding_comparison_of_general_type ⟶ st.embedding_comparison_of_general_type) :=
  if h : n < s.length then
    ⟨{ embedding_comparison_of_general_type := exists_extended_bound_model (ideal_sheaf_image_1 st.emb (s.center n))
       emb := closed_stage_resolution_data hres hno s n h st.embedding_comparison_of_general_type st.emb st.is_closed_immersion_emb
         (st.noetherian_of_le_length (Nat.le_of_lt h)) (center_eq_comap_1 n h)
       is_closed_immersion_emb := ambient_resolution_of_closed_immersion hres hno s n h st.embedding_comparison_of_general_type st.emb
         st.is_closed_immersion_emb (st.noetherian_of_le_length (Nat.le_of_lt h)) (center_eq_comap_1 n h)
       noetherian_of_le_length := fun _ =>
         extended_model_noetherian hno (st.noetherian_of_le_length (Nat.le_of_lt h))
           (ideal_sheaf_image_1 st.emb (s.center n)) },
     exists_extended_bound_model.proj (ideal_sheaf_image_1 st.emb (s.center n))⟩
  else
    ⟨{ embedding_comparison_of_general_type := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       is_closed_immersion_emb := inferInstance
       noetherian_of_le_length := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem ambient_embedding_step_aux (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : TowerAmbientEmbedding s n) (h : n < s.length) :
    ideal_morphism_condition (ambient_tower_extension hres hno s center_eq_comap_1 n st).2 (ideal_sheaf_image_1 st.emb (s.center n)) := by
  unfold ambient_tower_extension
  rw [dif_pos h]
  exact exists_extended_bound_model.projection_ideal_compatible _

private theorem ambient_embedding_successor (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : TowerAmbientEmbedding s n) :
    (ambient_tower_extension hres hno s center_eq_comap_1 n st).1.emb ≫ (ambient_tower_extension hres hno s center_eq_comap_1 n st).2 =
      s.map n ≫ st.emb := by
  unfold ambient_tower_extension
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact ambient_center_of_closed_immersion hres hno s n h st.embedding_comparison_of_general_type st.emb st.is_closed_immersion_emb
      (st.noetherian_of_le_length (Nat.le_of_lt h)) (center_eq_comap_1 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem ambient_embedding_step_spec (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) {S : Scheme.{u}} (s : SchemeTowerOver S)
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : TowerAmbientEmbedding s n) (h : n < s.length) :
    (ambient_tower_extension hres hno s center_eq_comap_1 n st).1.emb.ker =
      transform_ideal_sheaf (ambient_tower_extension hres hno s center_eq_comap_1 n st).2
        (ideal_sheaf_image_1 st.emb (s.center n)) st.emb.ker := by
  unfold ambient_tower_extension
  rw [dif_pos h]
  exact ambient_lift_of_closed_immersion hres hno s n h st.embedding_comparison_of_general_type st.emb st.is_closed_immersion_emb
    (st.noetherian_of_le_length (Nat.le_of_lt h)) (center_eq_comap_1 n h)

private def closed_immersion_tower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, TowerAmbientEmbedding s n := fun n =>
  Nat.rec (motive := fun n => TowerAmbientEmbedding s n) (initial_ambient_embedding ι s)
    (fun m st => (ambient_tower_extension hres hno s center_eq_comap_1 m st).1) n

private def closed_center_sequence {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (closed_immersion_tower ι s hres hno center_eq_comap_1 (n + 1)).embedding_comparison_of_general_type ⟶ (closed_immersion_tower ι s hres hno center_eq_comap_1 n).embedding_comparison_of_general_type :=
  (ambient_tower_extension hres hno s center_eq_comap_1 n (closed_immersion_tower ι s hres hno center_eq_comap_1 n)).2

private theorem exists_ambient_tower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    ideal_morphism_condition (closed_center_sequence ι s hres hno center_eq_comap_1 n)
      (ideal_sheaf_image_1 (closed_immersion_tower ι s hres hno center_eq_comap_1 n).emb (s.center n)) :=
  ambient_embedding_step_aux hres hno s center_eq_comap_1 n (closed_immersion_tower ι s hres hno center_eq_comap_1 n) hn

def lift_closed_immersion_tower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : SchemeTowerOver X where
  length := s.length
  obj := fun n => (closed_immersion_tower ι s hres hno center_eq_comap_1 n).embedding_comparison_of_general_type
  map := fun n => closed_center_sequence ι s hres hno center_eq_comap_1 n
  isoZero := Iso.refl X
  center := fun n => ideal_sheaf_image_1 (closed_immersion_tower ι s hres hno center_eq_comap_1 n).emb (s.center n)
  boundary_lt_eq := fun n hn => exists_ambient_tower ι s hres hno center_eq_comap_1 n hn

def tower_of_center_compatibility {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).obj n :=
  (closed_immersion_tower ι s hres hno center_eq_comap_1 n).emb

@[simp]
theorem closed_immersion_center_comparison {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).length = s.length := rfl

theorem extend_tower_closed_immersion {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).obj 0 = X := rfl

theorem closed_immersion_center_compatibility {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).isoZero = Iso.refl X := rfl

@[simp]
theorem center_component_compatibility {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).center n =
      ideal_sheaf_image_1 (tower_of_center_compatibility ι s hres hno center_eq_comap_1 n) (s.center n) := rfl

theorem tower_resolution_of_center_condition {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).obj n) :=
  (closed_immersion_tower ι s hres hno center_eq_comap_1 n).noetherian_of_le_length hn

theorem closed_immersion_tower_centers {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (tower_of_center_compatibility ι s hres hno center_eq_comap_1 n) :=
  (closed_immersion_tower ι s hres hno center_eq_comap_1 n).is_closed_immersion_emb

theorem component_kernel_comap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    tower_of_center_compatibility ι s hres hno center_eq_comap_1 0 = s.isoZero.hom ≫ ι := rfl

theorem tower_component_kernel_comap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    tower_of_center_compatibility ι s hres hno center_eq_comap_1 (n + 1) ≫ (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).map n =
      s.map n ≫ tower_of_center_compatibility ι s hres hno center_eq_comap_1 n :=
  ambient_embedding_successor hres hno s center_eq_comap_1 n (closed_immersion_tower ι s hres hno center_eq_comap_1 n)

theorem closed_immersion_tower_comparison {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (tower_of_center_compatibility ι s hres hno center_eq_comap_1 (n + 1)).ker =
      transform_ideal_sheaf ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).map n)
        ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).center n)
        (tower_of_center_compatibility ι s hres hno center_eq_comap_1 n).ker :=
  ambient_embedding_step_spec hres hno s center_eq_comap_1 n (closed_immersion_tower ι s hres hno center_eq_comap_1 n) hn

theorem closed_immersion_resolution_comparison {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    blowup_sequences_compatible ι s.blowup_sequence_of_tower_with_centers (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).blowup_sequence_of_tower_with_centers := by
  refine ⟨rfl, ⟨fun i _ => tower_of_center_compatibility ι s hres hno center_eq_comap_1 i,
    fun i _ => closed_immersion_tower_centers ι s hres hno center_eq_comap_1 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show tower_of_center_compatibility ι s hres hno center_eq_comap_1 (i + 1) ≫
        (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).blowup_sequence_of_tower_with_centers.transition_map i =
      s.blowup_sequence_of_tower_with_centers.transition_map i ≫ tower_of_center_compatibility ι s hres hno center_eq_comap_1 i
    rw [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.tower_of_centers_transition_map]
    exact tower_component_kernel_comap ι s hres hno center_eq_comap_1 i
  · intro i _
    rfl
  · intro i hi
    show (tower_of_center_compatibility ι s hres hno center_eq_comap_1 (i + 1)).ker =
      transform_ideal_sheaf ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).blowup_sequence_of_tower_with_centers.transition_map i)
        ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).blowup_sequence_of_tower_with_centers.center i)
        (tower_of_center_compatibility ι s hres hno center_eq_comap_1 i).ker
    rw [SchemeTowerOver.tower_of_centers_transition_map]
    exact closed_immersion_tower_comparison ι s hres hno center_eq_comap_1 i hi

end SchemeGeometry_7
