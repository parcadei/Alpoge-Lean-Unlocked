import P.FieldValuedPoint_M38506
import P.AbelianCoordinateCompatibilityHolds_M26622

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace is_dedekind_extension

variable {K : Ground_1} (t : ℕ)

abbrev group_scheme_carrier : Type := Abelianization (FreeGroup (Fin t))

abbrev affine_group_element (K : Ground_1) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (group_scheme_carrier t)))).asOver (Spec (.of K))

def units_equiv_characters (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (group_scheme_carrier t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def monoid_algebra_eval {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (group_scheme_carrier t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (units_equiv_characters t R u) fun _ _ => Commute.all _ _

theorem map_unit_evaluation {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    monoid_algebra_eval t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (monoid_algebra_eval t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [monoid_algebra_eval]
  · have h : units_equiv_characters t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (units_equiv_characters t R u) := by
      ext
      simp [units_equiv_characters]
    simp [monoid_algebra_eval, h]

def field_valued_point_equiv {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (specMap_1 i) ⟶ affine_group_element t K) :=
  letI := i.toAlgebra
  (units_equiv_characters t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := group_scheme_carrier t) (A := R)).trans Spec.mapMulEquiv)

theorem field_point_left_eq_spec_map {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (field_valued_point_equiv t i u).left = Spec.map (CommRingCat.ofHom (monoid_algebra_eval t i u)) := by
  letI := i.toAlgebra
  have h : (field_valued_point_equiv t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (group_scheme_carrier t) (units_equiv_characters t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def hom_tensor_mul_equiv : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : AbelianVariety_1 K)

def embedding_comparison_of_local_bounds : SemiAbelianExtension K where
  toGrp := A.toGrp ⊗ Grp.mk (affine_group_element t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ affine_group_element t K))
  base := A
  proj := fst _ _
  t := t
  witt_transform_of_linear_independent i := hom_tensor_mul_equiv.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (field_valued_point_equiv t i).toMonoidHom)
  units_map_naturality {R S} _ _ i f u := by
    let h : Over.mk (specMap_1 (f.comp i)) ⟶ Over.mk (specMap_1 i) := Over.homMk (specMap_1 f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ field_valued_point_equiv t i u = field_valued_point_equiv t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, field_point_left_eq_spec_map, field_point_left_eq_spec_map, map_unit_evaluation]
      exact (Spec.map_comp (CommRingCat.ofHom (monoid_algebra_eval t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (specMap_1 i) ⟶ A.X) (field_valued_point_equiv t i u) =
        lift (1 : Over.mk (specMap_1 (f.comp i)) ⟶ A.X) (field_valued_point_equiv t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  algebra_map_injective i _ _ hab := (field_valued_point_equiv t i).injective (congrArg Prod.snd (hom_tensor_mul_equiv.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(field_valued_point_equiv t i).symm (P ≫ snd _ _), ?_⟩
      apply hom_tensor_mul_equiv.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (hom_tensor_mul_equiv.apply_symm_apply ((1 : _ ⟶ A.X), field_valued_point_equiv t i u))
  affine_chart_of_ideal_span x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[affine_group_element t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (affine_group_element t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end is_dedekind_extension

open is_dedekind_extension in
theorem dedekind_extension : is_dedekind_extension := fun _ A t => ⟨embedding_comparison_of_local_bounds t A, rfl, rfl⟩

end

end AbelianSetting_1.SemiAbelianExtension
