import Mathlib
import R.CoordinateEqAppTop_M08729

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

abbrev affine_space_iso_spec (k : Type u) [Field k] (v : Type u) :
    affine_space k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def polynomial_to_affine_sections_1 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(affine_space k v, ⊤) :=
  ((affine_space_iso_spec k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def sections_to_polynomial (k : Type u) [Field k] (v : Type u) :
    Γ(affine_space k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((affine_space_iso_spec k v).inv.appTop).hom

private theorem inv_app_top_hom_app_top {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem iso_app_top_cancel {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem global_sections_equiv_apply (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    polynomial_to_affine_sections_1 k v p =
      (affine_space_iso_spec k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem global_sections_equiv_symm_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affine_space k v, ⊤)) :
    sections_to_polynomial k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affine_space_iso_spec k v).inv.appTop s) := rfl

theorem polynomial_sections_left_inverse (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(sections_to_polynomial k v) ⇑(polynomial_to_affine_sections_1 k v) := by
  intro p
  rw [global_sections_equiv_apply, global_sections_equiv_symm_apply, inv_app_top_hom_app_top]
  simp

theorem polynomial_sections_right_inverse (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(sections_to_polynomial k v) ⇑(polynomial_to_affine_sections_1 k v) := by
  intro s
  rw [global_sections_equiv_symm_apply, global_sections_equiv_apply, Iso.hom_inv_id_apply,
    iso_app_top_cancel]

def polynomial_global_sections_equiv (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(affine_space k v, ⊤) where
  toFun := polynomial_to_affine_sections_1 k v
  invFun := sections_to_polynomial k v
  left_inv := polynomial_sections_left_inverse k v
  right_inv := polynomial_sections_right_inverse k v
  map_mul' := map_mul (polynomial_to_affine_sections_1 k v)
  map_add' := map_add (polynomial_to_affine_sections_1 k v)

theorem global_sections_equiv_apply_1 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    polynomial_global_sections_equiv k v p =
      (affine_space_iso_spec k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem polynomial_sections_symm_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affine_space k v, ⊤)) :
    (polynomial_global_sections_equiv k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affine_space_iso_spec k v).inv.appTop s) := rfl

private theorem affine_coordinate_eq_spec_variable (k : Type u) [Field k] (v : Type u) (i : v) :
    (affine_space_iso_spec k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem global_sections_equiv_variable (k : Type u) [Field k] (v : Type u) (i : v) :
    polynomial_global_sections_equiv k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [global_sections_equiv_apply_1, ← affine_coordinate_eq_spec_variable k v i, iso_app_top_cancel]

@[simp]
theorem polynomial_sections_symm_coord (k : Type u) [Field k] (v : Type u) (i : v) :
    (polynomial_global_sections_equiv k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← global_sections_equiv_variable k v i, RingEquiv.symm_apply_apply]

theorem global_sections_equiv_const (k : Type u) [Field k] (v : Type u) (c : k) :
    polynomial_global_sections_equiv k v (MvPolynomial.C c) =
      (structure_morphism_2 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [global_sections_equiv_apply_1]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (affine_space_iso_spec k v).inv.appTop
      ((structure_morphism_2 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, iso_app_top_cancel]

theorem basic_open_coord_eq_spec_open (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (affine_space k v).basicOpen (polynomial_global_sections_equiv k v p) =
      (affine_space_iso_spec k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [global_sections_equiv_apply_1, Scheme.preimage_basicOpen]
  rfl

theorem basic_open_eq_preimage_spec (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (affine_space k v).basicOpen (polynomial_global_sections_equiv k v p) =
      (affine_space_iso_spec k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [basic_open_coord_eq_spec_open, basicOpen_eq_of_affine]

end SchemeGeometry_7

end
