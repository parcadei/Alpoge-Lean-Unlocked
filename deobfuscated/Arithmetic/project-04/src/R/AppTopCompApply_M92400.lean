import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.AlgebraMapEqEquivAeval_M51935
import R.OpenPolynomialMapOverBase_M36733
import R.JacobianBasicOpen_M51970
import R.StandardSmoothPolynomialSystem_M81682
import R.AffineCoordinateEqSpecVariable_M34720
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def affine_equation_polynomial (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem sections_equiv_graph_polynomial (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (affine_equation_polynomial k M n q F j) = F j :=
  (polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def affine_coordinate_embedding (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem injective_graph_column_index (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (affine_coordinate_embedding.{u} M n q s) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) x
      = Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) y :=
    congrArg ULift.down h
  have hxy : x = y := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := by simpa using h'
        exact congrArg Sum.inl hab
      | inr j => simp at h'
    | inr i =>
      cases y with
      | inl b => simp at h'
      | inr j =>
        simp only [Sum.elim_inr, Sum.inr.injEq] at h'
        exact congrArg Sum.inr (hs h')
  exact congrArg ULift.up hxy

def selected_jacobian_matrix (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (affine_equation_polynomial k M n q F j)

theorem selected_jacobian_apply (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    selected_jacobian_matrix k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (affine_equation_polynomial k M n q F j) := rfl

def graph_coordinates_1 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => affine_equation_polynomial k M n q F j) i.down

theorem graph_coordinates_inl (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    graph_coordinates_1 k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem graph_coordinates_inr (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    graph_coordinates_1 k M n q F (ULift.up (Sum.inr j)) = affine_equation_polynomial k M n q F j := rfl

private theorem graph_selected_minor_det (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (selected_column_matrix (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)).det =
      (selected_jacobian_matrix k M n q F s).det := by
  have height_linear_forms_le : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have h_mem_2113 : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (selected_column_matrix (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (affine_equation_polynomial k M n q F j))
          0 (selected_jacobian_matrix k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, selected_column_matrix_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) =
            (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) a b
        by_cases h : a = b
        · subst h
          rw [MvPolynomial.pderiv_X_self, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne h]
          exact h_mem_2113 _ _ fun hc => h (Sum.inl_injective (height_linear_forms_le _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine h_mem_2113 _ _ ?_
        intro hc
        have hc' := height_linear_forms_le _ _ hc
        simp at hc'
      | inr j => rfl
  have dif_105 := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (selected_column_matrix (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at dif_105
  exact dif_105.symm

theorem graph_coordinate_substitution (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s) =
      polynomial_presentation_equiv (graph_coordinates_1 k M n q F) (selected_jacobian_matrix k M n q F s).det := by
  have h := graph_selected_minor_det k M n q F s
  show polynomial_presentation_equiv (graph_coordinates_1 k M n q F)
      (selected_column_matrix (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)).det =
    polynomial_presentation_equiv (graph_coordinates_1 k M n q F) (selected_jacobian_matrix k M n q F s).det
  rw [h]

def affine_coordinate_section_1 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (selected_jacobian_matrix k M n q F s).det

theorem chart_coordinates_eq (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    affine_coordinate_section_1 k M n q F s =
      polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm
          (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))) := by
  have h := graph_coordinate_substitution k M n q F s
  unfold affine_coordinate_section_1
  rw [h, AlgEquiv.symm_apply_apply]

def graph_system_morphism_1 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (polynomial_system_data (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))) ⟶
      Spec (CommRingCat.of (polynomial_family_type_2 (graph_coordinates_1 k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (polynomial_family_type_2 (graph_coordinates_1 k M n q F))
      (polynomial_system_data (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))))

theorem open_immersion_graph_chart (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (graph_system_morphism_1 k M n q F s) := by
  unfold graph_system_morphism_1
  infer_instance

instance chart_source_open_immersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (graph_system_morphism_1 k M n q F s) :=
  open_immersion_graph_chart k M n q F s

def jacobian_minor_section (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (polynomial_family_type_2 (graph_coordinates_1 k M n q F))) :=
  ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (affine_coordinate_section_1 k M n q F s)).ι ≫
    (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom))

private def spec_iso_of_ring_equiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem is_iso_spec_map_ring_equiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(spec_iso_of_ring_equiv e).inv, ?_, ?_⟩
  · exact (spec_iso_of_ring_equiv e).hom_inv_id
  · exact (spec_iso_of_ring_equiv e).inv_hom_id

theorem open_immersion_graph_morphism (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (jacobian_minor_section k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom))) :=
    is_iso_spec_map_ring_equiv ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv)
  unfold jacobian_minor_section
  infer_instance

instance chart_target_open_immersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (jacobian_minor_section k M n q F s) :=
  open_immersion_graph_morphism k M n q F s

private theorem scheme_comp_base_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem range_comp_base {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (scheme_comp_base_apply f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, scheme_comp_base_apply f g x⟩

private theorem image_comp_base {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (scheme_comp_base_apply f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, scheme_comp_base_apply f g x⟩

private theorem iso_image_preimage_open {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ⇑e.hom.base '' ((e.hom ⁻¹ᵁ U : X.Opens) : Set ↥X) = (U : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⇑e.inv.base y, ?_, Scheme.inv_hom_apply e y⟩
    show ⇑e.hom.base (⇑e.inv.base y) ∈ (U : Set ↥Y)
    rw [Scheme.inv_hom_apply e y]
    exact hy

private theorem iso_image_eq_inverse_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem preimage_basic_open_ring_equiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  have h2 : (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))
      = (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)) := by
    have h2' : (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
        = (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)) :=
      basicOpen_eq_of_affine _
    exact h2'.symm
  have h3 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        ((Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)))
      = (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))) :=
    Scheme.preimage_basicOpen (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) _
  have h4 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((e.symm.toRingHom) (e a)) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom))) (e a)).symm
  have h5 : (e.symm.toRingHom) (e a) = a := by simp
  have abv_100 : (Spec (CommRingCat.of A)).basicOpen
               ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have pri_108 : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact abv_100
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    iso_image_eq_inverse_preimage (spec_iso_of_ring_equiv e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) pri_108)

theorem graph_map_range (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(graph_system_morphism_1 k M n q F s).base =
      Set.range ⇑(jacobian_minor_section k M n q F s).base := by
  have hL : Set.range ⇑(graph_system_morphism_1 k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)) :
        Set (PrimeSpectrum (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))) :=
    jacobian_basic_open (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)
  have hR1 : Set.range ⇑(jacobian_minor_section k M n q F s).base
      = ⇑((affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s)).ι).base :=
    range_comp_base
      (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s)).ι)
      ((affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s)).ι).base
      = (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s) :
          (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have h_loc_6769 : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s)
      = (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (selected_jacobian_matrix k M n q F s).det) :=
    basic_open_eq_preimage_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (selected_jacobian_matrix k M n q F s).det
  have h_loc_16501 : ⇑(affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s) :
          (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (selected_jacobian_matrix k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [h_loc_6769]
    exact iso_image_preimage_open (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (selected_jacobian_matrix k M n q F s).det)
  have dif_105 : (selected_jacobian_matrix k M n q F s).det
      = ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv)
          (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)) := by
    rw [graph_coordinate_substitution]
    simp
  have h_loc_24821 : ⇑(Spec.map (CommRingCat.ofHom
        ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (selected_jacobian_matrix k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)) :
          Set (PrimeSpectrum (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))) := by
    rw [dif_105]
    exact preimage_basic_open_ring_equiv ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv)
      (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))
  have h_loc_17363 : Set.range ⇑(jacobian_minor_section k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (polynomial_family_of_variable_assignment (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)) :
          Set (PrimeSpectrum (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))) := by
    rw [hR1, hD, image_comp_base, h_loc_16501]
    exact h_loc_24821
  exact hL.trans h_loc_17363.symm

def graph_system_projection (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (polynomial_system_data (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))) ≅
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (graph_system_morphism_1 k M n q F s) (jacobian_minor_section k M n q F s)
    (graph_map_range k M n q F s)

theorem graph_iso_inv_comp_chart (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (graph_system_projection k M n q F s).inv ≫ graph_system_morphism_1 k M n q F s =
      jacobian_minor_section k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (graph_system_morphism_1 k M n q F s)
    (jacobian_minor_section k M n q F s) (graph_map_range k M n q F s)

def graph_system_morphism (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (polynomial_system_data (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (polynomial_system_data (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s))))

private theorem graph_presentation_inverse_map (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))) (MvPolynomial.X i)
      = graph_coordinates_1 k M n q F i := by
  simp [algebra_map_eq_equiv_aeval]

private theorem graph_presentation_inverse_comp_algebra_map (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [algebra_map_eq_equiv_aeval, MvPolynomial.algebraMap_eq]

private theorem app_top_comp_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem open_polynomial_morphism_factorization (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    open_polynomial_morphism k M n q F
        ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (affine_coordinate_section_1 k M n q F s)) =
      (graph_system_projection k M n q F s).inv ≫ graph_system_morphism k M n q F s ≫
        (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have mem_bot_of_is_algebraic : jacobian_minor_section k M n q F s =
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (affine_coordinate_section_1 k M n q F s)).ι ≫
        (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : graph_system_morphism k M n q F s =
      graph_system_morphism_1 k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))) :=
    polynomial_system_spec_comp (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)
  have twisted_real_part_cosine_bound : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (polynomial_family_type_2 (graph_coordinates_1 k M n q F))) ⟶ Z),
      (graph_system_projection k M n q F s).inv ≫ graph_system_morphism_1 k M n q F s ≫ g
        = jacobian_minor_section k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, graph_iso_inv_comp_chart]
  have key : (graph_system_projection k M n q F s).inv ≫ graph_system_morphism k M n q F s ≫
        (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s)).ι ≫
          (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (polynomial_family_type_2 (graph_coordinates_1 k M n q F))))) ≫
              (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, twisted_real_part_cosine_bound, mem_bot_of_is_algebraic, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s)).ι ≫
          (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (polynomial_family_type_2 (graph_coordinates_1 k M n q F))))) ≫
              (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s)).ι ≫
          structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, graph_presentation_inverse_comp_algebra_map k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (open_polynomial_morphism k M n q F
          ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (affine_coordinate_section_1 k M n q F s)).ι ≫
          (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (polynomial_family_type_2 (graph_coordinates_1 k M n q F))))) ≫
              (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (polynomial_sections_symm_apply k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (polynomial_sections_symm_coord k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (graph_coordinates_1 k M n q F i) := by
      rw [← graph_presentation_inverse_map k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((polynomial_presentation_equiv (graph_coordinates_1 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (polynomial_family_type_2 (graph_coordinates_1 k M n q F)))))))
        (MvPolynomial.X i)).symm
    have spe_100 : (Scheme.Hom.appTop (affine_space_iso_spec k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (graph_coordinates_1 k M n q F i))
        = polynomial_global_sections_equiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (graph_coordinates_1 k M n q F i) :=
      (global_sections_equiv_apply_1 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (graph_coordinates_1 k M n q F i)).symm
    rw [app_top_comp_apply, app_top_comp_apply, app_top_comp_apply, e1, e2, spe_100]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [graph_coordinates_inl, global_sections_equiv_variable]
      exact app_left_coordinate k M n q F _ a
    | inr j =>
      rw [graph_coordinates_inr, sections_equiv_graph_polynomial]
      exact app_chart_coordinate k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (open_polynomial_map_over_base k M n q F _).trans hA.symm
  · exact hB

theorem smooth_open_polynomial_morphism (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (open_polynomial_morphism k M n q F
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (affine_coordinate_section_1 k M n q F s))) := by
  have eval2_smul_of_is_homogeneous : Smooth (graph_system_morphism k M n q F s) :=
    smooth_polynomial_system_spec (graph_coordinates_1 k M n q F) (affine_coordinate_embedding.{u} M n q s)
      (injective_graph_column_index M n q s hs)
  rw [open_polynomial_morphism_factorization k M n q F s]
  infer_instance

end SchemeGeometry_7

end
