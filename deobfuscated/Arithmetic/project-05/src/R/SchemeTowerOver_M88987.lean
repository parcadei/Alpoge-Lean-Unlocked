import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure SchemeTowerOver (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  boundary_lt_eq : ∀ i, i < length → ideal_morphism_condition (map i) (center i)

namespace SchemeTowerOver

variable {X : Scheme.{u}}

def proj (d : SchemeTowerOver X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem proj_zero_1 (d : SchemeTowerOver X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem proj_succ (d : SchemeTowerOver X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def tower_map (d : SchemeTowerOver X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ tower_map d i k

private def bivariate_to_trivariate_substitution (d : SchemeTowerOver X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ tower_map d i (j - i)

private theorem eq_to_hom_comp_tower_map_of_zero (d : SchemeTowerOver X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ tower_map d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : tower_map d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem coordinate_substitution_refl (d : SchemeTowerOver X) (i : ℕ) :
    bivariate_to_trivariate_substitution d (le_refl i) = 𝟙 (d.obj i) :=
  eq_to_hom_comp_tower_map_of_zero d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem tower_map_zero_1 (d : SchemeTowerOver X) (i : ℕ) :
    tower_map d i 0 = 𝟙 (d.obj i) := rfl

private theorem tower_map_succ_2 (d : SchemeTowerOver X) (i k : ℕ) :
    tower_map d i (k + 1) = d.map (i + k) ≫ tower_map d i k := rfl

private theorem transition_map_comp_eq_to_hom (d : SchemeTowerOver X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem tower_map_length_congr (d : SchemeTowerOver X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    tower_map d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ tower_map d i k' := by
  subst h
  simp

private theorem tower_map_start_congr (d : SchemeTowerOver X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    tower_map d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ tower_map d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem tower_map_comp (d : SchemeTowerOver X) (i a b : ℕ) :
    tower_map d (i + a) b ≫ tower_map d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ tower_map d i (a + b) := by
  induction b with
  | zero =>
      show tower_map d (i + a) 0 ≫ tower_map d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ tower_map d i a
      rw [tower_map_zero_1, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [tower_map_succ_2, Category.assoc, ih, ← Category.assoc,
        transition_map_comp_eq_to_hom d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem tower_map_eq_transport (d : SchemeTowerOver X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    bivariate_to_trivariate_substitution d h = eqToHom (congrArg d.obj hk) ≫ tower_map d i k := by
  subst hk
  unfold bivariate_to_trivariate_substitution
  rw [tower_map_length_congr d i (show i + k - i = k by omega)]
  simp

private theorem coordinate_substitution_trans (d : SchemeTowerOver X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    bivariate_to_trivariate_substitution d hjl ≫ bivariate_to_trivariate_substitution d hij = bivariate_to_trivariate_substitution d (hij.trans hjl) := by
  rw [tower_map_eq_transport d hjl (l - j) (by omega), tower_map_eq_transport d hij (j - i) (by omega),
    tower_map_eq_transport d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    tower_map_start_congr d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [tower_map_comp d i (j - i) (l - j)]
  simp

def tower_1 (d : SchemeTowerOver X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := bivariate_to_trivariate_substitution d (leOfHom f.unop)
  map_id n := coordinate_substitution_refl d n.unop
  map_comp f g := (coordinate_substitution_trans d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem tower_functor_obj_op (d : SchemeTowerOver X) (i : ℕ) : d.tower_1.obj (op i) = d.obj i := rfl

private theorem tower_map_one (d : SchemeTowerOver X) (i : ℕ) :
    tower_map d i 1 = d.map i := by
  show d.map (i + 0) ≫ tower_map d i 0 = d.map i
  exact Category.comp_id _

private theorem eq_to_hom_comp_tower_map (d : SchemeTowerOver X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ tower_map d i k' = tower_map d i k := by
  subst h
  simp

private theorem coordinate_substitution_succ (d : SchemeTowerOver X) (i : ℕ) (h : i ≤ i + 1) :
    bivariate_to_trivariate_substitution d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := eq_to_hom_comp_tower_map d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold bivariate_to_trivariate_substitution
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact tower_map_one d i

@[simp]
theorem tower_map_succ (d : SchemeTowerOver X) (i : ℕ) :
    d.tower_1.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  coordinate_substitution_succ d i (Nat.le_succ i)

theorem transition_ideal_morphism_condition (d : SchemeTowerOver X) (i : ℕ) (hi : i < d.length) :
    ideal_morphism_condition (d.tower_1.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.boundary_lt_eq i hi
  rw [tower_map_succ]
  exact h

def blowup_sequence_of_tower_with_centers (d : SchemeTowerOver X) : BlowupSequence_1 X where
  length := d.length
  tower_1 := d.tower_1
  isoZero := d.isoZero
  center := d.center
  boundary_lt_eq := fun i hi => transition_ideal_morphism_condition d i hi

@[simp]
theorem scheme_tower_of_centers_length (d : SchemeTowerOver X) : d.blowup_sequence_of_tower_with_centers.length = d.length := rfl

@[simp]
theorem tower_of_centers_functor (d : SchemeTowerOver X) : d.blowup_sequence_of_tower_with_centers.tower_1 = d.tower_1 := rfl

theorem tower_of_centers_obj_1 (d : SchemeTowerOver X) (i : ℕ) : d.blowup_sequence_of_tower_with_centers.extend_by_product i = d.obj i := rfl

@[simp]
theorem tower_center_eq (d : SchemeTowerOver X) (i : ℕ) : d.blowup_sequence_of_tower_with_centers.center i = d.center i := rfl

@[simp]
theorem tower_of_centers_iso_zero (d : SchemeTowerOver X) : d.blowup_sequence_of_tower_with_centers.isoZero = d.isoZero := rfl

@[simp]
theorem tower_of_centers_transition_map (d : SchemeTowerOver X) (i : ℕ) : d.blowup_sequence_of_tower_with_centers.transition_map i = d.map i :=
  tower_map_succ d i

@[simp]
theorem structure_morphism_eq_proj (d : SchemeTowerOver X) (i : ℕ) : d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le 0) = 𝟙 (d.blowup_sequence_of_tower_with_centers.extend_by_product 0) :=
        d.blowup_sequence_of_tower_with_centers.tower_1.map_id (op 0)
      have h1 : d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le 0) ≫ d.blowup_sequence_of_tower_with_centers.isoZero.hom :=
        BlowupSequence_1.structure_morphism_eq_descend d.blowup_sequence_of_tower_with_centers 0
      have h2 : d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = d.blowup_sequence_of_tower_with_centers.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ j) = d.map j :=
        (BlowupSequence_1.descend_eq_tower_map d.blowup_sequence_of_tower_with_centers (Nat.le_succ j)).trans (tower_map_succ d j)
      have h3 : d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ j) ≫ d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j
          = d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (j + 1) :=
        BlowupSequence_1.transition_comp_structure_morphism d.blowup_sequence_of_tower_with_centers (Nat.le_succ j)
      have h5 : d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ j) ≫ d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def to_scheme_tower (s : BlowupSequence_1 X) : SchemeTowerOver X where
  length := s.length
  obj := s.extend_by_product
  map := s.transition_map
  isoZero := s.isoZero
  center := s.center
  boundary_lt_eq := fun i hi => s.transition_is_blowup i hi

@[simp]
theorem to_scheme_tower_length (s : BlowupSequence_1 X) : (to_scheme_tower s).length = s.length := rfl

@[simp]
theorem to_scheme_tower_obj (s : BlowupSequence_1 X) (i : ℕ) : (to_scheme_tower s).obj i = s.extend_by_product i := rfl

@[simp]
theorem to_scheme_tower_map (s : BlowupSequence_1 X) (i : ℕ) : (to_scheme_tower s).map i = s.transition_map i := rfl

@[simp]
theorem to_scheme_tower_center (s : BlowupSequence_1 X) (i : ℕ) : (to_scheme_tower s).center i = s.center i := rfl

@[simp]
theorem tower_iso_zero (s : BlowupSequence_1 X) : (to_scheme_tower s).isoZero = s.isoZero := rfl

theorem to_tower_proj_eq (s : BlowupSequence_1 X) (i : ℕ) : proj (to_scheme_tower s) i = s.structure_morphism_to_spec i := by
  induction i with
  | zero =>
    have h1 : s.tower_1.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.tower_1.obj (Opposite.op 0)) :=
      s.tower_1.map_id (Opposite.op 0)
    have h2 : s.structure_morphism_to_spec 0 = s.isoZero.hom := by
      rw [BlowupSequence_1.structure_morphism_eq_descend, BlowupSequence_1.descend_eq_tower_map, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (to_scheme_tower s).map i ≫ proj (to_scheme_tower s) i = s.structure_morphism_to_spec (i + 1)
    rw [ih]
    show s.transition_map i ≫ s.structure_morphism_to_spec i = s.structure_morphism_to_spec (i + 1)
    rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_structure_morphism]

end SchemeTowerOver

def trivial_scheme_tower (X : Scheme.{u}) : SchemeTowerOver X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  boundary_lt_eq := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem empty_tower_length_1 (X : Scheme.{u}) : (trivial_scheme_tower X).length = 0 := rfl

@[simp]
theorem constant_tower_obj (X : Scheme.{u}) (i : ℕ) : (trivial_scheme_tower X).obj i = X := rfl

@[simp]
theorem trivial_tower_map (X : Scheme.{u}) (i : ℕ) : (trivial_scheme_tower X).map i = 𝟙 X := rfl

@[simp]
theorem trivial_tower_center (X : Scheme.{u}) (i : ℕ) : (trivial_scheme_tower X).center i = ⊤ := rfl

@[simp]
theorem constant_tower_iso_zero (X : Scheme.{u}) :
    (trivial_scheme_tower X).isoZero = Iso.refl X := rfl

structure IdealSheafTowerWithProjections {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends SchemeTowerOver X where
  proj : ∀ i : ℕ, toSchemeTowerOver.obj i ⟶ X
  proj_zero : proj 0 = toSchemeTowerOver.isoZero.hom
  proj_succ : ∀ i : ℕ, proj (i + 1) = toSchemeTowerOver.map i ≫ proj i
  ideal : ∀ i : ℕ, (toSchemeTowerOver.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toSchemeTowerOver.obj i).IdealSheafData
  eq_zero_of_pderiv_closed : ideal 0 = I.comap toSchemeTowerOver.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toSchemeTowerOver.isoZero.hom)
  invariant_boundary_lt_eq : ∀ i, i < toSchemeTowerOver.length →
    ((toSchemeTowerOver.center i).support : Set ↥(toSchemeTowerOver.obj i)) ⊆ order_at_least_locus (ideal i) m
  smooth_boundary_strata : ∀ i, i < toSchemeTowerOver.length →
    AlgebraicGeometry.Smooth ((toSchemeTowerOver.center i).subschemeι ≫ proj i ≫ p)
  boundary_open_subscheme_property : ∀ i, i < toSchemeTowerOver.length →
    boundary_resolution_condition (proj i ≫ p) (toSchemeTowerOver.center i) (boundary i)
  boundary_index_lt_1 : ∀ i, i < toSchemeTowerOver.length →
    pullback_ideal_sheaf (toSchemeTowerOver.map i) (toSchemeTowerOver.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toSchemeTowerOver.map i)
  local_index_lt : ∀ i, i < toSchemeTowerOver.length →
    boundary (i + 1) =
      (boundary i).map (transform_ideal_sheaf (toSchemeTowerOver.map i) (toSchemeTowerOver.center i)) ++
        [pullback_ideal_sheaf (toSchemeTowerOver.map i) (toSchemeTowerOver.center i)]

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem tower_proj_eq (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.proj i = SchemeTowerOver.proj d.toSchemeTowerOver i := by
  induction i with
  | zero =>
      rw [SchemeTowerOver.proj_zero_1]
      exact d.proj_zero
  | succ i ih =>
      rw [d.proj_succ i, SchemeTowerOver.proj_succ, ih]

theorem tower_projection_eq_structure_map (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.proj i = d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i :=
  (d.tower_proj_eq i).trans (SchemeTowerOver.structure_morphism_eq_proj d.toSchemeTowerOver i).symm

private theorem center_support_subset_order_locus_1 (d : IdealSheafTowerWithProjections p I m E) (i : ℕ)
    (hi : i < d.toSchemeTowerOver.length) :
    ((d.toSchemeTowerOver.center i).support : Set ↥(d.toSchemeTowerOver.obj i)) ⊆
      order_at_least_locus (d.ideal i) m :=
  d.invariant_boundary_lt_eq i hi

private theorem center_smooth_over_base (d : IdealSheafTowerWithProjections p I m E) (i : ℕ)
    (hi : i < d.toSchemeTowerOver.length) :
    AlgebraicGeometry.Smooth
      ((d.toSchemeTowerOver.center i).subschemeι ≫ d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i ≫ p) := by
  have h := d.smooth_boundary_strata i hi
  rw [tower_projection_eq_structure_map d i] at h
  exact h

private theorem center_boundary_condition (d : IdealSheafTowerWithProjections p I m E) (i : ℕ)
    (hi : i < d.toSchemeTowerOver.length) :
    boundary_resolution_condition (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i ≫ p) (d.toSchemeTowerOver.center i)
      (d.boundary i) := by
  have h := d.boundary_open_subscheme_property i hi
  rw [d.tower_projection_eq_structure_map i] at h
  exact h

private theorem exceptional_pow_mul_transform (d : IdealSheafTowerWithProjections p I m E) (i : ℕ)
    (hi : i < d.toSchemeTowerOver.length) :
    pullback_ideal_sheaf (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i)
          (show (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.extend_by_product i).IdealSheafData from d.toSchemeTowerOver.center i) ^ m *
        (show (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.extend_by_product (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.extend_by_product i).IdealSheafData from d.ideal i).comap
        (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i) := by
  have key := d.boundary_index_lt_1 i hi
  have h : d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i = d.toSchemeTowerOver.map i :=
    SchemeTowerOver.tower_of_centers_transition_map d.toSchemeTowerOver i
  rw [h]
  exact key

private theorem boundary_succ_eq_transform_append (d : IdealSheafTowerWithProjections p I m E) (i : ℕ)
    (hi : i < d.toSchemeTowerOver.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (transform_ideal_sheaf (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i) (d.toSchemeTowerOver.center i)) ++
        [pullback_ideal_sheaf (d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i) (d.toSchemeTowerOver.center i)] := by
  have key := d.local_index_lt i hi
  have h : d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers.transition_map i = d.toSchemeTowerOver.map i :=
    SchemeTowerOver.tower_of_centers_transition_map d.toSchemeTowerOver i
  rw [h]
  exact key

def boundary_tower_of_maximal (d : IdealSheafTowerWithProjections p I m E) : IdealBoundarySequence p I m E where
  toBlowupSequence_1 := d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers
  ideal := d.ideal
  boundary := d.boundary
  eq_zero_of_pderiv_closed := d.eq_zero_of_pderiv_closed
  boundary_zero := d.boundary_zero
  smooth_boundary_strata := fun i hi => center_smooth_over_base d i hi
  boundary_open_subscheme_property := fun i hi => center_boundary_condition d i hi
  invariant_boundary_lt_eq := fun i hi => center_support_subset_order_locus_1 d i hi
  boundary_index_lt_1 := fun i hi => exceptional_pow_mul_transform d i hi
  local_index_lt := fun i hi => boundary_succ_eq_transform_append d i hi

@[simp]
theorem maximal_boundary_tower (d : IdealSheafTowerWithProjections p I m E) :
    d.boundary_tower_of_maximal.toBlowupSequence_1 = d.toSchemeTowerOver.blowup_sequence_of_tower_with_centers := rfl

@[simp]
theorem induced_tower_length (d : IdealSheafTowerWithProjections p I m E) :
    d.boundary_tower_of_maximal.toBlowupSequence_1.length = d.toSchemeTowerOver.length := rfl

theorem boundary_tower_obj_eq (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.toBlowupSequence_1.extend_by_product i = d.toSchemeTowerOver.obj i := rfl

@[simp]
theorem boundary_tower_ideal_eq (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.ideal i = d.ideal i := rfl

@[simp]
theorem boundary_tower_of_maximal_boundary (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.boundary i = d.boundary i := rfl

@[simp]
theorem boundary_tower_center_eq (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.toBlowupSequence_1.center i = d.toSchemeTowerOver.center i := rfl

theorem boundary_tower_transition_eq (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.toBlowupSequence_1.transition_map i = d.toSchemeTowerOver.map i :=
  SchemeTowerOver.tower_of_centers_transition_map d.toSchemeTowerOver i

theorem boundary_tower_structure_map (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec i = d.proj i :=
  (SchemeTowerOver.structure_morphism_eq_proj d.toSchemeTowerOver i).trans (d.tower_proj_eq i).symm

@[simp]
theorem boundary_morphism_eq_proj_comp (d : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    d.boundary_tower_of_maximal.boundary_structure_morphism i = d.proj i ≫ p := by
  rw [IdealBoundarySequence.boundary_structure_map_eq, boundary_tower_structure_map]
  rfl

@[simp]
theorem maximal_boundary_tower_data (d : IdealSheafTowerWithProjections p I m E) :
    d.boundary_tower_of_maximal.boundary_product_ideal = d.ideal d.toSchemeTowerOver.length := rfl

private theorem structure_morphism_zero_2 (s : IdealBoundarySequence p I m E) :
    s.toBlowupSequence_1.structure_morphism_to_spec 0 = (SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1).isoZero.hom := by
  have h1 : s.toBlowupSequence_1.tower_1.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toBlowupSequence_1.tower_1.obj (Opposite.op 0)) :=
    s.toBlowupSequence_1.tower_1.map_id (Opposite.op 0)
  show s.toBlowupSequence_1.structure_morphism_to_spec 0 = s.toBlowupSequence_1.isoZero.hom
  rw [BlowupSequence_1.structure_morphism_eq_descend, BlowupSequence_1.descend_eq_tower_map, h1, Category.id_comp]

private theorem structure_morphism_succ (s : IdealBoundarySequence p I m E) (i : ℕ) :
    s.toBlowupSequence_1.structure_morphism_to_spec (i + 1) =
      (SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1).map i ≫ s.toBlowupSequence_1.structure_morphism_to_spec i := by
  show s.toBlowupSequence_1.structure_morphism_to_spec (i + 1)
      = s.toBlowupSequence_1.transition_map i ≫ s.toBlowupSequence_1.structure_morphism_to_spec i
  rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.transition_comp_structure_morphism]

def compatible_tower_of_centers (s : IdealBoundarySequence p I m E) : IdealSheafTowerWithProjections p I m E where
  toSchemeTowerOver := SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1
  proj := fun i => s.toBlowupSequence_1.structure_morphism_to_spec i
  proj_zero := structure_morphism_zero_2 s
  proj_succ := fun i => structure_morphism_succ s i
  ideal := s.ideal
  boundary := s.boundary
  eq_zero_of_pderiv_closed := s.eq_zero_of_pderiv_closed
  boundary_zero := s.boundary_zero
  invariant_boundary_lt_eq := fun i hi => s.invariant_boundary_lt_eq i hi
  smooth_boundary_strata := fun i hi => s.smooth_boundary_strata i hi
  boundary_open_subscheme_property := fun i hi => s.boundary_open_subscheme_property i hi
  boundary_index_lt_1 := fun i hi => s.boundary_index_lt_1 i hi
  local_index_lt := fun i hi => s.local_index_lt i hi

@[simp]
theorem compatible_tower_underlying (s : IdealBoundarySequence p I m E) :
    (compatible_tower_of_centers s).toSchemeTowerOver = SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1 := rfl

@[simp]
theorem compatible_tower_length (s : IdealBoundarySequence p I m E) :
    (compatible_tower_of_centers s).toSchemeTowerOver.length = s.toBlowupSequence_1.length := rfl

@[simp]
theorem center_tower_projection (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (compatible_tower_of_centers s).proj i = s.toBlowupSequence_1.structure_morphism_to_spec i := rfl

@[simp]
theorem compatible_tower_map (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (compatible_tower_of_centers s).toSchemeTowerOver.map i = s.toBlowupSequence_1.transition_map i := rfl

@[simp]
theorem compatible_tower_ideal (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (compatible_tower_of_centers s).ideal i = s.ideal i := rfl

@[simp]
theorem compatible_tower_boundary (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (compatible_tower_of_centers s).boundary i = s.boundary i := rfl

@[simp]
theorem compatible_tower_center (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (compatible_tower_of_centers s).toSchemeTowerOver.center i = s.toBlowupSequence_1.center i := rfl

end IdealSheafTowerWithProjections

def ideal_sheaf_tower {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : IdealSheafTowerWithProjections p I m E where
  toSchemeTowerOver := trivial_scheme_tower X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  proj_succ := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  eq_zero_of_pderiv_closed := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  invariant_boundary_lt_eq := fun i hi => absurd hi (Nat.not_lt_zero i)
  smooth_boundary_strata := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_open_subscheme_property := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_index_lt_1 := fun i hi => absurd hi (Nat.not_lt_zero i)
  local_index_lt := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem ideal_sheaf_tower_base {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (ideal_sheaf_tower p I m E).toSchemeTowerOver = trivial_scheme_tower X := rfl

@[simp]
theorem ideal_sheaf_tower_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (ideal_sheaf_tower p I m E).toSchemeTowerOver.length = 0 := rfl

@[simp]
theorem initial_tower_obj {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (ideal_sheaf_tower p I m E).toSchemeTowerOver.obj i = X := rfl

@[simp]
theorem ideal_sheaf_tower_center {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (ideal_sheaf_tower p I m E).toSchemeTowerOver.center i = ⊤ := rfl

@[simp]
theorem trivial_tower_projection_eq_id {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (ideal_sheaf_tower p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem constant_tower_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (ideal_sheaf_tower p I m E).ideal i = I := rfl

@[simp]
theorem constant_tower_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (ideal_sheaf_tower p I m E).boundary i = E := rfl

@[simp]
theorem maximal_boundary_tower_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (ideal_sheaf_tower p I m E).boundary_tower_of_maximal.toBlowupSequence_1.length = 0 := rfl

end SchemeGeometry_7
