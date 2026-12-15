import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def encode_extended_order : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem dimension_index_bot : encode_extended_order ⊥ = 0 := rfl

theorem succ_bound_coe (n : ℕ∞) : encode_extended_order (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def scheme_complexity (X : Scheme.{u}) : ℕ := encode_extended_order (topologicalKrullDim ↥X)

theorem scheme_complexity_eq (X : Scheme.{u}) : scheme_complexity X = encode_extended_order (topologicalKrullDim ↥X) := rfl

theorem scheme_complexity_mono (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    scheme_complexity X ≤ scheme_complexity Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [scheme_complexity_eq, hX, dimension_index_bot]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have h_ne_zero_726 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro analytic_polynomial_condition_of_special_linear
      rw [analytic_polynomial_condition_of_special_linear, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp h_ne_zero_726
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have h_le_4241 : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have h_ne_218 : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact h_le_4241 hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using h_ne_218
      lift b to ℕ using h_le_4241
      simpa using hab
    rw [scheme_complexity_eq X, scheme_complexity_eq Y, ← ha, ← hb, succ_bound_coe, succ_bound_coe]
    omega

structure SchemeOverField : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  structure_morphism_to_spec : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] SchemeOverField.instField

theorem SchemeOverField.scheme_with_ideal_mk_congr {k : Type u} [h_loc_6061 : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @SchemeOverField.mk k h_loc_6061 X p I m E = @SchemeOverField.mk k h_loc_6061 X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev SchemeOverField.dim (T : SchemeOverField.{u}) : ℕ := scheme_complexity T.scheme

theorem SchemeOverField.trdeg_quotient_of_ker_aeval (T : SchemeOverField.{u}) : T.dim = scheme_complexity T.scheme := rfl

structure SchemeOverField.theta_value_entry_nonvanishing (T : SchemeOverField.{u}) : Prop where
  charZero : CharZero T.base
  membership_eq : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec
  sheaf_membership_identity : is_admissible_center T.ideal
  one_le_mult : 1 ≤ T.mult
  quasi_compact : AlgebraicGeometry.QuasiCompact T.structure_morphism_to_spec
  smooth : AlgebraicGeometry.Smooth T.structure_morphism_to_spec
  scheme_compatibility : ideal_sheaves_over_field T.structure_morphism_to_spec T.boundary

theorem SchemeOverField.theta_value_entry_nonvanishing.base_char_zero {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    CharZero T.base := h.charZero

theorem SchemeOverField.theta_value_entry_nonvanishing.smooth_structure_morphism_1 {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h.smooth

theorem SchemeOverField.theta_value_entry_nonvanishing.structure_map_locally_finite_type {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := h.membership_eq

theorem SchemeOverField.theta_value_entry_nonvanishing.structure_map_quasi_compact {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.QuasiCompact T.structure_morphism_to_spec := h.quasi_compact

theorem SchemeOverField.theta_value_entry_nonvanishing.admissible_center_tower_invariant {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    is_admissible_center T.ideal := h.sheaf_membership_identity

theorem SchemeOverField.theta_value_entry_nonvanishing.boundary_condition {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    ideal_sheaves_over_field T.structure_morphism_to_spec T.boundary := h.scheme_compatibility

theorem SchemeOverField.theta_value_entry_nonvanishing.multiplicity_pos {T : SchemeOverField.{u}} (h : T.theta_value_entry_nonvanishing) :
    1 ≤ T.mult := h.one_le_mult

structure IdealBoundarySequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends BlowupSequence_1 X where
  ideal : ∀ i : ℕ, (toBlowupSequence_1.extend_by_product i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSequence_1.extend_by_product i).IdealSheafData
  eq_zero_of_pderiv_closed : ideal 0 = I.comap toBlowupSequence_1.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toBlowupSequence_1.isoZero.hom)
  smooth_boundary_strata : ∀ i, i < toBlowupSequence_1.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSequence_1.center i).subschemeι ≫ toBlowupSequence_1.structure_morphism_to_spec i ≫ p)
  boundary_open_subscheme_property : ∀ i, i < toBlowupSequence_1.length →
    boundary_resolution_condition (toBlowupSequence_1.structure_morphism_to_spec i ≫ p) (toBlowupSequence_1.center i) (boundary i)
  invariant_boundary_lt_eq : ∀ i, i < toBlowupSequence_1.length →
    ((toBlowupSequence_1.center i).support : Set ↥(toBlowupSequence_1.extend_by_product i)) ⊆ order_at_least_locus (ideal i) m
  boundary_index_lt_1 : ∀ i, i < toBlowupSequence_1.length →
    pullback_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toBlowupSequence_1.transition_map i)
  local_index_lt : ∀ i, i < toBlowupSequence_1.length →
    boundary (i + 1) =
      (boundary i).map (transform_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i)) ++
        [pullback_ideal_sheaf (toBlowupSequence_1.transition_map i) (toBlowupSequence_1.center i)]

namespace IdealBoundarySequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundary_structure_morphism (s : IdealBoundarySequence p I m E) (i : ℕ) :
    s.toBlowupSequence_1.extend_by_product i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSequence_1.structure_morphism_to_spec i ≫ p

theorem boundary_structure_map_eq (s : IdealBoundarySequence p I m E) (i : ℕ) :
    s.boundary_structure_morphism i = s.toBlowupSequence_1.structure_morphism_to_spec i ≫ p := rfl

def exists_nonzero_poly_vanishing_on_exceptional (s : IdealBoundarySequence p I m E) (i : ℕ) :
    (s.toBlowupSequence_1.extend_by_product (i + 1)).IdealSheafData :=
  pullback_ideal_sheaf (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i)

theorem exceptional_ideal_eq_comap (s : IdealBoundarySequence p I m E) (i : ℕ) :
    s.exists_nonzero_poly_vanishing_on_exceptional i = (s.toBlowupSequence_1.center i).comap (s.toBlowupSequence_1.transition_map i) := rfl

def boundary_product_ideal (s : IdealBoundarySequence p I m E) :
    (s.toBlowupSequence_1.extend_by_product s.toBlowupSequence_1.length).IdealSheafData :=
  s.ideal s.toBlowupSequence_1.length

theorem terminal_ideal_eq (s : IdealBoundarySequence p I m E) :
    s.boundary_product_ideal = s.ideal s.toBlowupSequence_1.length := rfl

def terminal_product_ideal (s : IdealBoundarySequence p I m E) :
    List (s.toBlowupSequence_1.extend_by_product s.toBlowupSequence_1.length).IdealSheafData :=
  s.boundary s.toBlowupSequence_1.length

theorem terminal_boundary_eq (s : IdealBoundarySequence p I m E) :
    s.terminal_product_ideal = s.boundary s.toBlowupSequence_1.length := rfl

def boundary_sequence_admissible_1 (s : IdealBoundarySequence p I m E) : Prop :=
  order_at_least_locus s.boundary_product_ideal m = ∅

theorem terminal_iff_order_locus_empty (s : IdealBoundarySequence p I m E) :
    s.boundary_sequence_admissible_1 ↔ order_at_least_locus s.boundary_product_ideal m = ∅ := Iff.rfl

end IdealBoundarySequence

def empty_blowup_sequence (X : Scheme.{u}) : BlowupSequence_1 X where
  length := 0
  tower_1 := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  boundary_lt_eq := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem empty_tower_length (X : Scheme.{u}) : (empty_blowup_sequence X).length = 0 := rfl

def ideal_boundary_sequence_extension {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : IdealBoundarySequence p I m E where
  toBlowupSequence_1 := empty_blowup_sequence X
  ideal := fun _ => I.comap (empty_blowup_sequence X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (empty_blowup_sequence X).isoZero.hom)
  eq_zero_of_pderiv_closed := rfl
  boundary_zero := rfl
  smooth_boundary_strata := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_open_subscheme_property := fun i hi => absurd hi (Nat.not_lt_zero i)
  invariant_boundary_lt_eq := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_index_lt_1 := fun i hi => absurd hi (Nat.not_lt_zero i)
  local_index_lt := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem initial_tower_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (ideal_boundary_sequence_extension p I m E).toBlowupSequence_1.length = 0 := rfl

abbrev SchemeOverField.UltrafilterSpecialization (T : SchemeOverField.{u}) : Type (u + 1) :=
  IdealBoundarySequence T.structure_morphism_to_spec T.ideal T.mult T.boundary

def scheme_parameter_type : Type (u + 1) := ∀ T : SchemeOverField.{u}, T.UltrafilterSpecialization

theorem scheme_parameter_type.tower_heq_of_eq (L : scheme_parameter_type.{u})
    {T T' : SchemeOverField.{u}} (h : T = T') :
    HEq (L T).toBlowupSequence_1 (L T').toBlowupSequence_1 := by
  subst h; rfl

def scheme_parameter : scheme_parameter_type.{u} :=
  fun (T : SchemeOverField.{u}) => ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary

structure SchemeDataPair : Type (u + 1) where
  scheme_condition_12 : scheme_parameter_type.{u}
  scheme_with_ideal_condition : scheme_parameter_type.{u}

def scheme_data_pair : SchemeDataPair.{u} where
  scheme_condition_12 := scheme_parameter
  scheme_with_ideal_condition := scheme_parameter

section h_arg_13624

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundary_sequence_admissible (s : IdealBoundarySequence p I m E) : Prop :=
  ∀ i, i < s.toBlowupSequence_1.length → ∀ J : (s.toBlowupSequence_1.extend_by_product i).IdealSheafData,
    ((s.toBlowupSequence_1.center i).support : Set ↥(s.toBlowupSequence_1.extend_by_product i)) ⊆
        (J.support : Set ↥(s.toBlowupSequence_1.extend_by_product i)) →
      J ≤ s.toBlowupSequence_1.center i

theorem ideal_zero (s : IdealBoundarySequence p I m E) :
    s.ideal 0 = I.comap (s.toBlowupSequence_1.structure_morphism_to_spec 0) := by
  rw [s.eq_zero_of_pderiv_closed, s.toBlowupSequence_1.structure_morphism_zero]

theorem initial_boundary (s : IdealBoundarySequence p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toBlowupSequence_1.structure_morphism_to_spec 0)) := by
  rw [s.boundary_zero, s.toBlowupSequence_1.structure_morphism_zero]

theorem exceptional_mul_transform (s : IdealBoundarySequence p I 1 E) (i : ℕ)
    (h : i < s.toBlowupSequence_1.length) :
    pullback_ideal_sheaf (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toBlowupSequence_1.transition_map i) := by
  have hs := s.boundary_index_lt_1 i h
  rwa [pow_one] at hs

theorem center_ideal_condition (s : IdealBoundarySequence p I 1 E)
    (hmax : boundary_sequence_admissible s) (i : ℕ) (h : i < s.toBlowupSequence_1.length) :
    ideal_sheaf_relation (s.ideal i) (s.toBlowupSequence_1.center i) := by
  rw [ideal_inclusion_iff_le]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.invariant_boundary_lt_eq i h hx
  rw [order_one_locus_iff_support] at hx'
  exact hx'

def IdealBoundarySequence.boundary_tower_of_maximal (s : IdealBoundarySequence p I 1 E) (hmax : boundary_sequence_admissible s) :
    MarkedBlowupSequence p I E where
  toBlowupSequence_1 := s.toBlowupSequence_1
  ideal := s.ideal
  boundary := s.boundary
  eq_zero_of_pderiv_closed := ideal_zero s
  boundary_zero := initial_boundary s
  smooth_boundary_strata := s.smooth_boundary_strata
  boundary_open_subscheme_property := s.boundary_open_subscheme_property
  center_admissible := fun i h => center_ideal_condition s hmax i h
  boundary_index_lt_1 := fun i h => exceptional_mul_transform s i h
  local_index_lt := s.local_index_lt

@[simp]
theorem IdealBoundarySequence.maximal_boundary_tower (s : IdealBoundarySequence p I 1 E)
    (hmax : boundary_sequence_admissible s) :
    (s.boundary_tower_of_maximal hmax).toBlowupSequence_1 = s.toBlowupSequence_1 := rfl

@[simp]
theorem IdealBoundarySequence.maximal_boundary_tower_data (s : IdealBoundarySequence p I 1 E)
    (hmax : boundary_sequence_admissible s) :
    (s.boundary_tower_of_maximal hmax).boundary_product_ideal = s.boundary_product_ideal := rfl

end h_arg_13624

end SchemeGeometry_7
