import P.ModelLiftingPrinciples_M91906
import P.FgTopOfFiniteExtension_M33116
import P.ExistsHomogeneousSubstitution_M68833

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.ValuedSubfieldPolynomial

section Spread

variable {σ τ : Type} (ι : τ → σ)

def eventually_transfer_to_alg_closed_fields {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def transform_polynomial_variables {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (eventually_transfer_to_alg_closed_fields ι X) P

variable {ι}

theorem transfer_apply_of_injective_slot {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    eventually_transfer_to_alg_closed_fields ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem extend_eq_zero_of_not_mem_range {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    eventually_transfer_to_alg_closed_fields ι y i = 0 := by
  rw [eventually_transfer_to_alg_closed_fields, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem extend_restrict_eq {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : eventually_transfer_to_alg_closed_fields ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact transfer_apply_of_injective_slot hι _ j
  · rw [extend_eq_zero_of_not_mem_range _ hi, hx i hi]

theorem transfer_smul {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    eventually_transfer_to_alg_closed_fields ι (c • y) = c • eventually_transfer_to_alg_closed_fields ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, transfer_apply_of_injective_slot hι]
  · simp only [Pi.smul_apply, extend_eq_zero_of_not_mem_range _ hi, smul_zero]

theorem transfer_injective {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (eventually_transfer_to_alg_closed_fields (L := L) ι) := by
  intro y y' h
  funext j
  rw [← transfer_apply_of_injective_slot hι y j, ← transfer_apply_of_injective_slot hι y' j, h]

theorem aeval_reindexed_polynomial {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (transform_polynomial_variables ι P) = aeval (eventually_transfer_to_alg_closed_fields ι y) P := by
  change aeval y (bind₁ (eventually_transfer_to_alg_closed_fields ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [transfer_apply_of_injective_slot hι, transfer_apply_of_injective_slot hι, aeval_X]
  · rw [extend_eq_zero_of_not_mem_range _ hi, extend_eq_zero_of_not_mem_range _ hi, map_zero]

theorem homogeneous_of_injective_rename {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (transform_polynomial_variables ι P).IsHomogeneous e := by
  have h := hP.aeval (eventually_transfer_to_alg_closed_fields ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [transfer_apply_of_injective_slot hι]
      exact isHomogeneous_X R j
    · rw [extend_eq_zero_of_not_mem_range _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [transform_polynomial_variables] using h

theorem restrict_rename {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    transform_polynomial_variables ι (rename ι G) = G := by
  rw [transform_polynomial_variables, aeval_rename]
  have : (eventually_transfer_to_alg_closed_fields ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => transfer_apply_of_injective_slot hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : HomogeneousPrimeIdeal F)

theorem coordinate_eq_zero_iff_mem (i : Fin (V.M + 1)) : V.exists_geometric_bound_of_generators i = 0 ↔ X i ∈ V.ideal := by
  rw [HomogeneousPrimeIdeal.exists_geometric_bound_of_generators, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem aeval_eq_quotient_map (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.exists_geometric_bound_of_generators P = algebraMap _ V.bombieri_lang_data (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.bombieri_lang_data]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, HomogeneousPrimeIdeal.exists_geometric_bound_of_generators, map_mul, map_mul]

theorem aeval_eq_zero_iff_mem_ideal_1 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.exists_geometric_bound_of_generators P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_eq_quotient_map, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def tangent_minor_cross_identity : Fin (V.M + 1) → V.bombieri_lang_data := fun i => V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem generator_bound_ne_zero (j : Fin (m + 1)) : V.exists_geometric_bound_of_generators (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((coordinate_eq_zero_iff_mem V _).1 h)

theorem generator_eq_zero_off_range {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.exists_geometric_bound_of_generators i = 0 :=
  (coordinate_eq_zero_iff_mem V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem aeval_eq_zero_iff_mem_ideal {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (tangent_minor_cross_identity V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : tangent_minor_cross_identity V ι = (V.exists_geometric_bound_of_generators (ι 0))⁻¹ • V.exists_geometric_bound_of_generators := funext fun i => by
    simp [tangent_minor_cross_identity, div_eq_inv_mul]
  rw [hr, SubfieldPolynomial_2.aeval_smul_of_is_homogeneous hP, mul_eq_zero, aeval_eq_zero_iff_mem_ideal_1]
  simp [generator_bound_ne_zero V hS 0]

def coordinate_field_tuple : Fin (m + 1) → V.coordinate_field_of_two_families := fun j =>
  ⟨tangent_minor_cross_identity V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem coe_restricted_tangent_minor (j : Fin (m + 1)) : (coordinate_field_tuple V hS j : V.bombieri_lang_data) = tangent_minor_cross_identity V ι (ι j) := rfl

theorem adjoin_coordinates_eq_top_2 : IntermediateField.adjoin F (Set.range (coordinate_field_tuple V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (coordinate_field_tuple V hS)) with hA
  have hle : V.coordinate_field_of_two_families ≤ A.map V.coordinate_field_of_two_families.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨coordinate_field_tuple V hS a / coordinate_field_tuple V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := generator_bound_ne_zero V hS 0
      have hb := generator_bound_ne_zero V hS b
      rw [map_div₀]
      change tangent_minor_cross_identity V ι (ι a) / tangent_minor_cross_identity V ι (ι b) = _
      simp only [tangent_minor_cross_identity]
      field_simp
    · rw [generator_eq_zero_off_range V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', h_loc_7969⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext h_loc_7969] at hy'

abbrev lifted_constraint_subspace : ProjectiveImageCriterion F V.coordinate_field_of_two_families where
  M := m
  x := coordinate_field_tuple V hS
  x_zero := by
    apply Subtype.ext
    rw [coe_restricted_tangent_minor]
    simp [tangent_minor_cross_identity, generator_bound_ne_zero V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [coe_restricted_tangent_minor, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (generator_bound_ne_zero V hS b) (generator_bound_ne_zero V hS 0) h'
  integral_comparison_eq := adjoin_coordinates_eq_top_2 V hS

theorem coe_coordinate_eval (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (lifted_constraint_subspace V hS).x (transform_polynomial_variables ι P) : V.coordinate_field_of_two_families) : V.bombieri_lang_data) =
      aeval (tangent_minor_cross_identity V ι) P := by
  have h := congrArg (fun f => f (transform_polynomial_variables ι P))
    (MvPolynomial.comp_aeval (f := (lifted_constraint_subspace V hS).x) V.coordinate_field_of_two_families.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (tangent_minor_cross_identity V ι ∘ ι) (transform_polynomial_variables ι P) = _
  rw [aeval_reindexed_polynomial hι, extend_restrict_eq hι]
  intro i hi
  simp [tangent_minor_cross_identity, generator_eq_zero_off_range V hS hi]

theorem aeval_lift_eq_zero_iff (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (lifted_constraint_subspace V hS).x (transform_polynomial_variables ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← aeval_eq_zero_iff_mem_ideal V hS hP, ← coe_coordinate_eval V hS hι P]
  simp

theorem projective_image_homogeneous_test (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (lifted_constraint_subspace V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← aeval_lift_eq_zero_iff V hS hι hG.rename_isHomogeneous,
    restrict_rename hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem generic_point_of_homogeneous_vanishing {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.DifferentialGenericPoint x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem generic_point_zero_off_range {x : Fin (V.M + 1) → L} (hx : V.DifferentialGenericPoint x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem differential_generic_point_transfer (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : dyadic_derivation_condition.point_character_compatible (lifted_constraint_subspace V hS) y) : V.DifferentialGenericPoint (eventually_transfer_to_alg_closed_fields ι y) := by
  refine generic_point_of_homogeneous_vanishing V (fun h => hy.1 ?_) fun P e hP h_mem_2304 => ?_
  · funext j
    rw [← transfer_apply_of_injective_slot hι y j, h]
    rfl
  · rw [← aeval_reindexed_polynomial hι]
    exact hy.2 _ e (homogeneous_of_injective_rename hι hP)
      ((aeval_lift_eq_zero_iff V hS hι hP).2 h_mem_2304)

theorem extend_restrict_generic_point (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.DifferentialGenericPoint x) :
    eventually_transfer_to_alg_closed_fields ι (x ∘ ι) = x :=
  extend_restrict_eq hι x fun _ hi => generic_point_zero_off_range V hS hx hi

theorem projective_image_of_covering_coordinates (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.DifferentialGenericPoint x) :
    dyadic_derivation_condition.point_character_compatible (lifted_constraint_subspace V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG h_ne_zero_1114 => ?_⟩
  · rw [← extend_restrict_generic_point V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact transfer_apply_of_injective_slot hι _ j
    · exact extend_eq_zero_of_not_mem_range _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((projective_image_homogeneous_test V hS hι hG).1 h_ne_zero_1114)

end Model

end w_arith.Hyperbolic_1.Log_1.ValuedSubfieldPolynomial
