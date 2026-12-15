import Mathlib
import R.LiftUnique_M92452
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ResidueTensorDifferentialMul_M66133
import R.MemSupportComapOfMemSupport_M17658
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

noncomputable def SchemeTowerOver.ideal_transform_tower {X : Scheme.{u}} (d : SchemeTowerOver X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      semilinear_degree_transfer ((d.ideal_transform_tower I m i).comap (d.map i))
        (pullback_ideal_sheaf (d.map i) (d.center i)) m

@[simp]
theorem SchemeTowerOver.ideal_transform_tower_zero {X : Scheme.{u}} (d : SchemeTowerOver X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.ideal_transform_tower I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem SchemeTowerOver.tower_transform_step {X : Scheme.{u}} (d : SchemeTowerOver X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.ideal_transform_tower I m (i + 1) =
      semilinear_degree_transfer ((d.ideal_transform_tower I m i).comap (d.map i))
        (pullback_ideal_sheaf (d.map i) (d.center i)) m := rfl

theorem SchemeTowerOver.ideal_transform_comparison {X : Scheme.{u}} (d : SchemeTowerOver X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B =
        (d.ideal_transform_tower I m i).comap (d.map i)) :
    pullback_ideal_sheaf (d.map i) (d.center i) ^ m * d.ideal_transform_tower I m (i + 1) =
      (d.ideal_transform_tower I m i).comap (d.map i) := by
  rw [d.tower_transform_step I m i]
  exact pow_mul_quotient _ _ m h

noncomputable def SchemeTowerOver.transform_ideal_list_2 {X : Scheme.{u}} (d : SchemeTowerOver X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.transform_ideal_list_2 E i).map (transform_ideal_sheaf (d.map i) (d.center i)) ++
        [pullback_ideal_sheaf (d.map i) (d.center i)]

@[simp]
theorem SchemeTowerOver.transform_list_zero {X : Scheme.{u}} (d : SchemeTowerOver X)
    (E : List X.IdealSheafData) :
    d.transform_ideal_list_2 E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem SchemeTowerOver.boundary_succ {X : Scheme.{u}} (d : SchemeTowerOver X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.transform_ideal_list_2 E (i + 1) =
      (d.transform_ideal_list_2 E i).map (transform_ideal_sheaf (d.map i) (d.center i)) ++
        [pullback_ideal_sheaf (d.map i) (d.center i)] := rfl

theorem SchemeTowerOver.length_transform_ideal_list {X : Scheme.{u}} (d : SchemeTowerOver X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.transform_ideal_list_2 E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.transform_list_zero E, List.length_map]
      omega
  | succ j ih =>
      rw [d.boundary_succ E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure SchemeTowerOver.SchemeTowerIdealConditions {k : Type u} [Field k] {X : Scheme.{u}} (d : SchemeTowerOver X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  exists_pow_eq_point : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B =
      (d.ideal_transform_tower I m i).comap (d.map i)
  invariant_boundary_lt_eq : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ order_at_least_locus (d.ideal_transform_tower I m i) m
  smooth_boundary_strata : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  boundary_open_subscheme_property : ∀ i < d.length,
    boundary_resolution_condition (d.proj i ≫ p) (d.center i) (d.transform_ideal_list_2 E i)

noncomputable def SchemeTowerOver.ideal_sheaf_tower_of_centers {k : Type u} [Field k] {X : Scheme.{u}}
    (d : SchemeTowerOver X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.SchemeTowerIdealConditions p I m E) : IdealSheafTowerWithProjections p I m E where
  toSchemeTowerOver := d
  proj := d.proj
  proj_zero := d.proj_zero_1
  proj_succ := d.proj_succ
  ideal := d.ideal_transform_tower I m
  boundary := d.transform_ideal_list_2 E
  eq_zero_of_pderiv_closed := rfl
  boundary_zero := rfl
  invariant_boundary_lt_eq := h.invariant_boundary_lt_eq
  smooth_boundary_strata := h.smooth_boundary_strata
  boundary_open_subscheme_property := h.boundary_open_subscheme_property
  boundary_index_lt_1 := fun i hi => d.ideal_transform_comparison I m i (h.exists_pow_eq_point i hi)
  local_index_lt := fun i _ => d.boundary_succ E i

section h_arg_2966

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : SchemeTowerOver X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.SchemeTowerIdealConditions p I m E)

@[simp]
theorem SchemeTowerOver.ideal_sheaf_tower_to_tower :
    (d.ideal_sheaf_tower_of_centers p I m E h).toSchemeTowerOver = d := rfl

@[simp]
theorem SchemeTowerOver.ideal_tower_of_centers_length :
    (d.ideal_sheaf_tower_of_centers p I m E h).length = d.length := rfl

theorem SchemeTowerOver.tower_of_centers_obj (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).obj i = d.obj i := rfl

@[simp]
theorem SchemeTowerOver.tower_of_centers_center (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).center i = d.center i := rfl

@[simp]
theorem SchemeTowerOver.ideal_tower_map_eq (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).map i = d.map i := rfl

@[simp]
theorem SchemeTowerOver.ideal_tower_proj_1 (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).proj i = d.proj i := rfl

@[simp]
theorem SchemeTowerOver.tower_ideal_eq_transform (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).ideal i = d.ideal_transform_tower I m i := rfl

@[simp]
theorem SchemeTowerOver.tower_of_centers_boundary (i : ℕ) :
    (d.ideal_sheaf_tower_of_centers p I m E h).boundary i = d.transform_ideal_list_2 E i := rfl

@[simp]
theorem SchemeTowerOver.associated_tower_eq :
    (d.ideal_sheaf_tower_of_centers p I m E h).boundary_tower_of_maximal.toBlowupSequence_1 = d.blowup_sequence_of_tower_with_centers :=
  IdealSheafTowerWithProjections.maximal_boundary_tower _

end h_arg_2966

private theorem ideal_le_of_principal_mul_eq {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem span_singleton_mul_cancel {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (ideal_le_of_principal_mul_eq hf h) (ideal_le_of_principal_mul_eq hf h.symm)

private theorem stalk_eq_of_mul_eq {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (h : F * A = F * B) (x : ↥Y) :
    ideal_sheaf_stalk A x = ideal_sheaf_stalk B x := by
  obtain ⟨U, f, hxU, hf, h_loc_24323⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have h_ne_zero_818 : ideal_sheaf_stalk F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [stalk_ideal_eq_map_germ F x U hxU, h_loc_24323, Ideal.map_span, Set.image_singleton]
  have hmul : ideal_sheaf_stalk F x * ideal_sheaf_stalk A x = ideal_sheaf_stalk F x * ideal_sheaf_stalk B x := by
    rw [← ideal_sheaf_stalk_mul, ← ideal_sheaf_stalk_mul, h]
  rw [h_ne_zero_818] at hmul
  exact span_singleton_mul_cancel hnzd hmul

private theorem ideal_sheaf_ext_stalk {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, ideal_sheaf_stalk A x = ideal_sheaf_stalk B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [stalk_ideal_eq_map_germ A _ V hx, stalk_ideal_eq_map_germ B _ V hx] at key
  exact IsLocalization.ideal_eq_of_map_eq P.primeCompl key

theorem pullback_ideal_sheaf_condition {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : ideal_morphism_condition f Z) :
    ideal_sheaf_condition_3 (pullback_ideal_sheaf f Z) := by
  rw [ideal_sheaf_pullback_eq_comap]
  exact ideal_morphism_condition.condition_comap_of_morphism h

theorem regular_ideal_pow {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (m : ℕ) : ideal_sheaf_condition_3 (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_loc_24323⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [h_loc_24323, Ideal.span_singleton_pow]

theorem regular_ideal_mul_cancel {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (h : F * A = F * B) : A = B :=
  ideal_sheaf_ext_stalk (stalk_eq_of_mul_eq hF h)

theorem cancel_ideal_power_left {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  regular_ideal_mul_cancel (regular_ideal_pow hF m) h

theorem SchemeTowerOver.exceptional_pow_mul_cancel {X : Scheme.{u}} (d : SchemeTowerOver X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : pullback_ideal_sheaf (d.map i) (d.center i) ^ m * A =
      pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B) : A = B :=
  cancel_ideal_power_left
    (pullback_ideal_sheaf_condition (d.boundary_lt_eq i hi)) m h

theorem exists_factor_of_le_add {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (h_loc_1208 : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem exists_exceptional_factor {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (h_loc_1208 : m ≤ e + s)
    (h : pullback_ideal_sheaf π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      pullback_ideal_sheaf π Z ^ m * C = Mon.comap π * pullback_ideal_sheaf π Z ^ s :=
  exists_factor_of_le_add (pullback_ideal_sheaf π Z) M (Mon.comap π) m s e h_loc_1208 h

theorem transform_monomial_product {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z))
    (hB : B = Mon * A)
    (hB' : pullback_ideal_sheaf π Z ^ m * B' = B.comap π)
    (hA' : pullback_ideal_sheaf π Z ^ s * A' = A.comap π)
    (hC : pullback_ideal_sheaf π Z ^ m * C = Mon.comap π * pullback_ideal_sheaf π Z ^ s) :
    B' = C * A' := by
  refine cancel_ideal_power_left hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ← mul_assoc, hC, mul_assoc, hA']

namespace IdealSheafTowerWithProjections

theorem ideal_tower_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    s.proj i = s.toSchemeTowerOver.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toSchemeTowerOver.proj_zero_1]
  | succ j ih => rw [s.proj_succ j, s.toSchemeTowerOver.proj_succ j, ih]

theorem tower_transform_of_unique {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      pullback_ideal_sheaf (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemeTowerOver.ideal_transform_tower I m i = s.ideal i ∧
      s.toSchemeTowerOver.transform_ideal_list_2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [SchemeTowerOver.ideal_transform_tower_zero]
        exact s.eq_zero_of_pderiv_closed.symm
      · rw [SchemeTowerOver.transform_list_zero]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [SchemeTowerOver.tower_transform_step, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            pullback_ideal_sheaf (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.boundary_index_lt_1 j hj⟩
        exact huniq j hj _ _ (pow_mul_quotient _ _ m hex) (s.boundary_index_lt_1 j hj)
      · rw [SchemeTowerOver.boundary_succ, ih2]
        exact (s.local_index_lt j hj).symm

theorem ideal_transform_tower_eq_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemeTowerOver.ideal_transform_tower I m i = s.ideal i ∧
      s.toSchemeTowerOver.transform_ideal_list_2 E i = s.boundary i :=
  s.tower_transform_of_unique
    (fun _j hj A B hA hB =>
      s.toSchemeTowerOver.exceptional_pow_mul_cancel hj m A B (hA.trans hB.symm))
    i hi

theorem ideal_transform_eq_stage_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemeTowerOver.ideal_transform_tower I m i = s.ideal i :=
  (s.ideal_transform_tower_eq_ideal i hi).1

theorem transform_ideal_list_eq_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemeTowerOver.transform_ideal_list_2 E i = s.boundary i :=
  (s.ideal_transform_tower_eq_ideal i hi).2

theorem tower_ideal_conditions {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) :
    s.toSchemeTowerOver.SchemeTowerIdealConditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.ideal_transform_eq_stage_ideal i (le_of_lt hi)]
    exact s.boundary_index_lt_1 i hi
  · intro i hi
    rw [s.ideal_transform_eq_stage_ideal i (le_of_lt hi)]
    exact s.invariant_boundary_lt_eq i hi
  · intro i hi
    have h := s.smooth_boundary_strata i hi
    rw [s.ideal_tower_proj i] at h
    exact h
  · intro i hi
    have h := s.boundary_open_subscheme_property i hi
    rw [s.ideal_tower_proj i] at h
    rw [s.transform_ideal_list_eq_boundary i (le_of_lt hi)]
    exact h

theorem compatible_tower_step {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.ideal_transform_tower I m i = s.ideal i :=
  (IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal_transform_eq_stage_ideal i hi

theorem compatible_tower_center_1 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.transform_ideal_list_2 E i = s.boundary i :=
  (IdealSheafTowerWithProjections.compatible_tower_of_centers s).transform_ideal_list_eq_boundary i hi

theorem compatible_tower_ideal_conditions {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.SchemeTowerIdealConditions p I m E :=
  (IdealSheafTowerWithProjections.compatible_tower_of_centers s).tower_ideal_conditions

end IdealSheafTowerWithProjections

end SchemeGeometry_7
