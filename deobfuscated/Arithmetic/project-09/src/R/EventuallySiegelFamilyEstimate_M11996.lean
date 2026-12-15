import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem order_locus_comap_iso_1 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    order_at_least_locus (J.comap e.hom) n = ⇑e.hom ⁻¹' order_at_least_locus J n :=
  order_locus_comap_iso e J n

namespace SchemeTowerOver

def eventually_siegel_family_estimate {X : Scheme.{u}} (d : SchemeTowerOver X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => transform_ideal_sheaf (d.map j) (d.center j) J) i

@[simp] theorem transform_tower_zero {X : Scheme.{u}} (d : SchemeTowerOver X) (D : X.IdealSheafData) :
    d.eventually_siegel_family_estimate 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem transform_tower_succ {X : Scheme.{u}} (d : SchemeTowerOver X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.eventually_siegel_family_estimate (i + 1) D = transform_ideal_sheaf (d.map i) (d.center i) (d.eventually_siegel_family_estimate i D) := rfl

theorem transform_list_cons {X : Scheme.{u}} (d : SchemeTowerOver X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.transform_ideal_list_2 (D :: L) i = d.eventually_siegel_family_estimate i D :: d.transform_ideal_list_2 L i := by
  induction i with
  | zero => simp [SchemeTowerOver.transform_list_zero]
  | succ i ih => simp [SchemeTowerOver.boundary_succ, ih]

theorem transform_ideal_list_append_1 {X : Scheme.{u}} (d : SchemeTowerOver X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.transform_ideal_list_2 (L₁ ++ L₂) i = L₁.map (d.eventually_siegel_family_estimate i) ++ d.transform_ideal_list_2 L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [SchemeTowerOver.transform_list_cons, ih]

end SchemeTowerOver

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem pullback_ideal_condition {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : ideal_morphism_condition π J) : ideal_sheaf_condition_3 (pullback_ideal_sheaf π J) := h.1

private theorem controlled_transform_unique (s : IdealSheafTowerWithProjections p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      pullback_ideal_sheaf (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((pullback_ideal_condition (s.map i) (s.center i) (s.boundary_lt_eq i hi)).pow
    m).laurent_coefficient_bound (hA.trans hB.symm)

theorem ideal_transform_tower_eq_stage (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.ideal_transform_tower I m i = s.ideal i :=
  (s.tower_transform_of_unique (controlled_transform_unique s) i hi).1

theorem transform_list_eq_boundary (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.transform_ideal_list_2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [SchemeTowerOver.transform_list_zero, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [SchemeTowerOver.boundary_succ, ih (le_of_lt hj), s.local_index_lt j hj]

end IdealSheafTowerWithProjections

private theorem lcm_range_nonzero (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem one_le_multiplicity_bound (m : ℕ) : 1 ≤ multiplicity_bound m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (multiplicity_bound_of_le_one h1).symm
  · have hl : tower_stage_bound m ≠ 0 := by
      rw [tower_stage_bound_eq_fold]
      exact lcm_range_nonzero m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have eva_108 : multiplicity_bound m ≠ 0 := by
      rw [multiplicity_bound_eq_mul h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace SchemeConstructions

def terminal_ideal_sheaf_1 (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  relative_ideal_filtration S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult

theorem terminal_ideal_eq_1 (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    terminal_ideal_sheaf_1 S s hft =
      haveI := hft
      relative_ideal_filtration S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult :=
  rfl

abbrev terminal_tower_data_1 (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  IdealBoundarySequence (s.proj s.length ≫ S.structure_morphism_to_spec) (terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem terminal_ideal_truncation (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    terminal_tower_data_1 S s hft extra keep = (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).UltrafilterSpecialization :=
  rfl

theorem terminal_scheme_identity (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).structure_morphism_to_spec = s.proj s.length ≫ S.structure_morphism_to_spec :=
  SchemeAlgebra.terminal_scheme_property S s hft extra keep

theorem terminal_scheme_with_extra_boundary (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).ideal = terminal_ideal_sheaf_1 S s hft :=
  rfl

theorem terminal_ideal_order_bound (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), ideal_order_at (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := h_loc_6437.ideal_order_le_mult_of_specialization S hV hO s.boundary_tower_of_maximal s.length
    (le_of_eq (IdealSheafTowerWithProjections.induced_tower_length s).symm)
  intro x
  exact h x

theorem proper_center_of_nonempty_order_locus (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (eva_108 : (order_at_least_locus (s.ideal s.length) S.mult).Nonempty) :
    NonemptyOrderLocus (s.ideal s.length) S.mult :=
  ⟨(order_bound_iff_1 _ _).2 (terminal_ideal_order_bound h_loc_6437 S hV hO s), eva_108⟩

theorem normalized_scheme_center (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).admissible_scheme_with_ideal := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h := hVc.smooth
    rwa [SchemeAlgebra.terminal_scheme_property S s hft extra keep] at h
  have h_finite_32 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) := hft
  have key : ∀ y : ↥(s.obj s.length),
      ideal_order_at (terminal_ideal_sheaf_1 S s hft) y ≤ ((multiplicity_bound S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : order_at_least_locus (s.ideal s.length) S.mult = ∅
    · have h_loc_20128 : terminal_ideal_sheaf_1 S s hft = ⊤ :=
        empty_order_locus_of_smooth S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
          (s.ideal s.length) hm hempty
      intro y
      rw [h_loc_20128, ideal_order_top_1]
      exact zero_le
    · have eva_108 : (order_at_least_locus (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : NonemptyOrderLocus (s.ideal s.length) S.mult :=
        proper_center_of_nonempty_order_locus h_loc_6437 S hV hO s eva_108
      have htune := h_loc_6437.scheme_condition_13.scheme_resolution_condition_holds S.base (s.obj s.length)
        (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult hm hmax
        (multiplicity_bound S.mult) (one_le_multiplicity_bound S.mult)
      have heq : terminal_ideal_sheaf_1 S s hft =
          iterated_coefficient_ideal S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
            (multiplicity_bound S.mult) :=
        relative_filtration_eq_coefficient_ideal S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (order_bound_iff_1 _ _).1 htune.2 y
  intro x
  rw [terminal_scheme_with_extra_boundary S s hft extra keep, SchemeAlgebra.tower_finite_type_reduction S s hft extra keep]
  exact key x

private theorem ideal_sheaf_top_pow {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem boundary_sequence_finite_type_criterion (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).finite_type_ideal_condition hVc.membership_eq := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h := hVc.smooth
    rwa [SchemeAlgebra.terminal_scheme_property S s hft extra keep] at h
  have h_finite_32 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) := hft
  have key : ideal_sheaf_order_condition S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (terminal_ideal_sheaf_1 S s hft)
      (multiplicity_bound S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | has_independent_restrictions
    · have h1 : multiplicity_bound S.mult = 1 := multiplicity_bound_of_le_one (by omega)
      rw [h1]
      exact ideal_order_condition_one S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (terminal_ideal_sheaf_1 S s hft)
    · rcases Set.eq_empty_or_nonempty (order_at_least_locus (s.ideal s.length) S.mult) with hempty | eva_108
      · have htop : terminal_ideal_sheaf_1 S s hft = ⊤ :=
          empty_order_locus_of_smooth S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine order_condition_of_iterate_pow_le S.base (s.proj s.length ≫ S.structure_morphism_to_spec) ?_
        intro i _
        rw [ideal_sheaf_top_pow]
        exact le_top
      · have hmax : NonemptyOrderLocus (s.ideal s.length) S.mult :=
          proper_center_of_nonempty_order_locus h_loc_6437 S hV hO s eva_108
        have parabolic_lie_automorphism_exp_of_nilpotent_ad : multiplicity_bound S.mult = (S.mult - 1) * tower_stage_bound S.mult := multiplicity_bound_eq_mul has_independent_restrictions
        have h_loc_9582 := h_loc_6437.scheme_condition_13.scheme_reduction
        unfold SchemeGeometry_7.resolution_base_change_principle at h_loc_9582
        have h_loc_20097 := h_loc_9582 S.base (s.obj s.length) (s.proj s.length ≫ S.structure_morphism_to_spec)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have h_loc_4613 : terminal_ideal_sheaf_1 S s hft =
            iterated_coefficient_ideal S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
              ((S.mult - 1) * tower_stage_bound S.mult) := by
          rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad]
          exact relative_filtration_eq_coefficient_ideal S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
        refine order_condition_of_iterate_pow_le S.base (s.proj s.length ≫ S.structure_morphism_to_spec) ?_
        intro i hi
        rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hi
        rw [h_loc_4613, parabolic_lie_automorphism_exp_of_nilpotent_ad]
        exact h_loc_20097 i hi
  exact key

theorem terminal_ideal_order_bound_1 (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : scheme_parameter_type.{u}) (hspec : BoundaryBaseChangeCompatibility P j A B)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : order_at_least_locus (s.ideal s.length) S.mult = ∅) :
    (A (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h := hVc.smooth
    rwa [SchemeAlgebra.terminal_scheme_property S s hft extra keep] at h
  have h_finite_32 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) := hft
  have h_loc_20128 : terminal_ideal_sheaf_1 S s hft = ⊤ :=
    empty_order_locus_of_smooth S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
      (s.ideal s.length) hm hempty
  have h_loc_6251 : j < (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).boundary.length := by
    rw [SchemeAlgebra.terminal_boundary_bound S s hft extra keep]
    exact hj
  have h1 : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).ideal = ⊤ := by
    rw [terminal_scheme_with_extra_boundary S s hft extra keep]
    exact h_loc_20128
  have hcs : order_at_least_locus (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).ideal
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).mult = ∅ := by
    rw [h1, SchemeAlgebra.tower_finite_type_reduction S s hft extra keep]
    exact order_locus_top _ (one_le_multiplicity_bound S.mult)
  exact hspec.scheme_with_ideal_condition_1 _ hVc hP
    (normalized_scheme_center h_loc_6437 S hV hm hO s hft extra keep hVc)
    (boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s hft extra keep hVc) h_loc_6251 hcs

private theorem tower_conditions_add_boundary (h_loc_6437 : ProperCenterCondition.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemeTowerOver X} (uniform_intermediate_valuation_condition_1 : d.SchemeTowerIdealConditions p I m E)
    (D : X.IdealSheafData) (hD : order_at_least_locus I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      order_at_least_locus (d.ideal_transform_tower I m i) m ∩ ((d.eventually_siegel_family_estimate i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [SchemeTowerOver.ideal_transform_tower_zero, SchemeTowerOver.transform_tower_zero, order_locus_comap_iso_1,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have h_loc_17198 := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := SchemeTowerOver.ideal_transform_comparison d I m i (uniform_intermediate_valuation_condition_1.exists_pow_eq_point i hilt)
      have hsub := h_loc_6437.center_morphism_condition (d.map i) (d.center i) (d.boundary_lt_eq i hilt)
        (d.ideal_transform_tower I m i) (d.ideal_transform_tower I m (i + 1)) m heq (uniform_intermediate_valuation_condition_1.invariant_boundary_lt_eq i hilt)
      rw [SchemeTowerOver.transform_tower_succ] at hx2
      have hmem : ⇑(d.map i) x ∈
          order_at_least_locus (d.ideal_transform_tower I m i) m ∩ ((d.eventually_siegel_family_estimate i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          transform_support_subset_preimage_1 (d.map i) (d.center i) (d.eventually_siegel_family_estimate i D) hx2⟩
      rw [h_loc_17198] at hmem
      simp at hmem

private theorem tower_conditions_append_boundary (h_loc_6437 : ProperCenterCondition.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : SchemeTowerOver X}
    (uniform_intermediate_valuation_condition_1 : d.SchemeTowerIdealConditions p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, order_at_least_locus I m ∩ (D.support : Set ↥X) = ∅) :
    d.SchemeTowerIdealConditions p I m (L₂ ++ L₃) := by
  refine ⟨uniform_intermediate_valuation_condition_1.exists_pow_eq_point, uniform_intermediate_valuation_condition_1.invariant_boundary_lt_eq, uniform_intermediate_valuation_condition_1.smooth_boundary_strata, ?_⟩
  intro i hi
  have h1 := uniform_intermediate_valuation_condition_1.boundary_open_subscheme_property i hi
  rw [SchemeTowerOver.transform_ideal_list_append_1] at h1
  rw [SchemeTowerOver.transform_ideal_list_append_1]
  refine boundary_resolution_condition.boundary_resolution_append_disjoint (boundary_resolution_condition.boundary_resolution_append_right h1) ?_
  intro D hD
  obtain ⟨padic_field_derivation, hD0, h_loc_10294⟩ := List.mem_map.mp hD
  subst h_loc_10294
  have hdis := tower_conditions_add_boundary h_loc_6437 uniform_intermediate_valuation_condition_1 padic_field_derivation (hsep padic_field_derivation hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ order_at_least_locus (d.ideal_transform_tower I m i) m := uniform_intermediate_valuation_condition_1.invariant_boundary_lt_eq i hi hx2
  have hmem : x ∈ order_at_least_locus (d.ideal_transform_tower I m i) m ∩
      ((d.eventually_siegel_family_estimate i padic_field_derivation).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem tower_conditions_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : SchemeTowerOver X) (hd : d.length = 0) :
    d.SchemeTowerIdealConditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem boundary_sequence_zero_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : IdealBoundarySequence p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toBlowupSequence_1.length = 0)
    (hempty : order_at_least_locus I m = ∅) (blo_104 : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toBlowupSequence_1.length,
      order_at_least_locus ((SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).ideal_transform_tower I m i) m =
        order_at_least_locus (t.ideal i) n' := by
  have h_loc_15342 : order_at_least_locus J n' = ∅ := by
    rw [blo_104]
    exact order_locus_top n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : order_at_least_locus ((SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).ideal_transform_tower I m 0) m = ∅ := by
    rw [SchemeTowerOver.ideal_transform_tower_zero, order_locus_comap_iso_1, hempty, Set.preimage_empty]
  have h2 : order_at_least_locus (t.ideal 0) n' = ∅ := by
    rw [t.eq_zero_of_pderiv_closed, order_locus_comap_iso_1, h_loc_15342, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem smooth_scheme_ideal_sequence (h_loc_6437 : ProperCenterCondition.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : NonemptyOrderLocus I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (h_loc_16118 : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, order_at_least_locus I m ∩ (D.support : Set ↥X) = ∅)
    (t : IdealBoundarySequence p (relative_ideal_filtration k p I m) (multiplicity_bound m) (L₁ ++ L₃)) :
    ∃ h_arg_4096 : (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).SchemeTowerIdealConditions p I m E₀,
      ∀ i ≤ t.toBlowupSequence_1.length,
        order_at_least_locus ((SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).ideal_transform_tower I m i) m =
          order_at_least_locus (t.ideal i) (multiplicity_bound m) := by
  subst h_loc_16118
  have h_loc_15372 := h_loc_6437.scheme_condition_13.center_extension_condition_holds k X p I m hm hmax (L₁ ++ L₃)
    (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1)
  have h_loc_12543 : (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).SchemeTowerIdealConditions p (relative_ideal_filtration k p I m) (multiplicity_bound m)
      (L₁ ++ L₃) := (IdealSheafTowerWithProjections.compatible_tower_of_centers t).tower_ideal_conditions
  have h_loc_11786 : (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).SchemeTowerIdealConditions p I m (L₁ ++ L₃) := h_loc_15372.1.mpr h_loc_12543
  refine ⟨tower_conditions_append_boundary h_loc_6437 L₂ h_loc_11786 hsep, ?_⟩
  intro i hi
  have h2 := h_loc_15372.2.1 h_loc_11786 i (by rw [SchemeTowerOver.to_scheme_tower_length]; exact hi)
  have h3 : (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).ideal_transform_tower (relative_ideal_filtration k p I m) (multiplicity_bound m) i =
      t.ideal i :=
    IdealSheafTowerWithProjections.ideal_transform_eq_stage_ideal (IdealSheafTowerWithProjections.compatible_tower_of_centers t) i
      (by rw [IdealSheafTowerWithProjections.compatible_tower_length]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => order_at_least_locus Z (multiplicity_bound m)) h3)

theorem specialization_by_dimension_induction (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (j : ℕ) (hspec : BoundaryBaseChangeCompatibility P j (A j) B)
    (rc : (S' : SchemeOverField.{u}) → S'.dim ≤ T.dim → ℕ → S'.UltrafilterSpecialization)
    (hrc : ∀ (S' : SchemeOverField.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (hdim : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim ≤ T.dim)
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ uniform_intermediate_valuation_condition_1 :
        (SchemeTowerOver.to_scheme_tower
            (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1).SchemeTowerIdealConditions
          (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult (s.boundary s.length),
      SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep j =
          s.append_reindexed_tower_maps
            ((SchemeTowerOver.to_scheme_tower
                (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1).ideal_sheaf_tower_of_centers
              (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
              (s.boundary s.length) uniform_intermediate_valuation_condition_1) hinv ∧
        ∀ i ≤ (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1.length,
          order_at_least_locus
              ((SchemeTowerOver.to_scheme_tower
                  (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1).ideal_transform_tower
                (s.ideal s.length) S.mult i) S.mult =
            order_at_least_locus ((A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).ideal i)
              (multiplicity_bound S.mult) := by
  have h_loc_16327 : SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep j =
      SchemeGeometry_1.extend_ideal_tower hinv s
        (SchemeTowerOver.to_scheme_tower (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1) := by
    rw [SchemeAlgebra.terminal_boundary_condition hinv T rc S s extra keep j hft hdim,
      hrc (SchemeAlgebra.tower_terminal_scheme S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h := hVc.smooth
    rwa [SchemeAlgebra.terminal_scheme_property S s hft extra keep] at h
  have h_finite_32 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec) := hft
  by_cases hempty : order_at_least_locus (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1.length = 0 :=
      terminal_ideal_order_bound_1 h_loc_6437 P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have h_loc_21070 : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).ideal = ⊤ := by
      rw [terminal_scheme_with_extra_boundary S s hft extra keep]
      exact empty_order_locus_of_smooth S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
        (s.ideal s.length) hm hempty
    have uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.to_scheme_tower
        (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep)).toBlowupSequence_1).SchemeTowerIdealConditions
        (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult (s.boundary s.length) :=
      tower_conditions_of_length_zero (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((SchemeTowerOver.to_scheme_tower_length _).trans hlen)
    exact ⟨uniform_intermediate_valuation_condition_1, h_loc_16327.trans (SchemeAlgebra.tower_extension_eq_append hinv s _ uniform_intermediate_valuation_condition_1),
      boundary_sequence_zero_length
        (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep))
        (s.ideal s.length) S.mult (multiplicity_bound S.mult) hlen hempty h_loc_21070
        (one_le_multiplicity_bound S.mult)⟩
  · have eva_108 : (order_at_least_locus (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : NonemptyOrderLocus (s.ideal s.length) S.mult :=
      proper_center_of_nonempty_order_locus h_loc_6437 S hV hO s eva_108
    obtain ⟨uniform_intermediate_valuation_condition_1, hcos⟩ := smooth_scheme_ideal_sequence h_loc_6437 (s.proj s.length ≫ S.structure_morphism_to_spec)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (SchemeAlgebra.tower_terminal_scheme S s hft extra keep))
    exact ⟨uniform_intermediate_valuation_condition_1, h_loc_16327.trans (SchemeAlgebra.tower_extension_eq_append hinv s _ uniform_intermediate_valuation_condition_1), hcos⟩

end SchemeConstructions

end SchemeGeometry_7

end
