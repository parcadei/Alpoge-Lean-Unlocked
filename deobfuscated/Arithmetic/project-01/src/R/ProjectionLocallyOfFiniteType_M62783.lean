import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeTowerOver

theorem tower_transform_list_eq_append {X : Scheme.{u}} (d : SchemeTowerOver X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.transform_ideal_list_2 L i = L.map (d.eventually_siegel_family_estimate i) ++ d.transform_ideal_list_2 ([] : List X.IdealSheafData) i := by
  have h := d.transform_ideal_list_append_1 L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem tower_transform_recurrence {X : Scheme.{u}} (d : SchemeTowerOver X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (exists_square_parameter_configuration : ∀ t, t < d.length →
      K (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((transform_ideal_sheaf (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((transform_ideal_sheaf (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.eventually_siegel_family_estimate t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.eventually_siegel_family_estimate s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.eventually_siegel_family_estimate 0 D := by rw [h0, transform_tower_zero]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases exists_square_parameter_configuration n hlt with hh | hh
        · rw [hh, transform_tower_succ]
          exact hsupp n hlt (d.eventually_siegel_family_estimate n D) (K n) hle
        · rw [hh, transform_tower_succ]
          intro y hy
          have h1 := transform_support_subset_preimage_1 (d.map n) (d.center n)
            (d.eventually_siegel_family_estimate n D) hy
          have h2 := hle h1
          exact (one_le_ideal_order_iff_mem_support ((K n).comap (d.map n)) y).1
            (le_trans ((one_le_ideal_order_iff_mem_support (K n) _).2 h2)
              (order_le_comap_order (d.map n) (K n) y))
  exact key t ht

theorem square_parameters_at_initial_stage {X : Scheme.{u}} (d : SchemeTowerOver X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (exists_square_parameter_configuration : ∀ t, t < d.length →
      K (t + 1) = transform_ideal_sheaf (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.eventually_siegel_family_estimate t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine tower_transform_recurrence d D K h0 exists_square_parameter_configuration ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := SchemeGeometry_7.quasi_compact_ideal_inclusion (d.map i) (d.center i) A
  have := SchemeGeometry_7.quasi_compact_ideal_inclusion (d.map i) (d.center i) B
  rw [support_transform_eq_closure_1, support_transform_eq_closure_1]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end SchemeTowerOver

namespace BlowupSequence_2

private theorem empty_order_locus_positive_mark (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : order_at_least_locus A m = ∅) : ideal_sheaf_transform k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := order_locus_iterate k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ order_at_least_locus (iterate_ideal_sheaf_1 k p (m - 1) A) 1 := by
    refine (order_one_locus_iff_support _ y).2 ?_
    rw [← ideal_transform_eq_iterate]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem multiplicity_bound_of_sum (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : multiplicity_bound μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => iterate_ideal_sheaf_1 k p j A ^ c j) (List.range μ)).prod ≤
      relative_ideal_filtration k p A μ := by
  unfold SchemeGeometry_7.relative_ideal_filtration SchemeGeometry_7.iterated_coefficient_ideal
  exact le_iSup
    (fun d : {e : ℕ → ℕ // multiplicity_bound μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => iterate_ideal_sheaf_1 k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem stalk_prod_eq_top_of_forall {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, ideal_sheaf_stalk I x = ⊤) → ideal_sheaf_stalk L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := ideal_stalk_pow (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, ideal_sheaf_stalk_mul, h I (by simp),
        ih (fun J blo_104 => h J (by simp [blo_104]))]
      simp

private theorem empty_order_locus_of_positive_mark (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : order_at_least_locus A μ = ∅) : order_at_least_locus (relative_ideal_filtration k p A μ) (multiplicity_bound μ) = ∅ := by
  have hE : 1 ≤ multiplicity_bound μ := one_le_multiplicity_bound μ
  have parabolic_automorphism_and_mul_inv : ideal_sheaf_transform k p A μ = ⊤ :=
    empty_order_locus_positive_mark k p A μ hμ hempty
  have h_loc_4605 : ∀ y : ↥P, ideal_sheaf_stalk (iterate_ideal_sheaf_1 k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← ideal_transform_eq_iterate, parabolic_automorphism_and_mul_inv]
    exact ideal_sheaf_stalk_top y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then multiplicity_bound μ else 0))
      = multiplicity_bound μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => iterate_ideal_sheaf_1 k p j A ^ (if j = μ - 1 then multiplicity_bound μ else 0))
      (List.range μ)).prod ≤ relative_ideal_filtration k p A μ :=
    multiplicity_bound_of_sum k p A μ
      (fun j => if j = μ - 1 then multiplicity_bound μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have height_bound_prod : ideal_sheaf_stalk (List.map
      (fun j => iterate_ideal_sheaf_1 k p j A ^ (if j = μ - 1 then multiplicity_bound μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine stalk_prod_eq_top_of_forall x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [ideal_stalk_pow]
    split_ifs with h_loc_15441
    · rw [h_loc_15441, h_loc_4605 x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := ideal_sheaf_stalk_mono hle x
  rw [height_bound_prod] at hmono
  have htop : ideal_sheaf_stalk (relative_ideal_filtration k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ order_at_least_locus (relative_ideal_filtration k p A μ) 1 :=
    order_locus_antitone (relative_ideal_filtration k p A μ) hE hx
  have hxs : x ∈ (relative_ideal_filtration k p A μ).support := (order_one_locus_iff_support _ x).1 hx1
  exact ((mem_support_iff_stalk_ne_top _ x).1 hxs) htop

theorem positive_mark_ideal_resolution (h_loc_6437 : ProperCenterCondition.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_loc_11950 : ∀ x : ↥P, ideal_order_at A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaf_order_condition_1 k p (relative_ideal_filtration k p A μ) (multiplicity_bound μ) H := by
  by_cases eva_108 : (order_at_least_locus A μ).Nonempty
  · have hmax : NonemptyOrderLocus A μ := ⟨(order_bound_iff_1 A μ).2 h_loc_11950, eva_108⟩
    have hcs : order_at_least_locus (relative_ideal_filtration k p A μ) (multiplicity_bound μ) = order_at_least_locus A μ :=
      (h_loc_6437.scheme_condition_13.scheme_resolution_condition_holds k P p A μ hμ hmax (multiplicity_bound μ)
        (one_le_multiplicity_bound μ)).1
    have hmi : ideal_sheaf_transform k p (relative_ideal_filtration k p A μ) (multiplicity_bound μ) = ideal_sheaf_transform k p A μ :=
      h_loc_6437.scheme_condition_13.scheme_comparison_1 k P p A μ hμ hmax (multiplicity_bound μ)
        (one_le_multiplicity_bound μ)
    intro x
    obtain ⟨U, h_loc_14748, hxU, h_mem_2233⟩ := hH x
    refine ⟨U, h_loc_14748, hxU, ?_⟩
    rcases h_mem_2233 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_loc_18213, h_arg_10308⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, h_loc_18213, ?_⟩
      intro i
      rw [hmi]
      exact h_arg_10308 i
  · rw [Set.not_nonempty_iff_eq_empty] at eva_108
    have hcs : order_at_least_locus (relative_ideal_filtration k p A μ) (multiplicity_bound μ) = ∅ :=
      empty_order_locus_of_positive_mark k p A μ hμ eva_108
    have h1 : ideal_sheaf_transform k p A μ = ⊤ :=
      empty_order_locus_positive_mark k p A μ hμ eva_108
    have h2 : ideal_sheaf_transform k p (relative_ideal_filtration k p A μ) (multiplicity_bound μ) = ⊤ :=
      empty_order_locus_positive_mark k p (relative_ideal_filtration k p A μ) (multiplicity_bound μ)
        (one_le_multiplicity_bound μ) hcs
    intro x
    obtain ⟨U, h_loc_14748, hxU, h_mem_2233⟩ := hH x
    refine ⟨U, h_loc_14748, hxU, ?_⟩
    rcases h_mem_2233 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_loc_18213, h_arg_10308⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, h_loc_18213, ?_⟩
      intro i
      rw [h2, ← h1]
      exact h_arg_10308 i

theorem projection_locally_of_finite_type (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.structure_morphism_to_spec) := by
  have h := (h_loc_6437.specialization_stage_condition S hV s.boundary_tower_of_maximal i hi).membership_eq
  simp at h
  with_unfolding_all exact h

theorem smooth_tower_stages (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.structure_morphism_to_spec) := by
  have h := (h_loc_6437.specialization_stage_condition S hV s.boundary_tower_of_maximal i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem iterated_transform_eq_tower {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) (i : ℕ) :
    SchemeGeometry_1.iterated_ideal_transform s H i = s.toSchemeTowerOver.eventually_siegel_family_estimate i H := by
  induction i with
  | zero =>
      rewrite [SchemeGeometry_1.iterated_transform_zero_1, SchemeTowerOver.transform_tower_zero]
      rfl
  | succ n ih =>
      rewrite [SchemeGeometry_1.iterated_transform_succ_1, SchemeTowerOver.transform_tower_succ, ih]
      rfl

theorem initial_transform_over_field (S : SchemeOverField.{u})
    (u : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : ideal_sheaves_over_field S.structure_morphism_to_spec [H]) :
    ideal_sheaves_over_field (u.proj 0 ≫ S.structure_morphism_to_spec) [SchemeGeometry_1.iterated_ideal_transform u H 0] := by
  have h_loc_10773 : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := boundary_over_field_iso S.structure_morphism_to_spec u.isoZero [H] hH
  rw [SchemeGeometry_1.iterated_transform_zero_1 u H, h_loc_10773]
  exact h

private theorem prod_range_eq_initial_of_tail_one {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem support_pow_subset_2 {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : ideal_sheaf_stalk (A ^ e) x ≠ ⊤ := (mem_support_iff_stalk_ne_top (A ^ e) x).1 hx
  refine (mem_support_iff_stalk_ne_top A x).2 ?_
  intro htop
  exact hx' (by rw [ideal_stalk_pow, htop, ← Ideal.one_eq_top, one_pow])

private theorem pow_multiplicity_bound_le (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ multiplicity_bound μ ≤ relative_ideal_filtration k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have has_matrix_derivative_at_ratio : iterate_ideal_sheaf_1 k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then multiplicity_bound (n + 1) else 0)) = (n + 1) * multiplicity_bound (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : multiplicity_bound (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then multiplicity_bound (n + 1) else 0) := by
    rw [hsum]
    calc multiplicity_bound (n + 1) = 1 * multiplicity_bound (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * multiplicity_bound (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := multiplicity_bound_of_sum k p A (n + 1)
    (fun j => if j = 0 then multiplicity_bound (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      iterate_ideal_sheaf_1 k p j A ^ (if j = 0 then multiplicity_bound (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ multiplicity_bound (n + 1) ≤
      (List.map (fun j => iterate_ideal_sheaf_1 k p j A ^ (if j = 0 then multiplicity_bound (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [prod_range_eq_initial_of_tail_one
      (fun j => iterate_ideal_sheaf_1 k p j A ^ (if j = 0 then multiplicity_bound (n + 1) else 0)) hf n]
    simp [has_matrix_derivative_at_ratio]
  exact le_trans hA hle

theorem tower_boundary_extension (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_loc_23664 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec)
      (extra ++ (s.boundary s.length).drop keep)) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing := by
  have h_loc_9611 := h_loc_6437.specialization_stage_condition S hV s.boundary_tower_of_maximal s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case membership_eq =>
    rw [SchemeAlgebra.terminal_scheme_property]
    exact hft
  case one_le_mult =>
    rw [SchemeAlgebra.tower_finite_type_reduction]
    exact one_le_multiplicity_bound S.mult
  case quasi_compact =>
    have h := h_loc_9611.quasi_compact
    rw [SchemeAlgebra.terminal_scheme_property]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [SchemeAlgebra.terminal_scheme_property]
    exact smooth_tower_stages h_loc_6437 S hV s s.length (le_refl s.length)
  case scheme_compatibility =>
    rw [SchemeAlgebra.terminal_scheme_property, SchemeAlgebra.terminal_boundary_bound]
    exact h_loc_23664
  case sheaf_membership_identity =>
    have h_loc_11407 := h_loc_9611.sheaf_membership_identity
    have hsupp : ((SchemeConstructions.terminal_ideal_sheaf_1 S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) :=
        smooth_tower_stages h_loc_6437 S hV s s.length (le_refl s.length)
      have := hft
      have ten_101 := pow_multiplicity_bound_le S.base (s.proj s.length ≫ S.structure_morphism_to_spec)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone ten_101)
        (support_pow_subset_2 (s.ideal s.length) (multiplicity_bound S.mult))
    rw [SchemeConstructions.terminal_scheme_with_extra_boundary]
    unfold SchemeGeometry_7.is_admissible_center
    intro T hT hsub
    exact h_loc_11407 T hT (Set.Subset.trans hsub hsupp)

theorem terminal_boundary_extension_1 (h_arg_5373 : ProperCenterCondition.{u}) (S : SchemeOverField.{u})
    (_hV : S.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).theta_value_entry_nonvanishing)
    (u : SchemeConstructions.terminal_tower_data_1 S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((SchemeTowerOver.to_scheme_tower u.toBlowupSequence_1).obj i) := by
  have hi' : i ≤ u.toBlowupSequence_1.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toBlowupSequence_1.extend_by_product i) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toBlowupSequence_1.extend_by_product i))

abbrev terminal_tower_data (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : SchemeConstructions.terminal_tower_data_1 S s hft extra keep)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.to_scheme_tower u.toBlowupSequence_1).SchemeTowerIdealConditions (s.proj s.length ≫ S.structure_morphism_to_spec)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    IdealSheafTowerWithProjections (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (SchemeTowerOver.to_scheme_tower u.toBlowupSequence_1).ideal_sheaf_tower_of_centers (s.proj s.length ≫ S.structure_morphism_to_spec)
    (s.ideal s.length) S.mult (s.boundary s.length) uniform_intermediate_valuation_condition_1

theorem gap_ideal_center_admissibility (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop) (T : SchemeOverField.{u})
    (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing :=
  h_loc_6437.gap_basis_compatibility_2 T h.valid h.smooth_ideal_reduction
    (SchemeAlgebra.gap_basis_ideal_compatibility T h.valid
      (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction))

theorem transform_order_le_mult (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop) (T : SchemeOverField.{u})
    (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    ∀ x : ↥(SchemeAlgebra.scheme_transform T h.valid).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform T h.valid).ideal x ≤
        ((SchemeAlgebra.scheme_transform T h.valid).mult : ℕ∞) := by
  have := h.valid.membership_eq
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : NonemptyOrderLocus T.ideal T.mult :=
    ⟨(order_bound_iff_1 T.ideal T.mult).2 h.smooth_ideal_reduction, h.order_locus_nonempty⟩
  have H := h_loc_6437.scheme_condition_13.scheme_resolution_condition_holds T.base T.scheme T.structure_morphism_to_spec T.ideal
    T.mult hμ hmax (multiplicity_bound T.mult) (one_le_multiplicity_bound T.mult)
  intro x
  exact (ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec (SchemeAlgebra.normalized_scheme_projection T h.valid)
    (SchemeAlgebra.gap_basis_ideal T h.valid) x).trans_le (H.2 _)

theorem gap_basis_membership (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    @ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T h.valid).base _
      (SchemeAlgebra.scheme_transform T h.valid).scheme
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec
      (gap_ideal_center_admissibility h_loc_6437 P T h).membership_eq
      (SchemeAlgebra.scheme_transform T h.valid).ideal
      (SchemeAlgebra.scheme_transform T h.valid).mult
      (SchemeAlgebra.normalized_gap_ideal T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec :=
    (gap_ideal_center_admissibility h_loc_6437 P T h).membership_eq
  have key := h_loc_6437.transform_ideal_condition_1 T h.valid
    (SchemeAlgebra.gap_basis_ideal_compatibility T h.valid
      (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction))
  rw [SchemeAlgebra.scheme_transform_mult]
  exact key

theorem normalized_affine_cover_reduction (h_loc_6437 : ProperCenterCondition.{u}) (P : ℕ → Prop) (T : SchemeOverField.{u})
    (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    ideal_sheaves_over_field (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal T h.valid] :=
  h_loc_6437.transform_boundary_condition T h.valid
    (SchemeAlgebra.gap_basis_ideal_compatibility T h.valid
      (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction))

end BlowupSequence_2

end SchemeGeometry_7

end
