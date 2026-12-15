import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.NonemptyOrderLocus_M10459
import R.CoefficientIdealOnAffine_M16383
import R.SchemeResolutionConditionHolds_M28227
import R.ComapRangeProduct_M37921
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem exists_affine_open_mem_2 {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem stalk_sup_le_of_forall_le {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (valuation_level_ideal : Ideal (X.presheaf.stalk x))
    (h : ∀ i, ideal_sheaf_stalk (F i) x ≤ valuation_level_ideal) : ideal_sheaf_stalk (iSup F) x ≤ valuation_level_ideal := by
  obtain ⟨U, h_mem_1962⟩ := exists_affine_open_mem_2 x
  have hxU : x ∈ U.1 := h_mem_1962
  have h_loc_9715 : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [stalk_ideal_eq_map_germ _ x U hxU, h_loc_9715, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← stalk_ideal_eq_map_germ (F i) x U hxU]
  exact h i

private theorem list_range_sum_eq_finset_sum_2 (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem prod_pow_supported_at_zero {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem mem_order_locus_list_prod {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ order_at_least_locus (g j) (w j)) (l : List ℕ) :
    x ∈ order_at_least_locus ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [order_at_least_zero]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact inter_order_locus_subset_mul _ _ _ _ ⟨h a, ih⟩

theorem order_locus_subset_coefficient_locus (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    order_at_least_locus A m ⊆ order_at_least_locus (iterated_coefficient_ideal k p A m n) n := by
  intro x hx
  rw [mem_order_locus_iff_stalk_le_pow, coefficient_ideal_eq_supremum]
  refine stalk_sup_le_of_forall_le _ x _ ?_
  rintro ⟨c, hc⟩
  refine (mem_order_locus_iff_stalk_le_pow _ n x).mp ?_
  have key := mem_order_locus_list_prod x (fun j => iterate_ideal_sheaf_1 k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => order_locus_subset_pow _ _ _
        (order_locus_subset_iterate k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [list_range_sum_eq_finset_sum_2]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact order_locus_antitone _ hn key

theorem order_locus_pow (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    order_at_least_locus (A ^ s) (m * s) = order_at_least_locus A m := by
  rw [mul_comm]
  exact order_locus_pow_1 k p A hs m

theorem order_locus_ideal_comparison (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ iterated_coefficient_ideal k p I m (m * s)) :
    order_at_least_locus J (m * s) = order_at_least_locus I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← order_locus_pow k p I m hs]
    exact order_locus_antitone_1 h1 (m * s)
  · exact fun x hx => order_locus_antitone_1 h2 (m * s)
      (order_locus_subset_coefficient_locus k p I m (m * s) hx)

theorem pow_le_iterated_coefficient_ideal (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ iterated_coefficient_ideal k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [coefficient_ideal_eq_supremum]
  refine le_trans (le_of_eq ?_) hle
  have := prod_pow_supported_at_zero (fun j => iterate_ideal_sheaf_1 k p j I) s m'
  rw [this]
  simp

theorem multiplicity_bound_factorizations {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ multiplicity_bound m = r * tower_stage_bound m ∧ 1 ≤ s ∧ multiplicity_bound m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [multiplicity_bound_one, tower_stage_bound_one]
    · rw [multiplicity_bound_one]
  · obtain ⟨t, ht⟩ := dvd_tower_stage_bound m m (by omega) le_rfl
    have h_lt_269 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := tower_stage_bound_pos m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, multiplicity_bound_eq_mul h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) h_lt_269
      omega
    · rw [multiplicity_bound_eq_mul h, ht]
      ring

private theorem smooth_tower_of_smooth_steps (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_loc_23664 : ∀ i, i < d.length → boundary_resolution_condition (d.proj i ≫ p) (d.center i) (d.transform_ideal_list_2 E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [SchemeTowerOver.proj_zero_1]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := smooth_comp_of_center_condition (h_loc_23664 j hj) (d.boundary_lt_eq j hj)
      rw [SchemeTowerOver.proj_succ, Category.assoc]
      exact hb

private theorem tower_smooth_of_local_conditions (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_loc_23664 : ∀ i, i < d.length → boundary_resolution_condition (d.proj i ≫ p) (d.center i) (d.transform_ideal_list_2 E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := smooth_tower_of_smooth_steps k p E d hiso h_loc_23664 i hi
  infer_instance

private theorem coefficient_ideal_pullback_condition (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E)
    (hπ : ideal_morphism_condition π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : pullback_ideal_sheaf π Z ^ m * A' = A.comap π)
    (hB' : pullback_ideal_sheaf π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ iterated_coefficient_ideal k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ iterated_coefficient_ideal k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := pullback_ideal_sheaf_condition hπ
  constructor
  · refine hF.le_of_pow_mul_le_pow_mul (m * s) ?_
    have commute_adjoin_of_commute_pow : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc pullback_ideal_sheaf π Z ^ (m * s) * A' ^ s
        = (pullback_ideal_sheaf π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := commute_adjoin_of_commute_pow
      _ = pullback_ideal_sheaf π Z ^ (m * s) * B' := hB'.symm
  · refine hF.le_of_pow_mul_le_pow_mul (m * s) ?_
    have hct : A' = controlled_transform π Z A m hπ hA :=
      eq_controlled_transform π Z A m hπ hA A' hA'
    calc pullback_ideal_sheaf π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (iterated_coefficient_ideal k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ pullback_ideal_sheaf π Z ^ (m * s) *
            iterated_coefficient_ideal k p₁ (controlled_transform π Z A m hπ hA) m (m * s) :=
          coefficient_ideal_transform_condition k p π p₁ hp₁ Z E int_109 hπ A m hA (m * s)
      _ = pullback_ideal_sheaf π Z ^ (m * s) * iterated_coefficient_ideal k p₁ A' m (m * s) := by rw [hct]

private theorem order_locus_of_power_containment (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ iterated_coefficient_ideal k p I m (m * s))
    (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (h_loc_23664 : ∀ i, i < d.length → boundary_resolution_condition (d.proj i ≫ p) (d.center i) (d.transform_ideal_list_2 E i))
    (h_loc_11950 : ∀ i, i < d.length →
      order_at_least_locus (d.ideal_transform_tower J (m * s) i) (m * s) = order_at_least_locus (d.ideal_transform_tower I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ order_at_least_locus (d.ideal_transform_tower I m i) m) :
    (∀ i, i ≤ d.length →
        order_at_least_locus (d.ideal_transform_tower J (m * s) i) (m * s) = order_at_least_locus (d.ideal_transform_tower I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B = (d.ideal_transform_tower I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        pullback_ideal_sheaf (d.map i) (d.center i) ^ (m * s) * B =
          (d.ideal_transform_tower J (m * s) i).comap (d.map i)) := by
  have eval2_smul_of_is_homogeneous : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    smooth_tower_of_smooth_steps k p E d hiso h_loc_23664
  have key : ∀ i, i ≤ d.length →
      (d.ideal_transform_tower I m i) ^ s ≤ d.ideal_transform_tower J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.ideal_transform_tower J (m * s) i ≤
          iterated_coefficient_ideal k (d.proj i ≫ p) (d.ideal_transform_tower I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [SchemeTowerOver.ideal_transform_tower_zero]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro tan_101
          have := tan_101
          have := hiso
          simp only [SchemeTowerOver.ideal_transform_tower_zero]
          have heq : (iterated_coefficient_ideal k p I m (m * s)).comap d.isoZero.hom
              = iterated_coefficient_ideal k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            coefficient_ideal_smooth_base_change k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have h_le_535 : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih h_le_535
        have := eval2_smul_of_is_homogeneous j h_le_535
        have := hft j h_le_535
        have := hft (j + 1) hj
        have h_loc_16900 : order_at_least_locus (d.ideal_transform_tower J (m * s) j) (m * s)
            = order_at_least_locus (d.ideal_transform_tower I m j) m :=
          order_locus_ideal_comparison k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have h_loc_3818 := h_loc_11950 j hj' h_loc_16900
        have h_le_1240 : d.ideal_transform_tower I m j ≤ d.center j ^ m :=
          ideal_boundary_of_smooth_center (d.proj j ≫ p) (d.center j) _ (d.transform_ideal_list_2 E j) (h_loc_23664 j hj') m h_loc_3818
        have h_mem_481 : d.ideal_transform_tower J (m * s) j ≤ d.center j ^ (m * s) := by
          refine ideal_boundary_of_smooth_center (d.proj j ≫ p) (d.center j) _ (d.transform_ideal_list_2 E j)
            (h_loc_23664 j hj') (m * s) ?_
          rw [h_loc_16900]
          exact h_loc_3818
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := exists_unique_ideal_transform (d.map j) (d.center j)
          (d.ideal_transform_tower I m j) m (d.boundary_lt_eq j hj') h_le_1240
        obtain ⟨vector_submodule_of_matrix, hB1, -⟩ := exists_unique_ideal_transform (d.map j) (d.center j)
          (d.ideal_transform_tower J (m * s) j) (m * s) (d.boundary_lt_eq j hj') h_mem_481
        have h_loc_22436 : pullback_ideal_sheaf (d.map j) (d.center j) ^ m * d.ideal_transform_tower I m (j + 1)
            = (d.ideal_transform_tower I m j).comap (d.map j) :=
          d.ideal_transform_comparison I m j ⟨A1, hA1⟩
        have h_loc_20682 : pullback_ideal_sheaf (d.map j) (d.center j) ^ (m * s) *
              d.ideal_transform_tower J (m * s) (j + 1)
            = (d.ideal_transform_tower J (m * s) j).comap (d.map j) :=
          d.ideal_transform_comparison J (m * s) j ⟨vector_submodule_of_matrix, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [SchemeTowerOver.proj_succ, Category.assoc]
        obtain ⟨r1, r2⟩ := coefficient_ideal_pullback_condition k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.transform_ideal_list_2 E j) (h_loc_23664 j hj') (d.boundary_lt_eq j hj') m s
          (d.ideal_transform_tower I m j) (d.ideal_transform_tower J (m * s) j) (d.ideal_transform_tower I m (j + 1))
          (d.ideal_transform_tower J (m * s) (j + 1)) h_le_1240 h_loc_22436 h_loc_20682 ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      order_at_least_locus (d.ideal_transform_tower J (m * s) i) (m * s) = order_at_least_locus (d.ideal_transform_tower I m i) m := by
    intro i hi
    have := eval2_smul_of_is_homogeneous i hi
    have := hft i hi
    exact order_locus_ideal_comparison k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have height_ratio_le : ∀ i, i < d.length →
      (d.ideal_transform_tower I m i ≤ d.center i ^ m) ∧
        (d.ideal_transform_tower J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := eval2_smul_of_is_homogeneous i (Nat.le_of_succ_le hi)
    have h_loc_9092 := h_loc_11950 i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact ideal_boundary_of_smooth_center (d.proj i ≫ p) (d.center i) _ (d.transform_ideal_list_2 E i) (h_loc_23664 i hi) m h_loc_9092
    · refine ideal_boundary_of_smooth_center (d.proj i ≫ p) (d.center i) _ (d.transform_ideal_list_2 E i)
        (h_loc_23664 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact h_loc_9092
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := exists_unique_ideal_transform (d.map i) (d.center i)
      (d.ideal_transform_tower I m i) m (d.boundary_lt_eq i hi) (height_ratio_le i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := exists_unique_ideal_transform (d.map i) (d.center i)
      (d.ideal_transform_tower J (m * s) i) (m * s) (d.boundary_lt_eq i hi) (height_ratio_le i hi).2
    exact ⟨B, hB⟩

theorem ideal_condition_of_section : boundary_induction_principle.{u} := by
  intro k val_151 valuation_condition_of_analytic_hypotheses prime_measure_eq_4 X p hp1 hp2 I m _hm h_arg_11288 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := tower_smooth_of_local_conditions k p E d hiso hI.boundary_open_subscheme_property
      obtain ⟨hc, -, h_loc_4154⟩ := order_locus_of_power_containment k p I J m s hs h1 h2 E d
        hiso hft hI.boundary_open_subscheme_property (fun i hi _ => hI.invariant_boundary_lt_eq i hi)
      exact { exists_pow_eq_point := h_loc_4154
              invariant_boundary_lt_eq := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.invariant_boundary_lt_eq i hi
              smooth_boundary_strata := hI.smooth_boundary_strata
              boundary_open_subscheme_property := hI.boundary_open_subscheme_property }
    · intro blo_104
      have hft := tower_smooth_of_local_conditions k p E d hiso blo_104.boundary_open_subscheme_property
      obtain ⟨hc, h_arg_8507, -⟩ := order_locus_of_power_containment k p I J m s hs h1 h2 E d
        hiso hft blo_104.boundary_open_subscheme_property
        (fun i hi heq => by
          rw [← heq]
          exact blo_104.invariant_boundary_lt_eq i hi)
      exact { exists_pow_eq_point := h_arg_8507
              invariant_boundary_lt_eq := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact blo_104.invariant_boundary_lt_eq i hi
              smooth_boundary_strata := blo_104.smooth_boundary_strata
              boundary_open_subscheme_property := blo_104.boundary_open_subscheme_property }
  · intro hI i hi
    have hft := tower_smooth_of_local_conditions k p E d hiso hI.boundary_open_subscheme_property
    obtain ⟨hc, -, -⟩ := order_locus_of_power_containment k p I J m s hs h1 h2 E d
      hiso hft hI.boundary_open_subscheme_property (fun i hi _ => hI.invariant_boundary_lt_eq i hi)
    exact hc i hi

theorem center_extension_condition_holds : center_extension_condition.{u} := by
  intro k val_151 valuation_condition_of_analytic_hypotheses prime_measure_eq_4 X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, twisted_real_part_cosine_bound, hs, hms⟩ := multiplicity_bound_factorizations hm
  have h_loc_4569 : relative_ideal_filtration k p I m = iterated_coefficient_ideal k p I m (m * s) := by rw [relative_filtration_eq_coefficient_ideal, hms]
  have h1 : I ^ s ≤ relative_ideal_filtration k p I m := by
    rw [h_loc_4569]
    exact pow_le_iterated_coefficient_ideal k p I hm s
  have h2 : relative_ideal_filtration k p I m ≤ iterated_coefficient_ideal k p I m (m * s) := le_of_eq h_loc_4569
  have h_loc_18083 := ideal_condition_of_section.{u} k X p I m hm hmax s hs
    (relative_ideal_filtration k p I m) h1 h2 E d
  rw [← hms] at h_loc_18083
  have he1 : 1 ≤ multiplicity_bound m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨h_loc_18083.1, h_loc_18083.2, ?_, ?_⟩
  · have h5 := boundary_descent_principle_holds.{u} k X p I m hm hmax
      (multiplicity_bound m) he1
    rw [relative_filtration_eq_coefficient_ideal]
    exact h5
  · have h_loc_9582 := scheme_reduction.{u} k X p I m hm hmax r hr
    rw [← twisted_real_part_cosine_bound] at h_loc_9582
    rw [relative_filtration_eq_coefficient_ideal]
    exact h_loc_9582

theorem resolution_principles_of_hypotheses (h1 : resolution_existence_principle.{u}) (h2 : resolution_compatibility_principle.{u}) :
    SchemeResolutionPrinciples.{u} where
  center_extension_condition_holds := center_extension_condition_holds.{u}
  scheme_resolution_property := h1
  ideal_sheaf_pair_bound := h2
  ideal_sheaf_eq_of_max_order := ideal_sheaf_eq_of_max_order.{u}
  scheme_comparison_1 := scheme_comparison_1.{u}
  boundary_descent_principle_holds :=
    boundary_descent_principle_holds.{u}
  scheme_ideal_property_1 := scheme_ideal_property_1.{u}
  scheme_boundary_property := scheme_boundary_property.{u}
  scheme_reduction := scheme_reduction.{u}
  scheme_resolution_condition_holds := scheme_resolution_condition_holds.{u}
  ideal_condition_of_section := ideal_condition_of_section.{u}

end SchemeGeometry_7
