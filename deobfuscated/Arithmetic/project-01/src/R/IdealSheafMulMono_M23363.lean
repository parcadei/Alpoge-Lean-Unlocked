import Mathlib
import R.CoordinateHyperplaneIdeal_M00076
import R.LaurentCoefficientBound_M09965
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.NonemptyOrderLocus_M10459

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

private theorem ideal_sheaf_mul_mono {X : Scheme.{u}} {A B C D : X.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  have h : ∀ U : X.affineOpens, (A * C).ideal U ≤ (B * D).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mono (h1 U) (h2 U)
  exact h

private theorem ideal_pow_antitone {X : Scheme.{u}} (I : X.IdealSheafData) {a b : ℕ}
    (h : b ≤ a) : I ^ a ≤ I ^ b := by
  have hU : ∀ U : X.affineOpens, (I ^ a).ideal U ≤ (I ^ b).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right h
  exact hU

private theorem list_prod_map_mono {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ L : List ℕ, (∀ j ∈ L, f j ≤ g j) → (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil =>
      intro _
      exact le_rfl
  | cons a L ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact ideal_sheaf_mul_mono (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem prod_range_one_1 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) :
    ((List.range 1).map f).prod = f 0 := by
  have h : List.range 1 = [0] := rfl
  rw [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private def index_multiplicity (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) : ℕ :=
  if h : j < m then (t ⟨j, h⟩ : ℕ) else 0

private theorem index_multiplicity_eq (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) (hj : j < m) :
    index_multiplicity m s t j = (t ⟨j, hj⟩ : ℕ) :=
  dif_pos hj

private theorem le_weighted_sum_min (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    s ≤ ∑ j ∈ Finset.range m, (m - j) * min (c j) s := by
  by_cases h : ∀ j ∈ Finset.range m, c j ≤ s
  · refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
    intro j hj
    rw [min_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hjs⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : 1 ≤ m - j := by omega
    have h_loc_5629 : s ≤ (m - j) * min (c j) s := by
      have stable_subspace_of_commuting_span : min (c j) s = s := min_eq_right (le_of_lt hjs)
      rw [stable_subspace_of_commuting_span]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (m - j) * s := Nat.mul_le_mul h1 (le_refl s)
    refine le_trans h_loc_5629 (Finset.single_le_sum
      (f := fun j : ℕ => (m - j) * min (c j) s) ?_ hj)
    intro i _
    exact Nat.zero_le _

theorem weighted_product_bound_1 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ c j)).prod ≤
      iterated_coefficient_ideal k p I m s := by
  rw [coefficient_ideal_eq_supremum]
  exact le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
    ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod) ⟨c, hc⟩

private theorem iterated_coefficient_ideal_eq_sup (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    iterated_coefficient_ideal k p I m s =
      ⨆ t : {t : Fin m → Fin (s + 1) //
          s ≤ ∑ j ∈ Finset.range m, (m - j) * index_multiplicity m s t j},
        ((List.range m).map
          (fun j => iterate_ideal_sheaf_1 k p j I ^ index_multiplicity m s t.1 j)).prod := by
  rw [coefficient_ideal_eq_supremum]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨c, hc⟩
    have hex : ∀ j : ℕ, j < m →
        index_multiplicity m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j
          = min (c j) s := fun j hj => index_multiplicity_eq m s _ j hj
    have h_le_4656 : s ≤ ∑ j ∈ Finset.range m, (m - j) *
        index_multiplicity m s (fun i : Fin m =>
          (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j := by
      refine le_trans (le_weighted_sum_min m s c hc) (le_of_eq (Finset.sum_congr rfl ?_))
      intro j hj
      rw [hex j (Finset.mem_range.mp hj)]
    have height_bound_prod : ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ c j)).prod ≤
        ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^
          index_multiplicity m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j)).prod := by
      refine list_prod_map_mono _ _ (List.range m) fun j hj => ?_
      rw [hex j (List.mem_range.mp hj)]
      exact ideal_pow_antitone _ (min_le_left _ _)
    exact le_iSup_of_le ⟨_, h_le_4656⟩ height_bound_prod
  · rintro ⟨t, ht⟩
    exact le_iSup_of_le ⟨index_multiplicity m s t, ht⟩ le_rfl

theorem ideal_pow_le_self {X : Scheme.{u}} (I : X.IdealSheafData) {c : ℕ}
    (hc : 1 ≤ c) : I ^ c ≤ I := by
  have h : ∀ U : X.affineOpens, (I ^ c).ideal U ≤ I.ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (by omega)
  exact h

theorem iterated_coefficient_ideal_one (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    iterated_coefficient_ideal k p I 1 1 = I := by
  rw [coefficient_ideal_eq_supremum]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c 0 := by simpa using hc
    have key : ((List.range 1).map (fun j => iterate_ideal_sheaf_1 k p j I ^ c j)).prod ≤ I := by
      rw [prod_range_one_1]
      exact ideal_pow_le_self I hc1
    exact key
  · have key : I ≤ ((List.range 1).map
        (fun j => iterate_ideal_sheaf_1 k p j I ^ ((fun _ : ℕ => 1) j))).prod := by
      rw [prod_range_one_1]
      exact le_of_eq (pow_one I).symm
    exact le_trans key (le_iSup
      (fun c : {c : ℕ → ℕ // 1 ≤ ∑ j ∈ Finset.range 1, (1 - j) * c j} =>
        ((List.range 1).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod)
      ⟨fun _ => 1, by simp⟩)

theorem relative_ideal_filtration_one (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    relative_ideal_filtration k p I 1 = I := by
  rw [relative_filtration_eq_coefficient_ideal, multiplicity_bound_one, iterated_coefficient_ideal_one]

theorem iterated_ideal_order_bound (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (s : ℕ) (h : order_at_least_locus I m = (∅ : Set X)) :
    iterated_coefficient_ideal k p I m s = ⊤ := by
  classical
  have hm1 : m - 1 + 1 = m := by omega
  have htop : iterate_ideal_sheaf_1 k p (m - 1) I = ⊤ :=
    iterate_ideal_eq_top_of_empty_locus k p I (m - 1) (by rw [hm1]; exact h)
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have par_101 : m - (m - 1) = 1 := by omega
  have heq : ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0)
      = (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) :=
    Finset.sum_eq_single (m - 1) (fun b _ hb => by rw [if_neg hb, mul_zero])
      (fun hb => absurd hmem hb)
  have h3 : (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) = s := by simp [par_101]
  have hsum : s ≤ ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0) :=
    (heq.trans h3).ge
  have height_bound_prod : ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^
      (if j = m - 1 then s else 0))).prod = ⊤ := by
    have h1 : ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^
        (if j = m - 1 then s else 0))).prod = 1 := by
      refine List.prod_eq_one ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      by_cases hj : j = m - 1
      · subst hj
        rw [htop, ← Scheme.IdealSheafData.one_eq_top, one_pow]
      · rw [if_neg hj, pow_zero]
    rw [h1, Scheme.IdealSheafData.one_eq_top]
  rw [coefficient_ideal_eq_supremum]
  exact top_le_iff.mp (le_trans (le_of_eq height_bound_prod.symm)
    (le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod)
      ⟨fun j => if j = m - 1 then s else 0, hsum⟩))

theorem empty_order_locus_of_smooth (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (h : order_at_least_locus I m = (∅ : Set X)) :
    relative_ideal_filtration k p I m = ⊤ := by
  rw [relative_filtration_eq_coefficient_ideal]
  exact iterated_ideal_order_bound k p I hm (multiplicity_bound m) h

theorem smooth_pullback_iterated_ideal (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m s : ℕ) :
    iterated_coefficient_ideal k (h ≫ p) (I.comap h) m s = (iterated_coefficient_ideal k p I m s).comap h := by
  rw [iterated_coefficient_ideal_eq_sup k (h ≫ p) (I.comap h) m s, iterated_coefficient_ideal_eq_sup k p I m s,
    Scheme.IdealSheafData.comap_i_sup]
  refine iSup_congr fun t => ?_
  have h_loc_24996 : (fun j : ℕ =>
        iterate_ideal_sheaf_1 k (h ≫ p) j (I.comap h) ^ index_multiplicity m s t.1 j)
      = (fun J : X.IdealSheafData => J.comap h) ∘
        (fun j : ℕ => iterate_ideal_sheaf_1 k p j I ^ index_multiplicity m s t.1 j) := by
    funext j
    show iterate_ideal_sheaf_1 k (h ≫ p) j (I.comap h) ^ index_multiplicity m s t.1 j
        = (iterate_ideal_sheaf_1 k p j I ^ index_multiplicity m s t.1 j).comap h
    rw [smooth_pullback_differential_ideal k p h j I, Scheme.IdealSheafData.comap_pow]
  rw [Scheme.IdealSheafData.comap_list_prod_1, List.map_map]
  exact congrArg List.prod
    (congrArg (fun F : ℕ → Y.IdealSheafData => List.map F (List.range m)) h_loc_24996)

theorem smooth_scheme_pullback (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m : ℕ) :
    relative_ideal_filtration k (h ≫ p) (I.comap h) m = (relative_ideal_filtration k p I m).comap h := by
  rw [relative_filtration_eq_coefficient_ideal, relative_filtration_eq_coefficient_ideal]
  exact smooth_pullback_iterated_ideal k p h I m (multiplicity_bound m)

end SchemeGeometry_7
