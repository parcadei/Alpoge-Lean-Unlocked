import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.ExistsAffineOpenSubset_M61815
import R.OpenLePreimageTop_M26590
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem ideal_sheaf_condition_3.le_of_pow_mul_le_pow_mul {Y : Scheme.{u}}
    {F B B' : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F) (n : ℕ)
    (h : F ^ n * B ≤ F ^ n * B') : B ≤ B' :=
  (hF.pow n).ideal_mul_le_mul_cancel_left h

theorem comap_range_product {X Y : Scheme.{u}} (π : Y ⟶ X) (f : ℕ → X.IdealSheafData) (m : ℕ) :
    (((List.range m).map f).prod).comap π =
      ((List.range m).map (fun j => (f j).comap π)).prod := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih]
    simp

private theorem prod_range_mono {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j ≤ g j) →
      ((List.range m).map f).prod ≤ ((List.range m).map g).prod := fun _ h =>
  List.prod_le_prod' fun j hj => h j (List.mem_range.mp hj)

private theorem prod_range_map_congr {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j = g j) →
      ((List.range m).map f).prod = ((List.range m).map g).prod := fun _ h =>
  congrArg List.prod (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem prod_powers_factor {X : Scheme.{u}} (F : X.IdealSheafData)
    (G : ℕ → X.IdealSheafData) (w c : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map (fun j => (F ^ (w j) * G j) ^ (c j))).prod =
      F ^ (∑ j ∈ Finset.range n, w j * c j) *
        ((List.range n).map (fun j => G j ^ (c j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih, Finset.sum_range_succ, pow_add]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      ← pow_mul]
    rw [mul_mul_mul_comm]

theorem coefficient_ideal_transform_condition (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] [IsLocallyNoetherian P₁]
    (π : P₁ ⟶ P) [LocallyOfFiniteType (π ≫ p)] (p₁ : P₁ ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (int_109 : boundary_resolution_condition p Z E)
    (hπ : ideal_morphism_condition π Z) (A : P.IdealSheafData) (m : ℕ) (hA : A ≤ Z ^ m) (u : ℕ) :
    (iterated_coefficient_ideal k p A m u).comap π ≤
      pullback_ideal_sheaf π Z ^ u *
        iterated_coefficient_ideal k p₁ (controlled_transform π Z A m hπ hA) m u := by
  subst hp₁
  refine le_trans (Scheme.IdealSheafData.comap_i_sup π
    (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j A ^ (c.1 j))).prod)).le
    (iSup_le ?_)
  rintro ⟨c, hc⟩
  refine le_trans (le_of_eq (comap_range_product π
    (fun j => iterate_ideal_sheaf_1 k p j A ^ c j) m)) ?_
  refine le_trans (prod_range_mono _
    (fun j => (pullback_ideal_sheaf π Z ^ (m - j) *
      iterate_ideal_sheaf_1 k (π ≫ p) j (controlled_transform π Z A m hπ hA)) ^ c j) m ?_) ?_
  · intro j hj
    refine le_trans (le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.comap_pow
      (iterate_ideal_sheaf_1 k p j A) π (c j))) ?_
    exact pow_le_pow_left'
      (smooth_blowup_boundary k p π Z E int_109 hπ A m hA j
        (Nat.le_of_lt hj)) (c j)
  · refine le_trans (le_of_eq (prod_powers_factor (pullback_ideal_sheaf π Z)
      (fun j => iterate_ideal_sheaf_1 k (π ≫ p) j (controlled_transform π Z A m hπ hA))
      (fun j => m - j) c m)) ?_
    refine mul_le_mul' (pow_le_pow_right_of_le_one' le_top hc) ?_
    exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterate_ideal_sheaf_1 k (π ≫ p) j
        (controlled_transform π Z A m hπ hA) ^ (d.1 j))).prod) ⟨c, hc⟩

theorem coefficient_ideal_smooth_base_change (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (h : Y ⟶ P) [AlgebraicGeometry.Smooth h]
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (hq : q = h ≫ p)
    (A : P.IdealSheafData) (m u : ℕ) :
    (iterated_coefficient_ideal k p A m u).comap h = iterated_coefficient_ideal k q (A.comap h) m u := by
  subst hq
  refine le_antisymm ?_ ?_
  · refine le_trans (Scheme.IdealSheafData.comap_i_sup h
      (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j A ^ (c.1 j))).prod)).le
      (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq (comap_range_product h
      (fun j => iterate_ideal_sheaf_1 k p j A ^ c j) m)) ?_
    refine le_trans (prod_range_mono _
      (fun j => iterate_ideal_sheaf_1 k (h ≫ p) j (A.comap h) ^ c j) m ?_) ?_
    · intro j _
      refine le_of_eq ?_
      show (iterate_ideal_sheaf_1 k p j A ^ c j).comap h
          = iterate_ideal_sheaf_1 k (h ≫ p) j (A.comap h) ^ c j
      rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
        smooth_pullback_differential_ideal k p h j A]
    · exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j =>
          iterate_ideal_sheaf_1 k (h ≫ p) j (A.comap h) ^ (d.1 j))).prod) ⟨c, hc⟩
  · refine le_trans (le_of_eq (coefficient_ideal_eq_supremum k (h ≫ p) (A.comap h) m u)) (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq ?_) (AlgebraicGeometry.Scheme.IdealSheafData.comap_mono h
      (le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j A ^ (d.1 j))).prod) ⟨c, hc⟩))
    refine Eq.trans (prod_range_map_congr _
      (fun j => (iterate_ideal_sheaf_1 k p j A ^ c j).comap h) m ?_)
      (comap_range_product h (fun j => iterate_ideal_sheaf_1 k p j A ^ c j) m).symm
    intro j _
    show iterate_ideal_sheaf_1 k (h ≫ p) j (A.comap h) ^ c j
        = (iterate_ideal_sheaf_1 k p j A ^ c j).comap h
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, smooth_pullback_differential_ideal k p h j A]

end SchemeGeometry_7
