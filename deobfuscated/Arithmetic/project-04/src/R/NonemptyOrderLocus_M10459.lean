import Mathlib
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenMem_M62299
import R.ResidueTensorDifferentialMul_M66133
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

variable {X : Scheme.{u}}

def marked_ideal_condition (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, ideal_order_at I x ≤ (m : ℕ∞)

theorem order_bound_iff_1 (I : X.IdealSheafData) (m : ℕ) :
    marked_ideal_condition I m ↔ ∀ x : X, ideal_order_at I x ≤ (m : ℕ∞) := Iff.rfl

structure NonemptyOrderLocus (I : X.IdealSheafData) (m : ℕ) : Prop where
  smooth_ideal_reduction : marked_ideal_condition I m
  order_locus_nonempty : (order_at_least_locus I m).Nonempty

def tower_stage_bound (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem tower_stage_bound_eq_fold (m : ℕ) : tower_stage_bound m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem tower_stage_bound_one : tower_stage_bound 1 = 1 := rfl

def multiplicity_bound (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * tower_stage_bound m

theorem multiplicity_bound_of_le_one {m : ℕ} (h : m ≤ 1) : multiplicity_bound m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * tower_stage_bound m) = 1
  exact if_pos h

theorem multiplicity_bound_eq_mul {m : ℕ} (h : 2 ≤ m) : multiplicity_bound m = (m - 1) * tower_stage_bound m := by
  show (if m ≤ 1 then 1 else (m - 1) * tower_stage_bound m) = (m - 1) * tower_stage_bound m
  exact if_neg (by omega)

theorem multiplicity_bound_one : multiplicity_bound 1 = 1 := multiplicity_bound_of_le_one le_rfl

noncomputable def iterated_coefficient_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod

theorem coefficient_ideal_eq_supremum (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    iterated_coefficient_ideal k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => iterate_ideal_sheaf_1 k p j I ^ (c.1 j))).prod := rfl

noncomputable def relative_ideal_filtration (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  iterated_coefficient_ideal k p I m (multiplicity_bound m)

theorem relative_filtration_eq_coefficient_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : relative_ideal_filtration k p I m = iterated_coefficient_ideal k p I m (multiplicity_bound m) := rfl

def resolution_existence_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, iterated_coefficient_ideal k p I m (s + 1) ≤ iterated_coefficient_ideal k p I m s

def resolution_compatibility_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s t : ℕ, iterated_coefficient_ideal k p I m s * iterated_coefficient_ideal k p I m t ≤ iterated_coefficient_ideal k p I m (s + t)

def boundary_reduction_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, relative_differential_ideal k p (iterated_coefficient_ideal k p I m (s + 1)) = iterated_coefficient_ideal k p I m s

def boundary_extension_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, 1 ≤ s →
      iterate_ideal_sheaf_1 k p (s - 1) (iterated_coefficient_ideal k p I m s) =
        iterate_ideal_sheaf_1 k p (m - 1) I

def boundary_descent_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, 1 ≤ s →
      iterate_ideal_sheaf_1 k p (s - 1) (iterated_coefficient_ideal k p I m s) *
          relative_differential_ideal k p (iterated_coefficient_ideal k p I m s) ≤ iterated_coefficient_ideal k p I m s

def boundary_pullback_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ r t : ℕ, (m - 1) * tower_stage_bound m ≤ t →
      iterated_coefficient_ideal k p I m (r * tower_stage_bound m) * iterated_coefficient_ideal k p I m t =
        iterated_coefficient_ideal k p I m (r * tower_stage_bound m + t)

def boundary_comparison_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      iterated_coefficient_ideal k p I m (r * tower_stage_bound m) ^ j = iterated_coefficient_ideal k p I m (j * (r * tower_stage_bound m))

def resolution_base_change_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * tower_stage_bound m →
      iterate_ideal_sheaf_1 k p i (iterated_coefficient_ideal k p I m (r * tower_stage_bound m)) ^ (r * tower_stage_bound m) ≤
        iterated_coefficient_ideal k p I m (r * tower_stage_bound m) ^ (r * tower_stage_bound m - i)

def iterated_coefficient_ideal_order_locus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, 1 ≤ s →
      order_at_least_locus (iterated_coefficient_ideal k p I m s) s = order_at_least_locus I m ∧ marked_ideal_condition (iterated_coefficient_ideal k p I m s) s

theorem iterated_coefficient_ideal_order_locus.apply (h : iterated_coefficient_ideal_order_locus.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : NonemptyOrderLocus I m) (s : ℕ) (hs : 1 ≤ s) :
    order_at_least_locus (iterated_coefficient_ideal k p I m s) s = order_at_least_locus I m ∧ marked_ideal_condition (iterated_coefficient_ideal k p I m s) s :=
  h k X p I m hm hmax s hs

theorem iterated_coefficient_ideal_order_locus.order_locus_reduction_of_smooth (h : iterated_coefficient_ideal_order_locus.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : NonemptyOrderLocus I m) (s : ℕ) (hs : 1 ≤ s) :
    order_at_least_locus (iterated_coefficient_ideal k p I m s) s = order_at_least_locus I m :=
  (h k X p I m hm hmax s hs).1

theorem iterated_coefficient_ideal_order_locus.smooth_ideal_reduction (h : iterated_coefficient_ideal_order_locus.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : NonemptyOrderLocus I m) (s : ℕ) (hs : 1 ≤ s) :
    marked_ideal_condition (iterated_coefficient_ideal k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def boundary_induction_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ iterated_coefficient_ideal k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : SchemeTowerOver X),
        (d.SchemeTowerIdealConditions p I m E ↔ d.SchemeTowerIdealConditions p J (m * s) E) ∧
        (d.SchemeTowerIdealConditions p I m E → ∀ i : ℕ, i ≤ d.length →
          order_at_least_locus (d.ideal_transform_tower J (m * s) i) (m * s) = order_at_least_locus (d.ideal_transform_tower I m i) m)

def center_extension_condition : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → NonemptyOrderLocus I m →
    ∀ (E : List X.IdealSheafData) (d : SchemeTowerOver X),
      (d.SchemeTowerIdealConditions p I m E ↔ d.SchemeTowerIdealConditions p (relative_ideal_filtration k p I m) (multiplicity_bound m) E) ∧
      (d.SchemeTowerIdealConditions p I m E → ∀ i : ℕ, i ≤ d.length →
        order_at_least_locus (d.ideal_transform_tower (relative_ideal_filtration k p I m) (multiplicity_bound m) i) (multiplicity_bound m) =
          order_at_least_locus (d.ideal_transform_tower I m i) m) ∧
      (iterate_ideal_sheaf_1 k p (multiplicity_bound m - 1) (relative_ideal_filtration k p I m) *
          relative_differential_ideal k p (relative_ideal_filtration k p I m) ≤ relative_ideal_filtration k p I m) ∧
      (∀ i : ℕ, i < multiplicity_bound m →
        iterate_ideal_sheaf_1 k p i (relative_ideal_filtration k p I m) ^ multiplicity_bound m ≤
          relative_ideal_filtration k p I m ^ (multiplicity_bound m - i))

structure SchemeResolutionPrinciples : Prop where
  center_extension_condition_holds : center_extension_condition.{u}
  scheme_resolution_property : resolution_existence_principle.{u}
  ideal_sheaf_pair_bound : resolution_compatibility_principle.{u}
  ideal_sheaf_eq_of_max_order : boundary_reduction_principle.{u}
  scheme_comparison_1 : boundary_extension_principle.{u}
  boundary_descent_principle_holds : boundary_descent_principle.{u}
  scheme_ideal_property_1 : boundary_pullback_principle.{u}
  scheme_boundary_property : boundary_comparison_principle.{u}
  scheme_reduction : resolution_base_change_principle.{u}
  scheme_resolution_condition_holds : iterated_coefficient_ideal_order_locus.{u}
  ideal_condition_of_section : boundary_induction_principle.{u}

end SchemeGeometry_7
