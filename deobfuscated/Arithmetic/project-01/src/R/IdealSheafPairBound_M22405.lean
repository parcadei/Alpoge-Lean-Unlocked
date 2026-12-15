import Mathlib
import R.OpenLePreimageTop_M26590
import R.NonemptyOrderLocus_M10459

universe u v w

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

private theorem prod_pow_mul_prod_pow {M : Type u} [CommMonoid M] (f : ℕ → M) (c d : ℕ → ℕ) :
    ∀ L : List ℕ, ((L.map fun j => f j ^ c j).prod * (L.map fun j => f j ^ d j).prod)
      = (L.map fun j => f j ^ (c j + d j)).prod := by
  intro L
  rw [← List.prod_map_mul]
  simp [pow_add]

private theorem ideal_isup {X : Scheme.{u}} {ι : Type v} (f : ι → X.IdealSheafData)
    (U : X.affineOpens) : (⨆ i, f i).ideal U = ⨆ i, (f i).ideal U := by simp

private theorem isup_mul_isup_le {X : Scheme.{u}} {ι : Type v} {κ : Type w}
    (f : ι → X.IdealSheafData) (g : κ → X.IdealSheafData) (h : X.IdealSheafData)
    (H : ∀ i j, f i * g j ≤ h) : (⨆ i, f i) * (⨆ j, g j) ≤ h := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show (⨆ i, f i).ideal U * (⨆ j, g j).ideal U ≤ h.ideal U
  rw [ideal_isup, ideal_isup, Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  exact Scheme.IdealSheafData.le_def.mp (H i j) U

private theorem ideal_sheaf_mul_mono_1 {X : Scheme.{u}} {a b c d : X.IdealSheafData}
    (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show a.ideal U * c.ideal U ≤ b.ideal U * d.ideal U
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

theorem scheme_resolution_property : resolution_existence_principle.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s
  rw [coefficient_ideal_eq_supremum, coefficient_ideal_eq_supremum]
  refine iSup_le fun c => ?_
  exact le_iSup_of_le ⟨c.1, le_trans (Nat.le_succ s) c.2⟩ le_rfl

theorem ideal_sheaf_pair_bound : resolution_compatibility_principle.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s t
  rw [coefficient_ideal_eq_supremum, coefficient_ideal_eq_supremum, coefficient_ideal_eq_supremum]
  refine isup_mul_isup_le _ _ _ fun c d => ?_
  refine le_iSup_of_le ⟨fun j => c.1 j + d.1 j, ?_⟩ (le_of_eq ?_)
  · show s + t ≤ ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
    have hsum : ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
        = (∑ j ∈ Finset.range m, (m - j) * c.1 j) + ∑ j ∈ Finset.range m, (m - j) * d.1 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.mul_add _ _ _
    have h1 := c.2
    have h2 := d.2
    omega
  · exact prod_pow_mul_prod_pow (fun j => iterate_ideal_sheaf_1 k p j I) c.1 d.1 (List.range m)

theorem nonempty_order_locus_char_zero (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : NonemptyOrderLocus I m) (s j : ℕ) (hj : 1 ≤ j) :
    iterated_coefficient_ideal k p I m s ^ j ≤ iterated_coefficient_ideal k p I m (j * s) := by
  induction j, hj using Nat.le_induction with
  | base => exact le_of_eq (by rw [pow_one, one_mul])
  | succ n _ ih =>
      calc iterated_coefficient_ideal k p I m s ^ (n + 1)
          = iterated_coefficient_ideal k p I m s ^ n * iterated_coefficient_ideal k p I m s := pow_succ _ _
        _ ≤ iterated_coefficient_ideal k p I m (n * s) * iterated_coefficient_ideal k p I m s :=
            ideal_sheaf_mul_mono_1 ih le_rfl
        _ ≤ iterated_coefficient_ideal k p I m (n * s + s) := ideal_sheaf_pair_bound k X p I m hm hI (n * s) s
        _ = iterated_coefficient_ideal k p I m ((n + 1) * s) := by rw [Nat.succ_mul]

theorem nonempty_order_locus_reduction (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : NonemptyOrderLocus I m) (r j : ℕ) (hj : 1 ≤ j) :
    iterated_coefficient_ideal k p I m (r * tower_stage_bound m) ^ j ≤ iterated_coefficient_ideal k p I m (j * (r * tower_stage_bound m)) :=
  nonempty_order_locus_char_zero k X p I m hm hI (r * tower_stage_bound m) j hj

end SchemeGeometry_7
