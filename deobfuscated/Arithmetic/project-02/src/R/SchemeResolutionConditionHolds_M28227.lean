import Mathlib
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.NonemptyOrderLocus_M10459
import R.IdealDegreeBoundSub_M45780
import R.CoefficientIdealOnAffine_M16383

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

private theorem dvd_foldr_lcm_of_mem : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (dvd_foldr_lcm_of_mem l w h) (Nat.dvd_lcm_right _ _)

theorem dvd_tower_stage_bound (m w : ℕ) (hw : 1 ≤ w) (h_lt_729 : w ≤ m) : w ∣ tower_stage_bound m :=
  dvd_foldr_lcm_of_mem _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem positive_range_lcm :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := positive_range_lcm n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem tower_stage_bound_pos (m : ℕ) : 0 < tower_stage_bound m :=
  positive_range_lcm m 1 Nat.one_pos

private theorem le_cast_of_not_succ_le {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | eva_108
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp eva_108
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem scheme_ideal_property_1 : boundary_pullback_principle.{u} := by
  intro k hk hchar h_loc_7548 X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, coefficient_ideal_on_affine, coefficient_ideal_on_affine,
    coefficient_ideal_on_affine]
  exact @gap_basis_ideal_mul k _ _ _ (sections_algebra k p U.1) (I.ideal U) m (tower_stage_bound m)
    (tower_stage_bound_pos m) (fun w hw1 exists_norm_reduction => dvd_tower_stage_bound m w hw1 exists_norm_reduction) r t ht

theorem scheme_boundary_property : boundary_comparison_principle.{u} := by
  intro k hk hchar h_loc_7548 X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, coefficient_ideal_on_affine, coefficient_ideal_on_affine]
  exact @gap_basis_ideal_pow k _ _ _ (sections_algebra k p U.1) (I.ideal U) m (tower_stage_bound m)
    (tower_stage_bound_pos m) (fun w hw1 exists_norm_reduction => dvd_tower_stage_bound m w hw1 exists_norm_reduction) r hr j hj

theorem scheme_reduction : resolution_base_change_principle.{u} := by
  intro k hk hchar h_loc_7548 X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, iterate_ideal_sheaf_apply, coefficient_ideal_on_affine]
  exact @gap_basis_pow_le_sub k _ _ _ (sections_algebra k p U.1) (I.ideal U) m
    (tower_stage_bound m) (tower_stage_bound_pos m) (fun w hw1 exists_norm_reduction => dvd_tower_stage_bound m w hw1 exists_norm_reduction) r hr i hi

theorem scheme_resolution_condition_holds : iterated_coefficient_ideal_order_locus.{u} := by
  intro k hk hchar h_loc_7548 X p hsmooth hft I m hm hmax s hs
  have hC := scheme_comparison_1 k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := support_iterate_eq_order_locus k p (iterated_coefficient_ideal k p I m s) hs
    have hB := support_iterate_eq_order_locus k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have h_le_5750 : ideal_order_at I x ≤ (m : ℕ∞) := hmax.smooth_ideal_reduction x
    have hx2 : x ∉ order_at_least_locus I (m + 1) := by
      rw [mem_order_at_least_locus]
      intro hcon
      have hle := le_trans hcon h_le_5750
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : order_at_least_locus (iterate_ideal_sheaf_1 k p (m - 1) I) ((m + 1) - (m - 1))
        = order_at_least_locus I (m + 1) := order_locus_iterate k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ ideal_order_at (iterate_ideal_sheaf_1 k p (m - 1) I) x) := by
      rw [← mem_order_at_least_locus]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine le_cast_of_not_succ_le ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ ideal_order_at (iterated_coefficient_ideal k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := order_bound_after_differentiation k p (iterated_coefficient_ideal k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end SchemeGeometry_7
