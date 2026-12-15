import Mathlib
import P.IntegralDifferentialTensorLattice_M98769
import P.NormRangeLeFixed_M30070

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1

private theorem pow_preserves_coordinate_pair {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (prepend_coordinate_pair : ℕ → AddSubgroup X) (h_loc_23633 : ∀ r x, x ∈ prepend_coordinate_pair r → σ x ∈ prepend_coordinate_pair r) (r i : ℕ) (y : X)
    (hy : y ∈ prepend_coordinate_pair r) : (σ ^ i) y ∈ prepend_coordinate_pair r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (h_loc_23633 r y hy)

private theorem endomorphism_pow_mem {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (prepend_coordinate_pair : ℕ → AddSubgroup X) (h_loc_23633 : ∀ r x, x ∈ prepend_coordinate_pair r → σ x ∈ prepend_coordinate_pair r) (r : ℕ) (y : X)
    (hy : y ∈ prepend_coordinate_pair r) : endomorphism_power σ n y ∈ prepend_coordinate_pair r := by
  have e : endomorphism_power σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold endomorphism_power; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => pow_preserves_coordinate_pair σ prepend_coordinate_pair h_loc_23633 r i y hy)

private theorem kernel_trivial_of_separation {X : Type*} [AddCommGroup X] (prepend_coordinate_pair : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (h_finite_34 : ∀ r y, y ∈ prepend_coordinate_pair r → T y ∈ prepend_coordinate_pair r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ prepend_coordinate_pair r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ prepend_coordinate_pair r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ prepend_coordinate_pair r)
    (step : ∀ r x, x ∈ prepend_coordinate_pair r → x ∈ K → ∃ y ∈ prepend_coordinate_pair r, x - T y ∈ prepend_coordinate_pair (r + 1))
    (htop : prepend_coordinate_pair 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ prepend_coordinate_pair r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let distinguished_filtration : ℕ → X := fun r => f r (xs r)
  have h_ne_zero_278 : xs 0 = x := rfl
  have h_loc_11260 : ∀ r, xs (r + 1) = xs r - T (distinguished_filtration r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ prepend_coordinate_pair r ∧ xs r ∈ K),
      distinguished_filtration r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ prepend_coordinate_pair r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [h_loc_11260, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, distinguished_filtration r ∈ prepend_coordinate_pair r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, distinguished_filtration i) := by
    intro r
    induction r with
    | zero => rw [h_ne_zero_278, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [h_loc_11260, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp distinguished_filtration hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, distinguished_filtration i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (prepend_coordinate_pair r).sub_mem (hmem r).1 (h_finite_34 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem endomorphism_filtration_bound {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (prepend_coordinate_pair : ℕ → AddSubgroup X) (hanti : ∀ r, prepend_coordinate_pair (r + 1) ≤ prepend_coordinate_pair r)
    (htop : prepend_coordinate_pair 0 = ⊤) (h_loc_23633 : ∀ r x, x ∈ prepend_coordinate_pair r → σ x ∈ prepend_coordinate_pair r)
    (hsep : ∀ x, (∀ r, x ∈ prepend_coordinate_pair r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ prepend_coordinate_pair r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ prepend_coordinate_pair r)
    (symmetric_shear_conjugation : ∀ r x, x ∈ prepend_coordinate_pair r → σ x - x ∈ prepend_coordinate_pair (r + 1) → ∃ y ∈ prepend_coordinate_pair r, x - endomorphism_power σ n y ∈ prepend_coordinate_pair (r + 1))
    (g1 : ∀ r x, x ∈ prepend_coordinate_pair r → endomorphism_power σ n x ∈ prepend_coordinate_pair (r + 1) →
      ∃ y ∈ prepend_coordinate_pair r, x - (y - σ y) ∈ prepend_coordinate_pair (r + 1)) :
    Nat.card (integral_differential_tensor_lattice σ n) = 1 ∧ Nat.card (iterate_fixed_points σ n) = 1 := by
  have h_loc_23878 : ∀ r y, y ∈ prepend_coordinate_pair r → endomorphism_power σ n y ∈ prepend_coordinate_pair r := endomorphism_pow_mem σ n prepend_coordinate_pair h_loc_23633
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (endomorphism_power σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := kernel_trivial_of_separation prepend_coordinate_pair (endomorphism_power σ n) (1 - σ).ker h_loc_23878
        (fun y => norm_range_le_fixed σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => symmetric_shear_conjugation r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : integral_differential_tensor_lattice σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : integral_differential_tensor_lattice σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (integral_differential_tensor_lattice σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : integral_differential_tensor_lattice σ n)
  · have hDf : ∀ r y, y ∈ prepend_coordinate_pair r → (1 - σ) y ∈ prepend_coordinate_pair r := by
      intro r y hy
      show y - σ y ∈ prepend_coordinate_pair r
      exact (prepend_coordinate_pair r).sub_mem hy (h_loc_23633 r y hy)
    have key : ∀ z : (endomorphism_power σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := kernel_trivial_of_separation prepend_coordinate_pair (1 - σ) (endomorphism_power σ n).ker hDf
        (fun y => difference_range_le_norm_ker σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : endomorphism_power σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : iterate_fixed_points σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : iterate_fixed_points σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (iterate_fixed_points σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : iterate_fixed_points σ n)

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
