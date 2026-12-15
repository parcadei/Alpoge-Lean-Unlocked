import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section h_arg_7207

variable {X : Scheme.{u}}

theorem mem_upper_bounds_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bdd_above_of_order_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem point_order_le_global_order (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (x : ↥X) :
    ideal_order_at N x ≤ ((ideal_sheaf_order N : ℕ) : ℕ∞) := by
  have hxB : ideal_order_at N x ≤ (B : ℕ∞) := hB x
  have h_ne_57 : (B : ℕ∞) ≠ ⊤ := by simp
  have eva_108 : ideal_order_at N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact h_ne_57 (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp eva_108
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y := ⟨x, hm.le⟩
  have hle : m ≤ ideal_sheaf_order N := le_csSup (bdd_above_of_order_bound N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem ideal_sheaf_order_le (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    ideal_sheaf_order N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} ≤ B
  exact csSup_le' (mem_upper_bounds_of_order_bound N hB)

theorem exists_point_attaining_ideal_order_1 [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, ideal_order_at N x = ((ideal_sheaf_order N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := bdd_above_of_order_bound N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have h_loc_20176 : ideal_sheaf_order N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := rfl
  refine ⟨x, ?_⟩
  rw [h_loc_20176]
  refine le_antisymm ?_ hx
  have h_loc_11024 : ideal_order_at N x ≤ (B : ℕ∞) := hB x
  have hne_top : ideal_order_at N x ≠ ⊤ := by
    intro h
    rw [h] at h_loc_11024
    simp at h_loc_11024
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_1884 : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} := le_csSup hbdd h_mem_1884
  calc ideal_order_at N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem maximal_order_locus_nonempty [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    (order_at_least_locus N (ideal_sheaf_order N)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_point_attaining_ideal_order_1 N hB
  exact ⟨x, (mem_order_at_least_locus N (ideal_sheaf_order N) x).mpr hx.ge⟩

theorem ideal_sheaf_order_of_is_empty [IsEmpty ↥X] (N : X.IdealSheafData) :
    ideal_sheaf_order N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} = 0
  rw [h, h0]

theorem ideal_order_at_lt_of_order_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) {c : ℕ} (hc : ideal_sheaf_order N < c) (x : ↥X) :
    ideal_order_at N x < (c : ℕ∞) := by
  have h1 : ideal_order_at N x ≤ ((ideal_sheaf_order N : ℕ) : ℕ∞) := point_order_le_global_order N hB x
  have h2 : ((ideal_sheaf_order N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem order_locus_empty_of_order_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) {c : ℕ} (hc : ideal_sheaf_order N < c) :
    order_at_least_locus N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ ideal_order_at N x := (mem_order_at_least_locus N c x).mp hx
    exact absurd h1 (not_le.mpr (ideal_order_at_lt_of_order_lt N hB hc x))
  · intro hx
    exact hx.elim

theorem order_lt_of_locus_empty (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : order_at_least_locus N c = ∅) :
    ideal_sheaf_order N < c := by
  have key : ideal_sheaf_order N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ ideal_order_at N x) := by
      intro hcon
      have hmem : x ∈ order_at_least_locus N c := (mem_order_at_least_locus N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end h_arg_7207

section h_arg_10949

variable {X : Scheme.{u}}

theorem mem_upper_bounds_of_order_bound_on (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bounded_orders_on_subset (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem order_at_le_order_on_set (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    ideal_order_at N x ≤ ((ideal_order_on_set N S : ℕ) : ℕ∞) := by
  have hxB : ideal_order_at N x ≤ (B : ℕ∞) := hB x
  have eva_108 : ideal_order_at N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp eva_108
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ ideal_order_at N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ ideal_order_on_set N S := le_csSup (bounded_orders_on_subset N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem ideal_order_on_set_le_1 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    ideal_order_on_set N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} ≤ B
  exact csSup_le' (mem_upper_bounds_of_order_bound_on N hB S)

theorem exists_point_attaining_ideal_order (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, ideal_order_at N x = ((ideal_order_on_set N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := bounded_orders_on_subset N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have h_loc_20176 : ideal_order_on_set N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [h_loc_20176]
  refine le_antisymm ?_ hx
  have h_loc_11024 : ideal_order_at N x ≤ (B : ℕ∞) := hB x
  have hne_top : ideal_order_at N x ≠ ⊤ := by
    intro h
    rw [h] at h_loc_11024
    simp at h_loc_11024
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_1884 : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := le_csSup hbdd h_mem_1884
  calc ideal_order_at N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem ideal_order_on_empty (N : X.IdealSheafData) :
    ideal_order_on_set N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ ideal_order_at N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ ideal_order_at N x} = 0
  rw [h, h0]

theorem order_on_set_lt_of_forall (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, ideal_order_at N x < (c : ℕ∞)) :
    ideal_order_on_set N S < c := by
  have key : ideal_order_on_set N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem ideal_order_at_lt_of_order_on_set_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : ideal_order_on_set N S < c) {x : ↥X} (hx : x ∈ S) :
    ideal_order_at N x < (c : ℕ∞) := by
  have h1 : ideal_order_at N x ≤ ((ideal_order_on_set N S : ℕ) : ℕ∞) :=
    order_at_le_order_on_set N hB S hx
  have h2 : ((ideal_order_on_set N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem order_on_set_eq_zero_iff (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    ideal_order_on_set N S = 0 ↔ ∀ x ∈ S, ideal_order_at N x = 0 := by
  constructor
  · intro h x hx
    have h1 : ideal_order_at N x ≤ ((ideal_order_on_set N S : ℕ) : ℕ∞) :=
      order_at_le_order_on_set N hB S hx
    rw [h] at h1
    have h2 : ideal_order_at N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have valuation_polynomial_data : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have form_nonneg_of_mem : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast form_nonneg_of_mem
      omega
    have key : ideal_order_on_set N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x} ≤ 0
      exact csSup_le' valuation_polynomial_data
    omega

end h_arg_10949

section Combination

variable {X : Scheme.{u}}

theorem order_locus_sup_eq_inter (A J : X.IdealSheafData) (c : ℕ) :
    order_at_least_locus (A ⊔ J) c = order_at_least_locus A c ∩ order_at_least_locus J c := by
  ext x
  simp only [Set.mem_inter_iff, mem_order_at_least_locus, order_sup_eq_min_1, le_min_iff]

theorem weighted_sum_order (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    ideal_order_at (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * ideal_order_at N x) ((s : ℕ∞) * ideal_order_at I x) := by
  rw [order_sup_eq_min_1, ideal_order_pow k p, ideal_order_pow k p]

theorem order_locus_sup_pow (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    order_at_least_locus (N ^ m ⊔ I ^ s) (m * s) = order_at_least_locus N s ∩ order_at_least_locus I m := by
  rw [order_locus_sup_eq_inter, order_locus_pow_1 k p N hm s, mul_comm m s,
    order_locus_pow_1 k p I hs m]

theorem order_sup_pow_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ order_at_least_locus I m, ideal_order_at N x ≤ (s : ℕ∞)) (x : ↥X) :
    ideal_order_at (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [weighted_sum_order k p N I m s x]
  by_cases hx : x ∈ order_at_least_locus I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : ideal_order_at N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * ideal_order_at N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : ideal_order_at I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((mem_order_at_least_locus I m x).mpr hc)))
    calc (s : ℕ∞) * ideal_order_at I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem order_locus_sup_empty_iff (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    order_at_least_locus (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ order_at_least_locus I m, ideal_order_at N x < (s : ℕ∞) := by
  rw [order_locus_sup_pow k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ order_at_least_locus N s ∩ order_at_least_locus I m :=
      ⟨(mem_order_at_least_locus N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((mem_order_at_least_locus N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section h_arg_13393

variable {X Y : Scheme.{u}}

theorem smooth_pullback_order_bound (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (y : ↥Y) :
    ideal_order_at (N.comap h) y ≤ (B : ℕ∞) := by
  rw [ideal_order_at_smooth_comap k p h N y]
  exact hB _

theorem ideal_sheaf_order_smooth_comap (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) :
    ideal_sheaf_order (N.comap h) ≤ ideal_sheaf_order N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ ideal_order_at (N.comap h) y} ≤ ideal_sheaf_order N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [ideal_order_at_smooth_comap k p h N y] at hy
  exact le_csSup (bdd_above_of_order_bound N hB) ⟨h.base y, hy⟩

theorem smooth_comap_order_comparison (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) (m : ℕ) :
    ideal_order_on_set (N.comap h) (order_at_least_locus (I.comap h) m)
      ≤ ideal_order_on_set N (order_at_least_locus I m) := by
  show sSup {n : ℕ | ∃ y ∈ order_at_least_locus (I.comap h) m, (n : ℕ∞) ≤ ideal_order_at (N.comap h) y}
      ≤ ideal_order_on_set N (order_at_least_locus I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : order_at_least_locus (I.comap h) m = ⇑h.base ⁻¹' order_at_least_locus I m := order_at_least_locus_comap_smooth k p h I m
  have hx : h.base y ∈ order_at_least_locus I m := by
    rw [hcs] at hy
    exact hy
  have h_loc_11950 : ideal_order_at (N.comap h) y = ideal_order_at N (h.base y) := ideal_order_at_smooth_comap k p h N y
  rw [h_loc_11950] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ order_at_least_locus I m, (n : ℕ∞) ≤ ideal_order_at N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (bounded_orders_on_subset N hB (order_at_least_locus I m)) hmem

theorem image_order_locus_subset (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' order_at_least_locus (N.comap h) c ⊆ order_at_least_locus N c := by
  rw [order_at_least_locus_comap_smooth k p h N c]
  exact Set.image_preimage_subset _ _

theorem smooth_comap_order_locus (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_order_at N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : ideal_sheaf_order (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ order_at_least_locus N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, ideal_order_at (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    smooth_pullback_order_bound k p h N hB z
  have h1 : (c : ℕ∞) ≤ ideal_order_at N (h.base y) := (mem_order_at_least_locus N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ ideal_order_at (N.comap h) y := by
    rw [ideal_order_at_smooth_comap k p h N y]
    exact h1
  have h3 : c ≤ ideal_sheaf_order (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ ideal_order_at (N.comap h) z}
    exact le_csSup (bdd_above_of_order_bound (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end h_arg_13393

end SchemeGeometry_7

end
