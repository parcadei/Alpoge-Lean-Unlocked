import Mathlib
import P.CurvePointBound_M13907
import P.ExistsUniformTraceBound_M54329
import P.ValuationNatEqPrimeZpow_M92771
import P.FinsuppWeightBound_M53844

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace residue_matrix_condition_6.C.IntegralAdjunction
open Polynomial WeierstrassCurve.Affine


variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

theorem weight_dichotomy (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem eq_zero_of_nonneg_sum_three_eq_zero {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases weight_dichotomy a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases weight_dichotomy b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases weight_dichotomy c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem valuation_nat_cast_nonnegative (w : AddValuation characteristic_locus (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : characteristic_locus) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem reindexing_value_neg {l : characteristic_locus} (P : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (-P) = definable_exists_of_reindexing P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem x_coord_zero {l : characteristic_locus} : definable_exists_of_reindexing (0 : (MarkedLabel l).toAffine.Point) = 0 := rfl

theorem eq_marked_point_of_x_eq_zero {l : characteristic_locus} (hl : l ≠ 0) (P : (MarkedLabel l).toAffine.Point) (hP : P ≠ 0)
    (hx : definable_exists_of_reindexing P = 0) : P = paired_compatibility_data l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [definable_exists_of_reindexing] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [MarkedLabel] at heq
    subst heq
    rfl

theorem neg_paired_data_eq {l : characteristic_locus} (hl : l ≠ 0) : -(paired_compatibility_data l hl) = paired_compatibility_data l hl := by
  unfold paired_compatibility_data
  rw [Point.neg_some]
  simp [negY, MarkedLabel]

theorem two_smul_paired_data {l : characteristic_locus} (hl : l ≠ 0) : 2 • (paired_compatibility_data l hl) = 0 := by
  calc 2 • (paired_compatibility_data l hl) = paired_compatibility_data l hl + paired_compatibility_data l hl := two_nsmul _
    _ = paired_compatibility_data l hl + -(paired_compatibility_data l hl) := by rw [neg_paired_data_eq]
    _ = 0 := add_neg_cancel _

theorem x_coord_marked_point {l : characteristic_locus} (hl : l ≠ 0) : definable_exists_of_reindexing (paired_compatibility_data l hl) = 0 := rfl

theorem torsion_valuation_of_unit_order (matrix_geometry_identity : weierstrass_torsion_valuation_bound_1) {l : characteristic_locus} (hl : l ≠ 0) (level_ne_one : l ≠ 1) (w : AddValuation characteristic_locus (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : characteristic_locus) = 0)
    (T : (MarkedLabel l).toAffine.Point) (hT : n • T = 0) (adj_101 : T ≠ 0) : 0 ≤ w (definable_exists_of_reindexing T) := by
  have h := matrix_geometry_identity characteristic_locus (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl level_ne_one T n hn hT adj_101
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem with_top_cast_add_le {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem int_succ_le_of_cast_lt {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases weight_dichotomy X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem one_le_positive_extended_integer {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases weight_dichotomy X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem eq_lower_bound_of_add_eq_twice {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases weight_dichotomy X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases weight_dichotomy Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h_loc_21736 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure SmoothHomogeneousPresentation (l : characteristic_locus) (w : AddValuation characteristic_locus (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  level_ne_one : l ≠ 1
  matrix_geometry_identity : weierstrass_torsion_valuation_bound_1
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : characteristic_locus) = 0
  exists_norm_reduction : w (2 : characteristic_locus) = 0
  he0 : n • paired_compatibility_data l hl = 0

section Main
variable {l : characteristic_locus} {w : AddValuation characteristic_locus (WithTop ℤ)} {n : ℕ}

theorem SmoothHomogeneousPresentation.nonneg_of_invariant_approximation (hS : SmoothHomogeneousPresentation l w n) {P : (MarkedLabel l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (definable_exists_of_reindexing P) :=
  torsion_valuation_of_unit_order hS.matrix_geometry_identity hS.hl hS.level_ne_one w hS.hwl n hS.hn hS.hwn P hP hP0

theorem SmoothHomogeneousPresentation.invariant_period_coefficient (hS : SmoothHomogeneousPresentation l w n) : w (4 : characteristic_locus) = 0 := by
  have : (4 : characteristic_locus) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.exists_norm_reduction, add_zero]

theorem SmoothHomogeneousPresentation.valuation_parameter_eq_zero (hS : SmoothHomogeneousPresentation l w n) : w (exists_adjoin_generator_smul_sq l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [exists_adjoin_generator_smul_sq, AddValuation.map_neg, h]

theorem valuation_sub_eq_left_of_lt {x : characteristic_locus} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem SmoothHomogeneousPresentation.point_ne_zero_of_finite_valuation (hS : SmoothHomogeneousPresentation l w n) {P : (MarkedLabel l).toAffine.Point} {t : ℤ}
    (h : w (definable_exists_of_reindexing P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [x_coord_zero, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem torsion_pair_valuation (hS : SmoothHomogeneousPresentation l w n) {P Q : (MarkedLabel l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (h_ne_zero_368 : Q ≠ 0) (hwP : w (definable_exists_of_reindexing P) = 0) (h_loc_20749 : w (definable_exists_of_reindexing Q) = 0)
    (hPQ : P ≠ Q) (h_arg_11482 : P ≠ -Q) : w (definable_exists_of_reindexing (P + Q)) = 0 ∧ w (definable_exists_of_reindexing (P - Q)) = 0 := by
  have h := (weierstrass_arithmetic_condition_holds_4 characteristic_locus l hS.hl hS.level_ne_one P Q hP0 h_ne_zero_368 hPQ h_arg_11482).1
  have hs : 0 ≤ w (definable_exists_of_reindexing P - definable_exists_of_reindexing Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [h_loc_20749])
  have hpq : w (definable_exists_of_reindexing P * definable_exists_of_reindexing Q) = 0 := by rw [AddValuation.map_mul, hwP, h_loc_20749, add_zero]
  have hr : w (definable_exists_of_reindexing P * definable_exists_of_reindexing Q - l) = 0 := by
    rw [valuation_sub_eq_left_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => h_arg_11482 (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact eq_zero_of_nonneg_sum_three_eq_zero (hS.nonneg_of_invariant_approximation (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.nonneg_of_invariant_approximation (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem valuation_x_double_eq_zero (hS : SmoothHomogeneousPresentation l w n) {P : (MarkedLabel l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (h_le_2847 : 2 • P ≠ 0) (hwP : w (definable_exists_of_reindexing P) = 0) : w (definable_exists_of_reindexing (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := field_lifting_criterion characteristic_locus l hS.hl hS.level_ne_one P hP0 h_le_2847
  have hfe : (f l).eval (definable_exists_of_reindexing P) = definable_exists_of_reindexing P * (definable_exists_of_reindexing P - 1) * (definable_exists_of_reindexing P - l) := by simp [f]
  have h4 : (4 : characteristic_locus) * (f l).eval (definable_exists_of_reindexing P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : definable_exists_of_reindexing (2 • P) * (4 * (f l).eval (definable_exists_of_reindexing P)) = (definable_exists_of_reindexing P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (definable_exists_of_reindexing P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (definable_exists_of_reindexing P ^ 2 - l) = 0 := by rw [valuation_sub_eq_left_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (definable_exists_of_reindexing P - l) = 0 := by rw [valuation_sub_eq_left_of_lt (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (definable_exists_of_reindexing P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have pairing_neg_left : 0 ≤ w (4 * (f l).eval (definable_exists_of_reindexing P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.invariant_period_coefficient, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (definable_exists_of_reindexing (2 • P)) + w (4 * (f l).eval (definable_exists_of_reindexing P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (eq_zero_of_nonneg_sum_three_eq_zero (hS.nonneg_of_invariant_approximation (by rw [smul_comm, hP, smul_zero]) h_le_2847) pairing_neg_left le_rfl h3).1

def point_valuation_condition_1 (n : ℕ) (w : AddValuation characteristic_locus (WithTop ℤ)) (P : (MarkedLabel l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (definable_exists_of_reindexing P) = 0)

theorem point_valuation_neg {P : (MarkedLabel l).toAffine.Point} (hP : point_valuation_condition_1 n w P) : point_valuation_condition_1 n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [reindexing_value_neg]; exact h)⟩

theorem point_valuation_add (hS : SmoothHomogeneousPresentation l w n) {P Q : (MarkedLabel l).toAffine.Point} (hP : point_valuation_condition_1 n w P)
    (hQ : point_valuation_condition_1 n w Q) : point_valuation_condition_1 n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases h_ne_zero_368 : Q = 0
  · subst h_ne_zero_368; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have h_loc_20749 := hQ.2.resolve_left h_ne_zero_368
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact valuation_x_double_eq_zero hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (torsion_pair_valuation hS hP.1 hQ.1 hP0 h_ne_zero_368 hwP h_loc_20749 hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def uniformized_torsion_subgroup (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (MarkedLabel l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (definable_exists_of_reindexing T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (point_valuation_add hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (point_valuation_neg ⟨hC a ha.1, ha.2⟩).2⟩

theorem mem_torsion_subgroup_iff (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (MarkedLabel l).toAffine.Point) :
    T ∈ uniformized_torsion_subgroup hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (definable_exists_of_reindexing T) = 0) := Iff.rfl

theorem valuation_condition_of_translation (hS : SmoothHomogeneousPresentation l w n) {T : (MarkedLabel l).toAffine.Point} (hT : n • T = 0) (adj_101 : T ≠ 0)
    (h_loc_15221 : w l ≤ w (definable_exists_of_reindexing T)) : point_valuation_condition_1 n w (T + paired_compatibility_data l hS.hl) := by
  have h_loc_20120 : n • (T + paired_compatibility_data l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨h_loc_20120, ?_⟩
  by_cases he : T = paired_compatibility_data l hS.hl
  · left; rw [he, ← two_nsmul, two_smul_paired_data]
  right
  have hx0 : definable_exists_of_reindexing T ≠ 0 := fun h => he (eq_marked_point_of_x_eq_zero hS.hl T adj_101 h)
  have eva_108 : T + paired_compatibility_data l hS.hl ≠ 0 := by
    intro h; apply he; rw [← neg_paired_data_eq hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.nonneg_of_invariant_approximation h_loc_20120 eva_108
  rw [weierstrass_reduction_condition_holds_4 characteristic_locus l hS.hl hS.level_ne_one T adj_101 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have h_loc_6446 : w (definable_exists_of_reindexing T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have h_loc_4601 : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases weight_dichotomy (w l) with h | ⟨a, ha⟩
  · exact absurd h h_loc_4601
  rcases weight_dichotomy (w (definable_exists_of_reindexing T)) with h | ⟨b, hb⟩
  · exact absurd h h_loc_6446
  rw [ha, hb] at h1 h_loc_15221 ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h_loc_21736 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast h_loc_15221
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem torsion_subgroup_large_valuation (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (MarkedLabel l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (adj_101 : T ≠ 0) (hlo_132 : T' ≠ 0) (hw : w l ≤ w (definable_exists_of_reindexing T)) (hw' : w l ≤ w (definable_exists_of_reindexing T')) :
    T - T' ∈ uniformized_torsion_subgroup hS C hC := by
  have hu := point_valuation_add hS (valuation_condition_of_translation hS (hC T hT) adj_101 hw) (point_valuation_neg (valuation_condition_of_translation hS (hC T' hT') hlo_132 hw'))
  have he : T + paired_compatibility_data l hS.hl + -(T' + paired_compatibility_data l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem torsion_subgroup_intermediate_valuation (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (MarkedLabel l).toAffine.Point} (hSC : S ∈ C) (h_lt_1099 : T ∈ C) (t : ℤ)
    (exc_101 : 0 < t) (core_of_structural_hypotheses : (t : WithTop ℤ) < w l) (h_loc_23872 : w (definable_exists_of_reindexing S) = t) (h_mem_1890 : w (definable_exists_of_reindexing T) = t) :
    S - T ∈ uniformized_torsion_subgroup hS C hC ∨ S + T ∈ uniformized_torsion_subgroup hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (uniformized_torsion_subgroup hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (uniformized_torsion_subgroup hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.point_ne_zero_of_finite_valuation h_loc_23872
  have adj_101 : T ≠ 0 := hS.point_ne_zero_of_finite_valuation h_mem_1890
  have h := (weierstrass_arithmetic_condition_holds_4 characteristic_locus l hS.hl hS.level_ne_one S T hS0 adj_101 h1 h2).2
  have hb : w (4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.invariant_period_coefficient, hS.valuation_parameter_eq_zero, h_loc_23872, h_mem_1890,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (definable_exists_of_reindexing S + definable_exists_of_reindexing T) := AddValuation.map_le_add w h_loc_23872.ge h_mem_1890.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, h_loc_23872, h_mem_1890, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact int_succ_le_of_cast_lt core_of_structural_hypotheses
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.exists_norm_reduction, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := with_top_cast_add_le e1 e2
  have hR : w (2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (definable_exists_of_reindexing S - definable_exists_of_reindexing T) := AddValuation.map_le_sub w h_loc_23872.ge h_mem_1890.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (definable_exists_of_reindexing (S + T)) :=
    one_le_positive_extended_integer (hS.nonneg_of_invariant_approximation (by rw [nsmul_add, hC S hSC, hC T h_lt_1099, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC h_lt_1099, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (definable_exists_of_reindexing (S - T)) :=
    one_le_positive_extended_integer (hS.nonneg_of_invariant_approximation (by rw [nsmul_sub, hC S hSC, hC T h_lt_1099, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC h_lt_1099, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (definable_exists_of_reindexing S - definable_exists_of_reindexing T) := by
    rw [two_nsmul]; exact with_top_cast_add_le hs hs
  have := with_top_cast_add_le hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem valuation_sum_of_unit_translate (hS : SmoothHomogeneousPresentation l w n) {T1 S : (MarkedLabel l).toAffine.Point} (hS0 : S ≠ 0)
    (h_loc_23872 : w (definable_exists_of_reindexing S) = 0) (t1 : ℤ) (exc_101 : 0 < t1) (core_of_structural_hypotheses : (t1 : WithTop ℤ) < w l)
    (h_mem_1890 : w (definable_exists_of_reindexing T1) = t1) :
    w (definable_exists_of_reindexing (T1 + S)) + w (definable_exists_of_reindexing (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have adj_101 : T1 ≠ 0 := hS.point_ne_zero_of_finite_valuation h_mem_1890
  have eva_108 : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [h_loc_23872] at h_mem_1890; exact eva_108 (by exact_mod_cast h_mem_1890.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [reindexing_value_neg, h_loc_23872] at h_mem_1890; exact eva_108 (by exact_mod_cast h_mem_1890.symm)
  have h := (weierstrass_arithmetic_condition_holds_4 characteristic_locus l hS.hl hS.level_ne_one T1 S adj_101 hS0 h1 h2).1
  have hd : w (definable_exists_of_reindexing T1 - definable_exists_of_reindexing S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, h_loc_23872, h_mem_1890]; exact_mod_cast exc_101), AddValuation.map_neg, h_loc_23872]
  have hp : w (definable_exists_of_reindexing T1 * definable_exists_of_reindexing S) = t1 := by rw [AddValuation.map_mul, h_mem_1890, h_loc_23872, add_zero]
  have hr : w (definable_exists_of_reindexing T1 * definable_exists_of_reindexing S - l) = t1 := by rw [valuation_sub_eq_left_of_lt (by rw [hp]; exact core_of_structural_hypotheses), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem subgroup_valuation_bound (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (MarkedLabel l).toAffine.Point} (h_lt_1099 : T ∈ C) (t : ℤ) (exc_101 : 0 < t)
    (core_of_structural_hypotheses : (t : WithTop ℤ) < w l) (h_mem_1890 : w (definable_exists_of_reindexing T) = t) {S' : (MarkedLabel l).toAffine.Point}
    (hS' : S' ∈ uniformized_torsion_subgroup hS C hC) : w (definable_exists_of_reindexing (T + S')) = t := by
  have hfin : (uniformized_torsion_subgroup hS C hC : Set (MarkedLabel l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (MarkedLabel l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, stable_subspace_of_commuting_span⟩ := Set.exists_min_image _ (fun S => w (definable_exists_of_reindexing (T + S))) hfin
    ⟨0, (uniformized_torsion_subgroup hS C hC).zero_mem⟩
  have h_mem_1278 : T + S1 ∈ C := C.add_mem h_lt_1099 hS1.1
  have hle : w (definable_exists_of_reindexing (T + S1)) ≤ t := by
    have := stable_subspace_of_commuting_span 0 (uniformized_torsion_subgroup hS C hC).zero_mem; rwa [add_zero, h_mem_1890] at this
  have h_le_4916 : T + S1 ∉ uniformized_torsion_subgroup hS C hC := by
    intro h
    have h' : T ∈ uniformized_torsion_subgroup hS C hC := by
      have := (uniformized_torsion_subgroup hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.point_ne_zero_of_finite_valuation h_mem_1890 h0
    · rw [h_mem_1890] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have h_ne_zero_1243 : T + S1 ≠ 0 := fun h => h_le_4916 (h ▸ (uniformized_torsion_subgroup hS C hC).zero_mem)
  have hnn : 0 ≤ w (definable_exists_of_reindexing (T + S1)) := hS.nonneg_of_invariant_approximation (hC _ h_mem_1278) h_ne_zero_1243
  have eva_108 : w (definable_exists_of_reindexing (T + S1)) ≠ 0 := fun h => h_le_4916 ⟨h_mem_1278, Or.inr h⟩
  rcases weight_dichotomy (w (definable_exists_of_reindexing (T + S1))) with h | ⟨t1, mem_base_of_mem_dvr_localizations⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [mem_base_of_mem_dvr_localizations] at hle hnn eva_108
  have h_le_4941 : t1 ≤ t := by exact_mod_cast hle
  have h_lt_144 : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => eva_108 (by rw [h]; rfl)
    omega
  have h_loc_1822 : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle core_of_structural_hypotheses
  have key : ∀ S ∈ uniformized_torsion_subgroup hS C hC, w (definable_exists_of_reindexing (T + S1 + S)) = t1 := by
    intro S h_loc_22687
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, mem_base_of_mem_dvr_localizations]
    have hp := valuation_sum_of_unit_translate hS hS0 (h_loc_22687.2.resolve_left hS0) t1 h_lt_144 h_loc_1822 mem_base_of_mem_dvr_localizations
    have a1 : w (definable_exists_of_reindexing (T + S1)) ≤ w (definable_exists_of_reindexing (T + S1 + S)) := by
      have := stable_subspace_of_commuting_span (S1 + S) ((uniformized_torsion_subgroup hS C hC).add_mem hS1 h_loc_22687); rwa [← add_assoc] at this
    have a2 : w (definable_exists_of_reindexing (T + S1)) ≤ w (definable_exists_of_reindexing (T + S1 - S)) := by
      have := stable_subspace_of_commuting_span (S1 - S) ((uniformized_torsion_subgroup hS C hC).sub_mem hS1 h_loc_22687); rwa [← add_sub_assoc] at this
    rw [mem_base_of_mem_dvr_localizations] at a1 a2
    exact eq_lower_bound_of_add_eq_twice a1 a2 hp
  have h_loc_10696 : w (definable_exists_of_reindexing T) = t1 := by
    have := key (-S1) ((uniformized_torsion_subgroup hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((uniformized_torsion_subgroup hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [h_mem_1890] at h_loc_10696; exact h_loc_10696.symm

end Main

section Count
variable {l : characteristic_locus} {w : AddValuation characteristic_locus (WithTop ℤ)}

def val (w : AddValuation characteristic_locus (WithTop ℤ)) (T : (MarkedLabel l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (definable_exists_of_reindexing T))

theorem coe_untop_eq {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases weight_dichotomy X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem le_and_le_pred_iff (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases weight_dichotomy X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem with_top_int_eq_iff (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases weight_dichotomy X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem sum_valuation_le_eq_sum_pred_add (BoundedProjectionData : Finset (MarkedLabel l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) ≤ (t : WithTop ℤ)))
    (fun T => w (definable_exists_of_reindexing T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => le_and_le_pred_iff (w (definable_exists_of_reindexing T)) t),
    Finset.filter_congr (fun T _ => with_top_int_eq_iff (w (definable_exists_of_reindexing T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem esymm_mem_of_prod_coeff_mem (K0 : Subfield characteristic_locus) (s : Multiset characteristic_locus)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem weierstrass_projection_factorization (C : AddSubgroup (MarkedLabel l).toAffine.Point) (BoundedProjectionData : Finset (MarkedLabel l).toAffine.Point)
    (hCs : (BoundedProjectionData : Set (MarkedLabel l).toAffine.Point) = marked_points l C) :
    polynomial_ideal_point_set_condition l C = ((BoundedProjectionData.val.map definable_exists_of_reindexing).map fun x => X - Polynomial.C x).prod := by
  rw [polynomial_ideal_point_set_condition, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem projected_roots_condition (K0 : Subfield characteristic_locus) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (BoundedProjectionData : Finset (MarkedLabel l).toAffine.Point)
    (h_loc_16179 : ∀ i, (((BoundedProjectionData.val.map definable_exists_of_reindexing).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (BoundedProjectionData.val.map definable_exists_of_reindexing) → ∀ z : ℤ,
      w ((BoundedProjectionData.val.map definable_exists_of_reindexing).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have combine_arithmetic_bounds := esymm_mem_of_prod_coeff_mem K0 _ h_loc_16179 m hm
    have eva_108 : (BoundedProjectionData.val.map definable_exists_of_reindexing).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ combine_arithmetic_bounds eva_108
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := residue_matrix_condition_6.G.local_valuation_bound characteristic_locus w (BoundedProjectionData.val.map definable_exists_of_reindexing) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ definable_exists_of_reindexing)
      (q := fun T => w (definable_exists_of_reindexing T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (coe_untop_eq (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section FiltrationBreakpoints
variable {l : characteristic_locus} {w : AddValuation characteristic_locus (WithTop ℤ)} {n : ℕ}

theorem finite_torsion_valuation_bound (hS : SmoothHomogeneousPresentation l w n) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (BoundedProjectionData : Finset (MarkedLabel l).toAffine.Point)
    (hCs : ∀ T, T ∈ BoundedProjectionData ↔ T ∈ C ∧ T ≠ 0) (h_loc_6343 : Finset (MarkedLabel l).toAffine.Point)
    (h_iff_50 : ∀ T, T ∈ h_loc_6343 ↔ T ∈ uniformized_torsion_subgroup hS C hC) {adjoint_relation_of_local_coordinates : (MarkedLabel l).toAffine.Point} (adj_101 : adjoint_relation_of_local_coordinates ∈ C) (t : ℤ)
    (exc_101 : 0 < t) (core_of_structural_hypotheses : (t : WithTop ℤ) < w l) (h_arg_1090 : w (definable_exists_of_reindexing adjoint_relation_of_local_coordinates) = t) :
    (BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = (t : WithTop ℤ))).card = h_loc_6343.card ∨
      (BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = (t : WithTop ℤ))).card = 2 * h_loc_6343.card := by
  classical
  have h_loc_24499 : (h_loc_6343.image (fun S => adjoint_relation_of_local_coordinates + S)).card = h_loc_6343.card :=
    Finset.card_image_of_injective _ (add_right_injective adjoint_relation_of_local_coordinates)
  have h_loc_13642 : (h_loc_6343.image (fun S => -adjoint_relation_of_local_coordinates + S)).card = h_loc_6343.card :=
    Finset.card_image_of_injective _ (add_right_injective (-adjoint_relation_of_local_coordinates))
  have hwn : w (definable_exists_of_reindexing (-adjoint_relation_of_local_coordinates)) = t := by rw [reindexing_value_neg]; exact h_arg_1090
  have hL : BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = (t : WithTop ℤ)) =
      h_loc_6343.image (fun S => adjoint_relation_of_local_coordinates + S) ∪ h_loc_6343.image (fun S => -adjoint_relation_of_local_coordinates + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, h_iff_50]
    constructor
    · rintro ⟨⟨h_lt_1099, _⟩, h_mem_1890⟩
      rcases torsion_subgroup_intermediate_valuation hS C hC h_lt_1099 adj_101 t exc_101 core_of_structural_hypotheses h_mem_1890 h_arg_1090 with h | h
      · left; exact ⟨T - adjoint_relation_of_local_coordinates, h, by abel⟩
      · right; exact ⟨T + adjoint_relation_of_local_coordinates, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := subgroup_valuation_bound hS C hC adj_101 t exc_101 core_of_structural_hypotheses h_arg_1090 hS'
        exact ⟨⟨C.add_mem adj_101 hS'.1, hS.point_ne_zero_of_finite_valuation hw⟩, hw⟩
      · have hw := subgroup_valuation_bound hS C hC (C.neg_mem adj_101) t exc_101 core_of_structural_hypotheses hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem adj_101) hS'.1, hS.point_ne_zero_of_finite_valuation hw⟩, hw⟩
  rw [hL]
  by_cases hm : -adjoint_relation_of_local_coordinates - adjoint_relation_of_local_coordinates ∈ uniformized_torsion_subgroup hS C hC
  · left
    have hsub : h_loc_6343.image (fun S => -adjoint_relation_of_local_coordinates + S) ⊆ h_loc_6343.image (fun S => adjoint_relation_of_local_coordinates + S) := by
      intro T hT
      simp only [Finset.mem_image, h_iff_50] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-adjoint_relation_of_local_coordinates - adjoint_relation_of_local_coordinates + S, (uniformized_torsion_subgroup hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, h_loc_24499]
  · right
    have hd : Disjoint (h_loc_6343.image (fun S => adjoint_relation_of_local_coordinates + S)) (h_loc_6343.image (fun S => -adjoint_relation_of_local_coordinates + S)) := by
      rw [Finset.disjoint_left]
      intro T h_mem_380 h_loc_17789
      simp only [Finset.mem_image, h_iff_50] at h_mem_380 h_loc_17789
      obtain ⟨S, hS', rfl⟩ := h_mem_380
      obtain ⟨S', hS'', h⟩ := h_loc_17789
      apply hm
      have he : -adjoint_relation_of_local_coordinates - adjoint_relation_of_local_coordinates = S - S' := by
        rw [show -adjoint_relation_of_local_coordinates - adjoint_relation_of_local_coordinates = (-adjoint_relation_of_local_coordinates + S') - S' - adjoint_relation_of_local_coordinates by abel, h]; abel
      rw [he]; exact (uniformized_torsion_subgroup hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, h_loc_24499, h_loc_13642]; ring

theorem card_mul_le_of_dvd_levels (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (h_le_6316 : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left h_le_6316 _
  have h_loc_13761 : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have h_loc_13632 : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h_loc_13632 h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, h_loc_11380, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left h_loc_11380 this
    constructor
    · by_contra matrix_comparison_of_local_data; rw [not_lt] at matrix_comparison_of_local_data
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le matrix_comparison_of_local_data
      linarith
    · by_contra matrix_comparison_of_local_data; rw [not_lt] at matrix_comparison_of_local_data
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left matrix_comparison_of_local_data he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end FiltrationBreakpoints

theorem period_shift_bound (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (int_109 : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (h_loc_9611 : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left h_loc_9611 (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem curve_point_bound_of_matrix_identity (matrix_geometry_identity : weierstrass_torsion_valuation_bound_1) : curve_point_bound_3 := by
  intro characteristic_locus _ _ _ w l hl level_ne_one C _ K0 e wl h_loc_7281 hwl h_lt_1295 h_loc_4966 h_loc_16179 hK
  classical
  have h_loc_17465 : ∀ T ∈ C, valuation_pow_degree_le_of_total_degree_le l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (MarkedLabel l).toAffine.Point) =
        ((0 : C) : (MarkedLabel l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * valuation_pow_degree_le_of_total_degree_le l C) • T = 0 := by
    intro T hT; rw [mul_smul, h_loc_17465 T hT, smul_zero]
  have h_le_1119 : 0 < valuation_pow_degree_le_of_total_degree_le l C := Nat.card_pos
  have h_le_1290 : 0 ≤ w (2 : characteristic_locus) := by
    have := valuation_nat_cast_nonnegative w 2; simpa using this
  have hsplit := h_loc_7281
  rw [AddValuation.map_mul] at hsplit
  have exists_norm_reduction : w (2 : characteristic_locus) = 0 :=
    (eq_zero_of_nonneg_sum_three_eq_zero h_le_1290 (valuation_nat_cast_nonnegative w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have h_lt_765 : 0 < w l := by rw [hwl]; exact_mod_cast h_lt_1295
  have hS : SmoothHomogeneousPresentation l w (2 * valuation_pow_degree_le_of_total_degree_le l C) :=
    { hl := hl, level_ne_one := level_ne_one, matrix_geometry_identity := matrix_geometry_identity, hwl := h_lt_765, hn := by omega,
      hwn := by push_cast; exact h_loc_7281, exists_norm_reduction := exists_norm_reduction,
      he0 := by rw [mul_comm, mul_smul, two_smul_paired_data, smul_zero] }
  obtain ⟨k, hk⟩ := hK l h_loc_4966 hl
  rw [hwl] at hk
  have h_loc_217 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have h_lt_18 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at h_loc_217; simp at h_loc_217; omega
    · exact h
  have h_loc_16974 : (e : ℤ) ∣ (wl : ℤ) := ⟨k, h_loc_217⟩
  have hfin : (C : Set (MarkedLabel l).toAffine.Point).Finite := Set.toFinite _
  have h_loc_12523 : (uniformized_torsion_subgroup hS C hC : Set (MarkedLabel l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set BoundedProjectionData := hfin.toFinset.erase 0 with h_arg_8846
  have hCs : ∀ T, T ∈ BoundedProjectionData ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [h_arg_8846, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have h_loc_377 : (BoundedProjectionData : Set (MarkedLabel l).toAffine.Point) = marked_points l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set h_loc_6343 := h_loc_12523.toFinset with h_arg_14412
  have h_iff_50 : ∀ T, T ∈ h_loc_6343 ↔ T ∈ uniformized_torsion_subgroup hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : valuation_pow_degree_le_of_total_degree_le l C = BoundedProjectionData.card + 1 := by
    rw [h_arg_8846, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), valuation_pow_degree_le_of_total_degree_le,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (uniformized_torsion_subgroup hS C hC) = h_loc_6343.card := by
    rw [h_arg_14412, ← Set.ncard_eq_toFinset_card _ h_loc_12523, ← Nat.card_coe_set_eq]
    rfl
  have h_lt_1123 : 0 < h_loc_6343.card := Finset.card_pos.2 ⟨0, (h_iff_50 0).2 (uniformized_torsion_subgroup hS C hC).zero_mem⟩
  have h_loc_10576 : ∀ i, (((BoundedProjectionData.val.map definable_exists_of_reindexing).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← weierstrass_projection_factorization C BoundedProjectionData h_loc_377]; exact h_loc_16179 i

  have hnn : ∀ T ∈ BoundedProjectionData, 0 ≤ w (definable_exists_of_reindexing T) := fun T hT =>
    hS.nonneg_of_invariant_approximation (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = 0) with h_arg_7554
  set AdjointInvariantProjector := BoundedProjectionData.filter (fun T => 0 < w (definable_exists_of_reindexing T) ∧ w (definable_exists_of_reindexing T) < w l) with h_arg_10431
  set finite_place_sum := BoundedProjectionData.filter (fun T => w l ≤ w (definable_exists_of_reindexing T)) with h_arg_4988
  have hcover : BoundedProjectionData.card ≤ Z.card + AdjointInvariantProjector.card + finite_place_sum.card := by
    have hsub : BoundedProjectionData ⊆ Z ∪ AdjointInvariantProjector ∪ finite_place_sum := by
      intro T hT
      simp only [h_arg_7554, h_arg_10431, h_arg_4988, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (definable_exists_of_reindexing T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc BoundedProjectionData.card ≤ (Z ∪ AdjointInvariantProjector ∪ finite_place_sum).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ AdjointInvariantProjector).card + finite_place_sum.card := Finset.card_union_le _ _
      _ ≤ Z.card + AdjointInvariantProjector.card + finite_place_sum.card := by have := Finset.card_union_le Z AdjointInvariantProjector; omega
  have int_109 : Z.card + 1 ≤ h_loc_6343.card := by
    have hsub : Z ⊆ h_loc_6343.erase 0 := by
      intro T hT
      rw [h_arg_7554, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, h_iff_50]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((h_iff_50 0).2 (uniformized_torsion_subgroup hS C hC).zero_mem)] at this
    omega
  have hH : finite_place_sum.card ≤ h_loc_6343.card := by
    rcases finite_place_sum.eq_empty_or_nonempty with h | ⟨T1, pol_110⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [h_arg_4988, Finset.mem_filter, hCs] at pol_110
    have hsub : finite_place_sum ⊆ h_loc_6343.image (fun S => T1 + S) := by
      intro T hT
      rw [h_arg_4988, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (h_iff_50 _).2 (torsion_subgroup_large_valuation hS C hC hT.1.1 pol_110.1.1 hT.1.2 pol_110.1.2 hT.2 pol_110.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h_loc_13319 : ∀ adjoint_relation_of_local_coordinates ∈ AdjointInvariantProjector, 0 < val w adjoint_relation_of_local_coordinates ∧ ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ) < w l ∧
      w (definable_exists_of_reindexing adjoint_relation_of_local_coordinates) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ) ∧ adjoint_relation_of_local_coordinates ∈ C := by
    intro adjoint_relation_of_local_coordinates adj_101
    rw [h_arg_10431, Finset.mem_filter, hCs] at adj_101
    obtain ⟨⟨h_lt_1099, _⟩, h0, hl'⟩ := adj_101
    have eva_108 : w (definable_exists_of_reindexing adjoint_relation_of_local_coordinates) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (definable_exists_of_reindexing adjoint_relation_of_local_coordinates) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ) := (coe_untop_eq eva_108).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, h_lt_1099⟩
    rw [heq] at h0; exact_mod_cast h0
  have h_mem_1581 : ∀ adjoint_relation_of_local_coordinates ∈ AdjointInvariantProjector,
      (BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ))).card = h_loc_6343.card ∨
        (BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ))).card = 2 * h_loc_6343.card := by
    intro adjoint_relation_of_local_coordinates adj_101
    obtain ⟨h0, hl', heq, h_lt_1099⟩ := h_loc_13319 adjoint_relation_of_local_coordinates adj_101
    exact finite_torsion_valuation_bound hS C hC BoundedProjectionData hCs h_loc_6343 h_iff_50 h_lt_1099 _ h0 hl' heq
  have h_loc_4049 : AdjointInvariantProjector.card ≤ (2 * h_loc_6343.card) * (AdjointInvariantProjector.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨adjoint_relation_of_local_coordinates, adj_101, rfl⟩ := ht
    have hsub : AdjointInvariantProjector.filter (fun T => val w T = val w adjoint_relation_of_local_coordinates) ⊆
        BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := h_loc_13319 T hT.1
      have h_le_1485 := hT.1
      rw [h_arg_10431, Finset.mem_filter] at h_le_1485
      rw [Finset.mem_filter]
      exact ⟨h_le_1485.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases h_mem_1581 adjoint_relation_of_local_coordinates adj_101 with h | h <;> omega
  have hdvd : ∀ t ∈ AdjointInvariantProjector.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (h_loc_6343.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨adjoint_relation_of_local_coordinates, adj_101, rfl⟩ := ht
    obtain ⟨h0, hl', heq, h_lt_1099⟩ := h_loc_13319 adjoint_relation_of_local_coordinates adj_101
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := sum_valuation_le_eq_sum_pred_add (w := w) BoundedProjectionData (val w adjoint_relation_of_local_coordinates)
      have d1 := projected_roots_condition K0 e hK BoundedProjectionData h_loc_10576 (val w adjoint_relation_of_local_coordinates)
      have d2 := projected_roots_condition K0 e hK BoundedProjectionData h_loc_10576 (val w adjoint_relation_of_local_coordinates - 1)
      have d3 : (e : ℤ) ∣
          ((BoundedProjectionData.filter (fun T => w (definable_exists_of_reindexing T) = ((val w adjoint_relation_of_local_coordinates : ℤ) : WithTop ℤ))).card : ℤ) * val w adjoint_relation_of_local_coordinates := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases h_mem_1581 adjoint_relation_of_local_coordinates adj_101 with h | h
      · rw [h] at d3
        have : 2 * (h_loc_6343.card : ℤ) * val w adjoint_relation_of_local_coordinates = 2 * ((h_loc_6343.card : ℤ) * val w adjoint_relation_of_local_coordinates) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have h_loc_9611 := card_mul_le_of_dvd_levels (AdjointInvariantProjector.image (val w)) (h_loc_6343.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast h_lt_1123) (by exact_mod_cast h_lt_18) (by exact_mod_cast h_lt_1295) h_loc_16974 hdvd
  refine ⟨uniformized_torsion_subgroup hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [paired_compatibility_data])
    · rw [x_coord_marked_point, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (AdjointInvariantProjector.card : ℤ) ≤ 2 * (h_loc_6343.card : ℤ) * (AdjointInvariantProjector.image (val w)).card := by
      exact_mod_cast h_loc_4049
    have hc' : ((valuation_pow_degree_le_of_total_degree_le l C : ℕ) : ℤ) ≤ Z.card + AdjointInvariantProjector.card + finite_place_sum.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ h_loc_6343.card := by exact_mod_cast int_109
    have h_le_7456 : (finite_place_sum.card : ℤ) ≤ h_loc_6343.card := by exact_mod_cast hH
    have h_loc_13710 := period_shift_bound _ _ _ _ _ _ _ _ hc' hZ' h_le_7456 hM' h_loc_9611 (Nat.cast_nonneg e)
      (Nat.cast_nonneg h_loc_6343.card)
    exact_mod_cast h_loc_13710

end Final

end residue_matrix_condition_6.C.IntegralAdjunction

namespace residue_matrix_condition_6.C

theorem curve_point_bound_1 : residue_matrix_condition_6.C.curve_point_bound_3 := IntegralAdjunction.curve_point_bound_of_matrix_identity valuation_group_criterion

end residue_matrix_condition_6.C
