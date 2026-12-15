import P.PrimeResidueBoundAddTwoLe_M79380
import P.Kappa41_M86231
import P.ComputablePolynomialPartPow_M48687
import P.FormHeightNonneg_M52458

namespace w_arith.Roth_1.Subspace_1
open w_arith.E

def five_parameter_combinatorial_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30_1 (kappa29_1 (kappa31_1 ArithmeticGrowth.recursive_complexity_bound blockSize_1) kappa28_1)

theorem fueter_polya_bound_specification : fueter_polya_bound_spec five_parameter_combinatorial_bound :=
  fueter_polya_bound_of_independence ArithmeticGrowth.recursive_complexity_bound_spec block_size_spec finite_arithmetic_polynomial_result fueter_polya_condition_holds_2 matrix_entry_polynomial_total_degree_le
    multivariate_height_condition_holds fueter_polya_independence_bound prime_matrix_condition_37 height_one_independence

theorem linear_independence_bound_spec_for_kappa :
    linear_independence_bound_spec
      (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1) :=
  fueter_polya_bound_of_estimates fueter_polya_bound_specification arithmetic_matrix_condition_holds_2 integral_matrix_property absolute_height_condition_holds_4 finite_set_bound_at_kappa
    packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate
    kappa_integrality arithmetic_matrix_condition_holds

theorem abc_bound_extension_degree_budget :
    abc_bound_condition_2 (extension_degree_budget (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1)) degree_complexity_bound) :=
  abc_bound_of_linear_independence_bound linear_independence_bound_spec_for_kappa

theorem polynomial_bound_mono_12 {n e d A A' : ℕ} (h : abc_parameter_condition n e d A) (hA : A ≤ A') : abc_parameter_condition n e d A' := by
  intro K _ _ hK α P hα hP k hk eva_108
  refine (h K hK α P hα hP k hk eva_108).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := form_height_nonneg_1 α
  have h₂ : 0 ≤ ∑ i, formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => form_height_nonneg_1 _
  have h₃ := log_abs_number_field_discr_nonneg_1 (K := K)
  simp only [abc_polynomial_bound]
  linarith

def exponent_count (n e d : ℕ) : ℕ := 2 ^ 2 ^ AbcStatement_1.tower_1 4 (n + e + d + 440)

namespace ExplicitConstantsForm_1
open finite_set_log_bound

variable {y n N q d t s u : ℕ}

theorem sq_le_two_pow (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem filtered_model_lift_of_le_pow_1 {h a : ℕ} (ha : a ≤ 2 ^ y) : rooted_direction_relation h y 0 a := filtered_model_lift_of_le_pow ha

theorem filtered_model_lift_zero_1 {h a : ℕ} (ha : a ≤ y) : rooted_direction_relation h y 0 a :=
  filtered_model_lift_of_le_pow_1 (ha.trans Nat.lt_two_pow_self.le)

theorem filtered_model_lift_pow {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : rooted_direction_relation h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ AbcStatement_1.tower_1 h y :=
        Nat.pow_le_pow_right two_pos ((sq_le_two_pow hy).trans (Nat.pow_le_pow_right two_pos (self_le_tower h y)))

theorem card_pow_le_rank_bound (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem four_pow_half_sub_one_le (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (card_pow_le_rank_bound m))

theorem filtered_lift_kappa_six (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) : rooted_direction_relation 0 y 10 (kappa6_1 N q) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.hei_100 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem filtered_lift_initial_kappa (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) : rooted_direction_relation 0 y 20 (kappa7_1 N q) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have hb := filtered_lift_kappa_six hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem filtered_lift_pair (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) : rooted_direction_relation 0 y 30 (kappa8_1 N q) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact (((filtered_lift_kappa_six hy hN hq).add ((c 2).mul (filtered_lift_initial_kappa hy hN hq))).add (c 4)).mono (by decide)

theorem filtered_lift_joint_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (ht : rooted_direction_relation 0 y 0 t) :
    rooted_direction_relation 0 y 40 (kappa9_1 N q t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact ((((c 16).mul hN).mul (filtered_lift_pair hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem filtered_lift_basic_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 0 y 15 (kappa5_1 N t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem filtered_lift_triple (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (ht : rooted_direction_relation 0 y 0 t) :
    rooted_direction_relation 1 y 50 (kappa10_1 N q t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact (((c 2).mul ((((filtered_lift_joint_bound hy hN hq ht).add (c 3)).add (filtered_lift_kappa_six hy hN hq)).add (c 1))).exp.hei_100
    (four_pow_half_sub_one_le _)).mono (by decide)

theorem filtered_lift_degree (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 0 y 50 (kappa11_1 N q d t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((filtered_lift_joint_bound hy hN hq ht).add (filtered_lift_pair hy hN hq))).add
    (c 1)).mono (by decide)

theorem filtered_lift_kappa_twelve (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 1 y 70 (kappa12_1 N q d t) := by
  have c := @nat_bound_of_large_parameter 1 y hy
  have hm := filtered_lift_triple hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((filtered_lift_basic_bound hy hN ht).up.add (c 1))).add
    ((c 8).mul (filtered_lift_degree hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem filtered_lift_linear_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 1 y 70 (kappa13_1 N q d t) := by
  have c := @nat_bound_of_large_parameter 1 y hy
  exact (hd.up.mul (((((filtered_lift_triple hy hN hq ht).add (c 1)).mul hN.up).mul
    ((filtered_lift_joint_bound hy hN hq ht).add (filtered_lift_pair hy hN hq)).up).add (c 1))).mono (by decide)

theorem filtered_lift_auxiliary_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 1 y 80 (kappa14_1 N q d t) :=
  ((hN.mul ((filtered_lift_joint_bound hy hN hq ht).add (filtered_lift_pair hy hN hq))).up.mul (filtered_lift_kappa_twelve hy hN hq hd ht)).mono
    (by decide)

theorem filtered_lift_kappa_fifteen (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (ht : rooted_direction_relation 0 y 0 t) :
    rooted_direction_relation 0 y 50 (kappa15_1 N q t) :=
  (((filtered_lift_joint_bound hy hN hq ht).mul hN).mul (filtered_lift_basic_bound hy hN ht)).mono (by decide)

theorem filtered_lift_cubic_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 3 y 90 (kappa16_1 N q d t) := by
  have c := @nat_bound_of_large_parameter 1 y hy
  have hm := filtered_lift_triple hy hN hq ht
  have hds := filtered_lift_auxiliary_bound hy hN hq hd ht
  have four : rooted_direction_relation 2 y 52 (4 ^ kappa10_1 N q t) := (((c 2).mul hm).exp.hei_100 (card_pow_le_rank_bound _)).mono (by decide)
  have base : rooted_direction_relation 3 y 84 (2 * kappa14_1 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.compare_scaled_points four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem filtered_lift_kappa_seventeen (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) : rooted_direction_relation 3 y 100 (kappa17_1 N q d t u) := by
  have c := @nat_bound_of_large_parameter 3 y hy
  have a3 := (filtered_lift_degree hy hN hq hd ht).up.up.up
  have AdjointGeneratingTriple := (filtered_lift_kappa_twelve hy hN hq hd ht).up.up
  have spe_100 := (filtered_lift_linear_bound hy hN hq hd ht).up.up
  have integral_block_form := hN.up.up.up
  have x := ((((c 2).mul AdjointGeneratingTriple).mul ((((c 2).mul a3).mul spe_100).add ((c 2).mul a3))).add AdjointGeneratingTriple).add
    (((c 2).mul (filtered_lift_cubic_bound hy hN hq hd ht)).mul integral_block_form)
  exact (((hd.up.up.up.mul integral_block_form).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def auxiliary_dimension_bound (N q d t u : ℕ) : ℕ := d * kappa16_1 N q d t + kappa16_1 N q d t + kappa17_1 N q d t u + 2

theorem packing_bound_succ_add_le (N q d t u j : ℕ) :
    recursive_packing_bound N q d t u (j + 1) + auxiliary_dimension_bound N q d t u ≤ (5 * d + 5) * (recursive_packing_bound N q d t u j + auxiliary_dimension_bound N q d t u) := by
  have hk : kappa16_1 N q d t + 2 + kappa17_1 N q d t u ≤ auxiliary_dimension_bound N q d t u := by unfold auxiliary_dimension_bound; omega
  have hk' : d * kappa16_1 N q d t ≤ auxiliary_dimension_bound N q d t u := by unfold auxiliary_dimension_bound; omega
  cases j with
  | zero =>
    show d * kappa16_1 N q d t + auxiliary_dimension_bound N q d t u ≤ (5 * d + 5) * (0 + auxiliary_dimension_bound N q d t u)
    nlinarith
  | succ j =>
    show recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t +
        (d - 1) * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u) + auxiliary_dimension_bound N q d t u ≤
      (5 * d + 5) * (recursive_packing_bound N q d t u (j + 1) + auxiliary_dimension_bound N q d t u)
    have h₁ : (d - 1) * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u) ≤
        d * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : kappa16_1 N q d t ≤ auxiliary_dimension_bound N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem packing_bound_add_le_geometric (N q d t u j : ℕ) :
    recursive_packing_bound N q d t u j + auxiliary_dimension_bound N q d t u ≤ (5 * d + 5) ^ j * auxiliary_dimension_bound N q d t u := by
  induction j with
  | zero => simp [recursive_packing_bound]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (packing_bound_succ_add_le N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem packing_bound_le_geometric (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    recursive_packing_bound N q d t u j ≤ (5 * d + 5) ^ (d + 1) * auxiliary_dimension_bound N q d t u :=
  (Nat.le_add_right _ _).trans ((packing_bound_add_le_geometric N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem filtered_lift_recursive_packing (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : rooted_direction_relation 3 y 120 (recursive_packing_bound N q d t u j) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have hk := filtered_lift_cubic_bound hy hN hq hd ht
  have hS : rooted_direction_relation 3 y 110 (auxiliary_dimension_bound N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (filtered_lift_kappa_seventeen hy hN hq hd ht hu)).add (nat_bound_of_large_parameter (h := 3) hy 2)).mono
      (by decide)
  have hP : rooted_direction_relation 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.compare_scaled_points (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).hei_100 (packing_bound_le_geometric N q d t u hj)).mono (by decide)

theorem filtered_lift_recursive_kappa (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) : rooted_direction_relation 3 y 130 (kappa19_1 N q d t u (d + 1)) := by
  have c := @nat_bound_of_large_parameter 3 y hy
  exact ((((c 4).mul ((filtered_lift_recursive_packing hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (filtered_lift_cubic_bound hy hN hq hd ht))).add (c 2)).add (filtered_lift_kappa_seventeen hy hN hq hd ht hu)).mono (by decide)

theorem filtered_lift_kappa_twenty (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (ht : rooted_direction_relation 0 y 0 t) :
    rooted_direction_relation 1 y 25 (kappa20_1 N q t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  exact (hq.up.mul (((filtered_lift_basic_bound hy hN ht).add (c 1)).up.compare_scaled_points hN)).mono (by decide)

theorem filtered_lift_four_parameters (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) : rooted_direction_relation 1 y 90 (kappa21_1 N q d t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have a1 := (filtered_lift_degree hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (filtered_lift_linear_bound hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((filtered_lift_kappa_fifteen hy hN hq ht).up.mul (filtered_lift_kappa_twenty hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem filtered_lift_cubic_stage (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) : rooted_direction_relation 3 y 150 (kappa22_1 N q d t u) := by
  have c := @nat_bound_of_large_parameter 3 y hy
  have hm := (filtered_lift_triple hy hN hq ht).up.up
  have hr := (filtered_lift_basic_bound hy hN ht).up.up.up
  have ha := (filtered_lift_degree hy hN hq hd ht).up.up.up
  have hT := (filtered_lift_kappa_twelve hy hN hq hd ht).up.up
  have he := (filtered_lift_linear_bound hy hN hq hd ht).up.up
  have hg := (filtered_lift_kappa_fifteen hy hN hq ht).up.up.up
  have hds := (filtered_lift_auxiliary_bound hy hN hq hd ht).up.up
  have hw := (filtered_lift_four_parameters hy hN hq hd ht).up.up
  have hn := (filtered_lift_kappa_twenty hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (filtered_lift_cubic_bound hy hN hq hd ht)).add
    (filtered_lift_kappa_seventeen hy hN hq hd ht hu)).add (filtered_lift_recursive_packing hy hN hq hd ht hu le_rfl)).add
    (filtered_lift_recursive_kappa hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem filtered_lift_five_parameters (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) : rooted_direction_relation 1 y 90 (kappa28_1 N q d t u) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have he := filtered_lift_linear_bound hy hN hq hd ht
  have hg := (filtered_lift_kappa_fifteen hy hN hq ht).up
  have hr := (filtered_lift_basic_bound hy hN ht).up
  have hn := filtered_lift_kappa_twenty hy hN hq ht
  have hW : rooted_direction_relation 0 y 20 (kappa24_1 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : rooted_direction_relation 1 y 80 (kappa25_1 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : rooted_direction_relation 1 y 80 (kappa26_1 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : rooted_direction_relation 1 y 20 (kappa27_1 N q d t u) :=
    (((c1 2).mul ((hN.up.compare_scaled_points hN).hei_100 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem filtered_lift_fueter_polya_bound (hy : 20 ≤ y) (hN : rooted_direction_relation 0 y 0 N) (hq : rooted_direction_relation 0 y 0 q) (hd : rooted_direction_relation 0 y 0 d)
    (ht : rooted_direction_relation 0 y 0 t) (hu : rooted_direction_relation 0 y 0 u) : rooted_direction_relation 4 y 340 (five_parameter_combinatorial_bound N q d t u) := by
  have integer_ring_criterion_of_saturation := @nat_bound_of_large_parameter 4 y hy
  have hk : rooted_direction_relation 3 y 160 (5 * kappa22_1 N q d t u ^ 2) :=
    ((nat_bound_of_large_parameter (h := 3) hy 5).mul ((filtered_lift_cubic_stage hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : rooted_direction_relation 3 y 190 (blockSize_1 (5 * kappa22_1 N q d t u ^ 2)) := (filtered_model_lift_block (by omega) hk.prime_condition_change_point).filtered_model_lift_add.mono (by decide)
  have hB : rooted_direction_relation 4 y 320 (ArithmeticGrowth.recursive_complexity_bound (blockSize_1 (5 * kappa22_1 N q d t u ^ 2))) :=
    (ArithmeticGrowth.filtered_lift_recursive_complexity (by omega) hs.prime_condition_change_point).filtered_model_lift_add.mono (by decide)
  exact ((((((hB.add (integer_ring_criterion_of_saturation 1)).mul (hs.up.add (integer_ring_criterion_of_saturation 1))).add (integer_ring_criterion_of_saturation 1)).mul
    ((filtered_lift_five_parameters hy hN hq hd ht hu).up.up.up.add (integer_ring_criterion_of_saturation 1))).add (hu.up.up.up.up.add (integer_ring_criterion_of_saturation 1))).add
    (((integer_ring_criterion_of_saturation 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem filtered_lift_composite_bound (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : rooted_direction_relation 0 y 10 s) (hu : rooted_direction_relation 0 y 20 u) :
    rooted_direction_relation 4 y 370 (kappa37_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) n (n + 1) d s u) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have integer_ring_criterion_of_saturation := @nat_bound_of_large_parameter 4 y hy
  have form_nonneg_of_mem : rooted_direction_relation 0 y 0 n := filtered_model_lift_zero_1 hn
  have has_matrix_derivative_at_ratio : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 hd
  have hR : rooted_direction_relation 0 y 0 ((n + 1) ^ n) := filtered_model_lift_pow (by omega) (by omega) hn
  have hnR : rooted_direction_relation 0 y 10 (n + (n + 1) + 1) := ((form_nonneg_of_mem.add (form_nonneg_of_mem.add (c 1))).add (c 1)).mono (by decide)
  have polynomial_criterion_of_level_bounds : rooted_direction_relation 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).hei_100 (Nat.sub_le _ _)).mono (by decide)
  have h_le_1613 := fun k =>
    (filtered_lift_fueter_polya_bound (y := y + 20) (by omega)
      ((filtered_model_lift_of_le_pow_1 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        rooted_direction_relation 0 y 0 (n.choose k)).mono (by decide)).prime_condition_change_point
      (hR.mono (by decide)).prime_condition_change_point (has_matrix_derivative_at_ratio.mono (by decide)).prime_condition_change_point polynomial_criterion_of_level_bounds.prime_condition_change_point hu.prime_condition_change_point).filtered_model_lift_add
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => five_parameter_combinatorial_bound (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => h_le_1613 k
  have h_mem_1889 : rooted_direction_relation 4 y 362 (∑ k ∈ Finset.range n,
      five_parameter_combinatorial_bound (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((filtered_model_lift_zero_1 hn : rooted_direction_relation 4 y 0 n).mul (le_rfl : rooted_direction_relation 4 y (20 + 340) _)).hei_100
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have matrix_geometry_identity : rooted_direction_relation 0 y 12 (kappa34_1 n (n + 1) d) :=
    ((c 6).mul ((((form_nonneg_of_mem.add (c 1)).pow 2).mul ((has_matrix_derivative_at_ratio.add (c 1)).pow 2)).mul ((hR.add has_matrix_derivative_at_ratio).add (c 2)))).mono
      (by decide)
  have hCe : rooted_direction_relation 0 y 10 (kappa33_1 kappa32_1 n (n + 1) d) :=
    ((((filtered_model_lift_pow (by omega) (by omega) hn : rooted_direction_relation 0 y 0 (2 ^ n)).mul form_nonneg_of_mem).add (form_nonneg_of_mem.pow 2)).add
      (form_nonneg_of_mem.mul (((c 2).mul has_matrix_derivative_at_ratio).mul (has_matrix_derivative_at_ratio.add (c 1))))).mono (by decide)
  have h_le_5527 : rooted_direction_relation 0 y 0 n.factorial :=
    (filtered_model_lift_pow (by omega) (by omega) hn : rooted_direction_relation 0 y 0 (n ^ n)).hei_100 (Nat.factorial_le_pow n)
  have hsq := ((form_nonneg_of_mem.add (form_nonneg_of_mem.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((matrix_geometry_identity.add hCe).add (c 1)).mul hsq).mul (has_matrix_derivative_at_ratio.add (c 1))).mul (h_le_5527.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((integer_ring_criterion_of_saturation 1).add h_mem_1889)).mono (by decide)

theorem filtered_lift_combined_bound (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : rooted_direction_relation 0 y 0 t) :
    rooted_direction_relation 4 y 380
      (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1 n d t) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have integer_ring_criterion_of_saturation := @nat_bound_of_large_parameter 4 y hy
  have form_nonneg_of_mem : rooted_direction_relation 0 y 0 n := filtered_model_lift_zero_1 hn
  have has_matrix_derivative_at_ratio : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 hd
  have hR : rooted_direction_relation 0 y 0 ((n + 1) ^ n) := filtered_model_lift_pow (by omega) (by omega) hn
  have hnR : rooted_direction_relation 0 y 10 (n + (n + 1) + 1) := ((form_nonneg_of_mem.add (form_nonneg_of_mem.add (c 1))).add (c 1)).mono (by decide)
  have hs : rooted_direction_relation 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((form_nonneg_of_mem.pow 2).mul (ht.add (c 1))).hei_100 (Nat.sub_le _ _)).mono (by decide)
  have hu : rooted_direction_relation 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (form_nonneg_of_mem.pow 2)).mul hnR).mul (ht.add (c 1))).hei_100 (Nat.sub_le _ _)).mono (by decide)
  have matrix_geometry_identity : rooted_direction_relation 0 y 12 (kappa34_1 n (n + 1) d) :=
    ((c 6).mul ((((form_nonneg_of_mem.add (c 1)).pow 2).mul ((has_matrix_derivative_at_ratio.add (c 1)).pow 2)).mul ((hR.add has_matrix_derivative_at_ratio).add (c 2)))).mono
      (by decide)
  have h_loc_21658 : rooted_direction_relation 0 y 20 (kappa35_1 kappa34_1 n (n + 1) d) :=
    ((form_nonneg_of_mem.mul matrix_geometry_identity).add ((((c 16).mul (hR.add (c 1))).mul (filtered_model_lift_pow (by omega) (by omega) hn :
      rooted_direction_relation 0 y 0 (2 ^ n))).mul ((form_nonneg_of_mem.add (c 1)).pow 3))).mono (by decide)
  have hB : rooted_direction_relation 0 y 40 ((kappa34_1 n (n + 1) d + kappa35_1 kappa34_1 n (n + 1) d + kappa36_1 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((matrix_geometry_identity.add h_loc_21658).add ((c 2).mul has_matrix_derivative_at_ratio |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (has_matrix_derivative_at_ratio.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := filtered_lift_composite_bound hy hn hd hs hu
  exact ((((((c 8).mul (form_nonneg_of_mem.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (integer_ring_criterion_of_saturation 1))).add
    (((filtered_model_lift_pow (by omega) (by omega) hn : rooted_direction_relation 0 y 0 (4 ^ n)).mul form_nonneg_of_mem).mul
      ((((c 2).mul (c 0)).add form_nonneg_of_mem).add (c 1))).up.up.up.up).mono (by decide)

theorem filtered_lift_zero_parameter (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    rooted_direction_relation 4 y 400 (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1) n d 0) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have ht : rooted_direction_relation 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((filtered_model_lift_of_le_pow_1 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : rooted_direction_relation 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (filtered_lift_combined_bound (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.prime_condition_change_point).filtered_model_lift_add
  exact ((hA.add (((nat_bound_of_large_parameter (h := 4) hy 2).mul (filtered_model_lift_zero_1 hn)).mul (filtered_model_lift_zero_1 hn)))).mono
    (by decide)

theorem filtered_lift_extension_bound {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    rooted_direction_relation 4 y 420 (extension_degree_budget (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1)) degree_complexity_bound n e d) := by
  have c := @nat_bound_of_large_parameter 0 y hy
  have c1 := @nat_bound_of_large_parameter 1 y hy
  have integer_ring_criterion_of_saturation := @nat_bound_of_large_parameter 4 y hy
  have has_matrix_derivative_at_ratio : rooted_direction_relation 0 y 0 d := filtered_model_lift_zero_1 hd
  have hK : rooted_direction_relation 1 y 20 (degree_complexity_bound d) :=
    (((c1 2).mul has_matrix_derivative_at_ratio.up).mul ((has_matrix_derivative_at_ratio.up.mul ((((c 2).mul (filtered_model_lift_pow (by omega) (by omega) hd :
      rooted_direction_relation 0 y 0 (6 ^ d))).add (c 1)).up.compare_scaled_points (has_matrix_derivative_at_ratio.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : rooted_direction_relation 4 y 400 (ideal_bound (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1)
      (kappa35_1 kappa34_1) kappa36_1)) n d) := by
    unfold ideal_bound
    exact Finset.sup_le fun m hm => filtered_lift_zero_parameter hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have eight_mul_sq_le_add_three_cube : rooted_direction_relation 4 y 0 n := filtered_model_lift_zero_1 hn
  have finite_prime_condition_of_max_valuation_diff : rooted_direction_relation 4 y 0 e := filtered_model_lift_zero_1 he
  have intermediate_field_analyticity_2 := hK.up.up.up
  have p := (integer_ring_criterion_of_saturation 2).mul ((eight_mul_sq_le_add_three_cube.pow 2).add (integer_ring_criterion_of_saturation 2))
  exact ((((integer_ring_criterion_of_saturation 2).mul intermediate_field_analyticity_2).mul ((p.mul ((eight_mul_sq_le_add_three_cube.add (integer_ring_criterion_of_saturation 1)).add (eight_mul_sq_le_add_three_cube.mul finite_prime_condition_of_max_valuation_diff))).add hM)).add
    ((intermediate_field_analyticity_2.mul ((p.mul eight_mul_sq_le_add_three_cube).mul finite_prime_condition_of_max_valuation_diff)).pow 2)).mono (by decide)

theorem composite_bound_le_explicit (n e d : ℕ) :
    extension_degree_budget (kappa40_1 (kappa39_1 five_parameter_combinatorial_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1)) degree_complexity_bound n e d ≤ exponent_count n e d := by
  have key := filtered_lift_extension_bound (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold exponent_count
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end ExplicitConstantsForm_1

theorem abc_bound_exponent_count : abc_bound_condition_2 exponent_count := fun n e d =>
  polynomial_bound_mono_12 (abc_bound_extension_degree_budget n e d) (ExplicitConstantsForm_1.composite_bound_le_explicit n e d)

end w_arith.Roth_1.Subspace_1
