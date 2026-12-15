import P.Kappa28_M29243
import P.AuxiliaryMatrixPolynomialEntry_M86761
import P.SetLintegralLeMulOfSubset_M45407
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open PrimeSumEstimates E.finite_set_log_bound

section valuation_extension_condition_2
variable {x y a b : ℕ}
private theorem set_lintegral_le_mul_of_subset (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem exists_uniform_power_bound (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem lifted_filtration_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem lintegral_le_of_exceptional_set (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := lifted_filtration_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow_succ (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  lintegral_le_of_exceptional_set h (b := 0) le_rfl (Nat.zero_le a)
private theorem log_sum_le_weighted_fibre_sum (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  lintegral_le_of_exceptional_set (lifted_filtration_mono h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end valuation_extension_condition_2

private theorem self_le_prime_power_window (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def weighted_family_absolute_value_bound (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (kappa9_1 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def finite_cardinality_bound (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def affine_chart_of_stalk_condition (N q d t u : ℕ) : ℕ := 1024 * (weighted_family_absolute_value_bound N q d t u * (d + 1)) * finite_cardinality_bound N q

def chart_packing_degree_budget (N q d t u : ℕ) : ℕ := 2 ^ 86 * (affine_chart_of_stalk_condition N q d t u ^ 7 * (packing_count N q t + 1) ^ 3)

structure projective_point_field_condition (N q d t u z : ℕ) : Prop where
  fil_101 : 64 ≤ z
  le_packing_count_add_one : N ≤ packing_count N q t + 1
  period_index_le_exp : N ≤ 2 ^ z
  conjugate_diagonal_quadratic_le : q ≤ 2 ^ z
  degree_le_card_standard_monomials : d + 1 ≤ 2 ^ z
  le_of_maximal_lie_bound : t ≤ 2 ^ z
  factor_pos_and_le : u ≤ 2 ^ z
  l_le : kappa9_1 N q t ≤ 2 ^ z
  valuation_map_le_one_of_mem : kappa8_1 N q ≤ 2 ^ z
  r_le : lie_representation_prod N q t ≤ 2 ^ (2 * z)
  order : packing_count N q t + 1 ≤ 2 ^ (2 * z)
  types : packing_scale N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem packing_count_add_one (hN : 1 ≤ N) : packing_count N q t + 1 = packing_poly_bound N t ^ 2 * (2 * kappa6_1 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold packing_poly_bound; positivity) (by unfold kappa6_1; omega))

theorem auxiliary_point_field_bound (hN : 1 ≤ N) : projective_point_field_condition N q d t u (weighted_family_absolute_value_bound N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : kappa6_1 N q + 4 ≤ kappa8_1 N q := by unfold kappa8_1; omega
  have hX : packing_poly_bound N t ≤ kappa9_1 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ packing_poly_bound N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ packing_poly_bound N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * kappa8_1 N q ≤ kappa9_1 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (kappa9_1 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (packing_count_add_one (q := q) (t := t) hN).trans_le
    (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (hX.trans hl) 2) ((show 2 * kappa6_1 N q ≤ _ by omega).trans hl))
  have hr : lie_representation_prod N q t ≤ packing_poly_bound N t * (packing_count N q t + 1) := by
    rw [lie_representation_prod, packing_poly_bound, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ kappa9_1 N q t by omega).trans hl
  unfold weighted_family_absolute_value_bound
  refine ⟨by omega, ?_, lifted_filtration_mono hN' (by omega), lifted_filtration_mono hq (by omega), lifted_filtration_mono (log _) (by omega),
    lifted_filtration_mono ((show t ≤ _ by omega).trans hl) (by omega),
        lifted_filtration_mono (Nat.le_of_succ_le (log (u + 1))) (by omega),
    lifted_filtration_mono hl (by omega), lifted_filtration_mono ((show kappa8_1 N q ≤ _ by omega).trans hl) (by omega),
    lifted_filtration_mono (hr.trans (set_lintegral_le_mul_of_subset (hX.trans hl) hm)) (by omega), lifted_filtration_mono hm (by omega),
        lifted_filtration_mono (set_lintegral_le_mul_of_subset hq hN') (by omega)⟩
  rw [packing_count_add_one hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold kappa6_1; omega))

theorem recursive_growth_bound_le_geometric {V : ℕ} (hV : packing_polynomial_dimension_bound N q d t + 2 + model_complexity_bound N q d t u ≤ V) :
    ∀ j, recursive_packing_growth_bound N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [recursive_packing_growth_bound]
  | 1 => by
    have := Nat.mul_le_mul_left d (show packing_polynomial_dimension_bound N q d t ≤ V by omega)
    rw [recursive_packing_growth_bound]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (recursive_growth_bound_le_geometric hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (recursive_packing_growth_bound N q d t u (j + 1) + packing_polynomial_dimension_bound N q d t) + 2 +
        model_complexity_bound N q d t u ≤
      4 * (recursive_packing_growth_bound N q d t u (j + 1) + V) by omega)
    rw [recursive_packing_growth_bound, pow_succ', mul_assoc]
    nlinarith

theorem projective_point_field_condition.large_degree_power_bounds (h : projective_point_field_condition N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    self_pairing_eq_one_of_not_isomorphic N q d t u ≤ 2 ^ (2 ^ 9 * (P * (packing_count N q t + 1))) ∧ kappa28_1 N q d t u ≤
        2 ^ (P * (packing_count N q t + 1)) := by
  obtain ⟨hz, h_loc_4948, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : kappa11_1 N q d t ≤ 2 ^ (6 * z) := lifted_filtration_mono
    (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hd) (exists_uniform_power_bound hN 2)) (log_sum_le_weighted_fibre_sum hl hs)) (self_le_prime_power_window 1))
        (by omega)
  have hT : packing_degree_bound_1 N q d t ≤ 2 ^ (13 * z) := lifted_filtration_mono
    (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) hm) (self_le_prime_power_window 4))
        (log_sum_le_weighted_fibre_sum hm (self_le_prime_power_window 1))) (log_sum_le_weighted_fibre_sum hr
    (self_le_prime_power_window 1))) (set_lintegral_le_mul_of_subset (self_le_prime_power_window 8) ha)) (self_le_prime_power_window 5)) (by omega)
  have he : lie_derivation_defects N q d t ≤ 2 ^ (7 * z) := lifted_filtration_mono
    (set_lintegral_le_mul_of_subset hd (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum hm (self_le_prime_power_window 1)) hN) (log_sum_le_weighted_fibre_sum hl hs)) (self_le_prime_power_window 1)))
        (by omega)
  have hg : pairing_count N q t ≤ 2 ^ (4 * z) := lifted_filtration_mono
    (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset hl hN) hr) (by omega)
  generalize hn : packing_count N q t + 1 = n at h_loc_4948 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := lifted_filtration_mono ((Nat.factorial_le_pow N).trans (exists_uniform_power_bound hN N))
        (Nat.mul_le_mul_left z h_loc_4948)
    exact lifted_filtration_mono
      (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hg hr) (set_lintegral_le_mul_of_subset he hd)) hd) (self_le_prime_power_window 4))
          (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum
      (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 8) (log_sum_le_weighted_fibre_sum hN (self_le_prime_power_window 1))) (log_sum_le_weighted_fibre_sum he (self_le_prime_power_window 1)))
          (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum
      (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (self_le_prime_power_window 16) (exists_uniform_power_bound (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 1)) 2))
          (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 1))
      (exists_uniform_power_bound hN 2))) (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 1)) hN)) (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hN)) hd)
          (self_le_prime_power_window 3))) (log_sum_le_weighted_fibre_sum
      (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 16) (exists_uniform_power_bound (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 1)) 2))
          (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum
      (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (self_le_prime_power_window 2) (set_lintegral_le_mul_of_subset hy hd)) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 2)) hg) hy))
          (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset
      hg hy) hd)) hy) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset hr hy) hd)) (set_lintegral_le_mul_of_subset hr hd))) hN) (self_le_prime_power_window 1)))
          (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hw)
      (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 64) (exists_uniform_power_bound (log_sum_le_weighted_fibre_sum hd (self_le_prime_power_window 1)) 3))
          (log_sum_le_weighted_fibre_sum hu (self_le_prime_power_window 1))) hN)))
      (self_le_prime_power_window 1))) (by omega)
  have hD : polynomial_family_index_bound N q d t ≤ 2 ^ (17 * z) := lifted_filtration_mono
    (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset hN (log_sum_le_weighted_fibre_sum hl hs)) hT) (by omega)
  have hw : (polynomial_family_index_bound N q d t + 2 * packing_count N q t + 4) ^ (4 * packing_count N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    lifted_filtration_mono (exists_uniform_power_bound (lifted_filtration_mono (b := 20 * z) (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hD (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hm)) (self_le_prime_power_window 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : packing_polynomial_dimension_bound N q d t ≤ 2 ^ (100 * (z * n)) := lifted_filtration_mono
    (log_sum_le_weighted_fibre_sum hw (set_lintegral_le_mul_of_subset (log_sum_le_weighted_fibre_sum hm (self_le_prime_power_window 1)) hD)) (by omega)
  have hc : model_complexity_bound N q d t u ≤ 2 ^ (150 * (z * n)) := lifted_filtration_mono
    (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset hd hN) (log_sum_le_weighted_fibre_sum hu (self_le_prime_power_window 1)))
        (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hT) (log_sum_le_weighted_fibre_sum
    (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) ha) he) (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) ha))) hT)
        (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hκ) hN))) (by
    omega)
  have hE : recursive_packing_growth_bound N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact lifted_filtration_mono (((Nat.le_add_right _ _).trans (recursive_growth_bound_le_geometric le_rfl (d + 1))).trans (set_lintegral_le_mul_of_subset (exists_uniform_power_bound
      (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hκ (self_le_prime_power_window 2)) hc))) (by omega)
  have hle_121 := (recursive_growth_bound_monotone N q d t u (Nat.le_succ d)).trans hE
  have hG : pairing_polynomial_bound N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := lifted_filtration_mono
    (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) (log_sum_le_weighted_fibre_sum hle_121 hκ)) (self_le_prime_power_window 2)) hc) (by omega)
  replace hw : initial_kappa_bound N q d t ≤ 2 ^ (30 * z) := lifted_filtration_mono
    (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) ha) he) (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) ha))
        (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset hg
    hy) (log_sum_le_weighted_fibre_sum (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 8) hd) hN) (self_le_prime_power_window 8)))) (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) hN))
        (self_le_prime_power_window 4)) (by omega)
  exact lifted_filtration_mono
    (exists_uniform_power_bound (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum
        (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum
    (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (self_le_prime_power_window 10)) 8) (by omega)

theorem scaled_polynomial_bound_le_chart : 1024 * (weighted_family_absolute_value_bound N q d t u * (d + 1)) ≤ affine_chart_of_stalk_condition N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem elliptic_relation_descent (hN : 1 ≤ N) : Fintype.card (auxiliary_variable_index_1 N q d) * d ≤ 2 ^ 15 * affine_chart_of_stalk_condition N q d t u ^ 3 := by
  have e : Fintype.card (auxiliary_variable_index_1 N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ finite_cardinality_bound N q ^ 3 :=
    (lifted_filtration_mono (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * finite_cardinality_bound N q ≤ affine_chart_of_stalk_condition N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold weighted_family_absolute_value_bound; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * finite_cardinality_bound N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * finite_cardinality_bound N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem packing_count_estimate (hN : 1 ≤ N) : weighted_family_absolute_value_bound N q d t u * 1024 ≤ affine_chart_of_stalk_condition N q d t u * (packing_count N q t + 1) ∧
    affine_chart_of_stalk_condition N q d t u * (packing_count N q t + 1) ≤ affine_chart_of_stalk_condition N q d t u ^ 7 * (packing_count N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      scaled_polynomial_bound_le_chart).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem packing_bound_le_pow_two (hN : 1 ≤ N) : (prime_residue_bound_of_binary_bound log_count_bound (Fintype.card (auxiliary_variable_index_1 N q d) * d) (d + 1)
    (packing_count N q t + 1)
    (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (5 * self_pairing_eq_one_of_not_isomorphic N q d t u ^ 2)) +
        1) * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (5 * self_pairing_eq_one_of_not_isomorphic N q d t u ^ 2) ≤
            2 ^ chart_packing_degree_budget N q d t u := by
  have h := auxiliary_point_field_bound (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.fil_101
  have hP := scaled_polynomial_bound_le_chart (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : weighted_family_absolute_value_bound N q d t u ≤ weighted_family_absolute_value_bound N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ weighted_family_absolute_value_bound N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := packing_count_estimate (q := q) (d := d) (t := t) (u := u) hN
  have hk := lifted_filtration_mono (b := 2 ^ 17 * (affine_chart_of_stalk_condition N q d t u * (packing_count N q t + 1)))
    (pairing_degree_le_pow (by omega) (set_lintegral_le_mul_of_subset (show 5 ≤ 2 ^ 3 by norm_num) (exists_uniform_power_bound (h.large_degree_power_bounds hP).1 2))) (by omega)
  have hB := prime_residue_count_bound (s := d + 1) (by omega) (by omega) (elliptic_relation_descent hN) (Nat.succ_pos _)
    (lifted_filtration_mono (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine lifted_filtration_mono (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hB) hk) ?_
  rw [chart_packing_degree_budget, mul_assoc (_ ^ 7), ← pow_succ]
  generalize affine_chart_of_stalk_condition N q d t u ^ 7 * (packing_count N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem finite_model_size_le {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    chart_packing_degree_budget N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := exists_uniform_power_bound (self_le_prime_power_window R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : kappa6_1 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_two_pow_succ hR)) hN)
    unfold kappa6_1
    omega
  have hρ := self_le_prime_power_window (n + R + 1)
  have hb' := hb.trans (exists_uniform_power_bound hρ 2)
  have ht' := ht.trans (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 4) hρ) (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (self_le_prime_power_window n) 2) ht₀))
  have hl := log (x := kappa9_1 N (R ^ n) t') (set_lintegral_le_mul_of_subset
      (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 16 ≤ 2 ^ 4 by norm_num) hN) (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hb'
    (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) (log_sum_le_weighted_fibre_sum (log_sum_le_weighted_fibre_sum hN (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hb') hN)) hb'))) (self_le_prime_power_window 4))) ht')
  have hu' := log (succ_le_two_pow_succ (hu.trans (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset
      (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (self_le_prime_power_window 2) hR) (exists_uniform_power_bound (self_le_prime_power_window n) 2)) hρ) ht₀)))
  have hY : finite_cardinality_bound N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := lifted_filtration_mono (exists_uniform_power_bound le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (succ_le_two_pow_succ hR)
  have hd' := log hd
  have h_loc_9012 : n ≤ n + R + 1 := by omega
  rw [chart_packing_degree_budget, affine_chart_of_stalk_condition, weighted_family_absolute_value_bound, packing_count_add_one h₁, packing_poly_bound]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : finite_cardinality_bound N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (finite_cardinality_bound _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
