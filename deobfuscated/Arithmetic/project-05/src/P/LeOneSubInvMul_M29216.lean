import P.EncodingSizeBounds_M89925
import P.OneLeConstantSize_M01112

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace ConstantTuplePolynomials

theorem derivation_finset_prod_zero : derivation_finset_prod 0 = 0 := by simp [derivation_finset_prod]

theorem log_product_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    derivation_finset_prod (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_lt_297 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have exh_100 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : derivation_finset_prod (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem regular_level_log_bounds (h_loc_5274 : encoding_polynomial_degree_hypothesis) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ constantSizeC_1 k ∧ 2 / (constantSizeC_1 k : ℝ) ≤ assemble_modular_levels k / k ∧ assemble_modular_levels k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp d n k s + 2) * (k + 1)) + 2 ≤ assemble_modular_levels k / k * constantSizeC_1 k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h_loc_5274 k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ constantSizeC_1 k := by exact_mod_cast one_le_constant_size k
  have prime_measure_eq_4 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : assemble_modular_levels k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold assemble_modular_levels; ring
  have h_loc_12726 : 0 ≤ Real.log (constantSizeC_1 k : ℝ) := Real.log_nonneg hR1
  have h_loc_5194 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (constantSizeC_1 k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) h_loc_12726, mul_nonneg (by linarith : (0:ℝ) ≤ k) h_loc_5194]
  have h_loc_19667 : 24 * (k:ℝ) ^ 3 ≤ constantSizeC_1 k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem exists_polynomial_circuit_coefficients {t R J : ℝ} (blo_104 : 0 ≤ J) (ht : 1 / R ≤ t) : derivation_finset_prod 0 ≤ (t - 1 / R) * J := by
  rw [derivation_finset_prod_zero]; exact mul_nonneg (by linarith) blo_104

theorem determinant_equations_of_local_bounds {a τ t e R J : ℝ} (blo_104 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) blo_104
  linarith

theorem exists_adjoin_generator_smul_sq {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 blo_104
  nlinarith

theorem twice_le_adjusted_product {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 blo_104
  nlinarith

theorem le_sub_inv_mul_of_margin {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (h_loc_14141 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) h_loc_14141 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem le_one_sub_inv_mul {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (h_loc_14141 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_lt_205 : 0 < R := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left h_loc_16021 h_lt_205 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem dependent_of_analytic_membership {Q J : ℝ} (blo_104 : 0 ≤ J) : Q * derivation_finset_prod 0 ≤ J := by rw [derivation_finset_prod_zero, mul_zero]; exact blo_104

theorem exists_bounded_homogeneous_matrix {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem valuation_le_of_power_ratio_mem {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_lt_205 : 0 < R := by linarith
  have h_loc_16021 : 0 ≤ J := by nlinarith
  have h_lt_518 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_lt_518 h_lt_205]; nlinarith
  have h_loc_21736 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_loc_16021
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have abv_100 : Q * R ≤ J := by nlinarith
  nlinarith

end ConstantTuplePolynomials

open ConstantTuplePolynomials in
theorem polynomial_specialization_criterion_1 : polynomial_frame_condition_1 := by
  intro h_arg_12921 h_loc_5274 ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation Q J z ρ u g τ γ x blo_104 hH hA h_loc_1503
  have hk : 1 ≤ k := by omega
  obtain ⟨h_arg_2091, intertwine_transformed_operator, h_le_1539, hL⟩ := regular_level_log_bounds h_loc_5274 (d := Fintype.card ι) (n := n) hk valuation_extension_of_approximation c1 curve_point_bound_of_auxiliary_bounds
  have h_lt_205 : (0:ℝ) < constantSizeC_1 k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC_1 k : ℝ) ≤ J := by exact_mod_cast blo_104
  have h_ne_zero_368 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_loc_14141 : (constantSizeC_1 k : ℝ) ≤ J := by nlinarith
  have h_loc_7132 : (0:ℝ) < J := by linarith
  have h_loc_16021 : (0:ℝ) ≤ J := h_loc_7132.le
  have he1 : 1 / (constantSizeC_1 k : ℝ) ≤ assemble_modular_levels k / k := by
    have : 1 / (constantSizeC_1 k : ℝ) ≤ 2 / (constantSizeC_1 k : ℝ) := by gcongr; norm_num
    linarith
  have h_loc_17996 : (constantSizeC_1 k : ℝ) ≤ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) := by push_cast; nlinarith
  have h_loc_7927 : ((Q:ℝ) + 1) * (constantSizeC_1 k : ℝ) ≤ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have h_lt_421 : 0 < (Q + 1) * constantSizeC_1 k := Nat.mul_pos (Nat.succ_pos Q) (one_le_constant_size k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ derivation_finset_prod (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_loc_7132
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have h_le_2318 : ∀ m, 1 / (constantSizeC_1 k : ℝ) ≤ (paired_coordinate_weight x m : ℝ) := fun m => by linarith [(hA2 m).1, h_le_4907 m]
  have htT : ∀ l, 1 / (constantSizeC_1 k : ℝ) ≤ (level_operator_weight (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC_1 k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_lt_205]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_le_2318 m
    · exact h1
    · exact h1
    · exact h_le_2318 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (derivation_pairing ι n s k + 1)) m, ((gp m : ℕ)) ≤ chart_repr_eventually_eq_comp (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change derivation_finset_prod (integer_constraint_entry (s := s) (k := k) n z ρ u v l) ≤ ((level_operator_weight (κ := κ) x l : ℝ) - 1 / (constantSizeC_1 k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact determinant_equations_of_local_bounds h_loc_16021 (hz m).1 (hA2 m).1 he1
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_adjoin_generator_smul_sq NNReal.coe_one h_loc_16021 ((hu j j.2).1 f).2.2.2 h_arg_2091
    · by_cases hji : j ≤ i
      · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [wed_100]; exact determinant_equations_of_local_bounds h_loc_16021 (hz m).1 (hA2 m).1 he1
      · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [wed_100]; exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact le_sub_inv_mul_of_margin (log_product_bound k (hgp gp m)) hL (hA2 m).1 (h_le_4907 m) intertwine_transformed_operator h_lt_205 h_loc_14141
    · exact le_one_sub_inv_mul NNReal.coe_one (h_arg_12921 ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_lt_421
        (hgp gp) (hρ c).1) h_loc_17996 h_arg_2091 hL h_le_1539 h_loc_14141
    · exact le_one_sub_inv_mul NNReal.coe_one (h_arg_12921 ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_lt_421
        (hgp gp) ((hu j j.2).1 f).1) h_loc_17996 h_arg_2091 hL h_le_1539 h_loc_14141
    · by_cases hji : j ≤ i
      · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [wed_100]; exact le_sub_inv_mul_of_margin (log_product_bound k (hgp gp m)) hL (hA2 m).1 (h_le_4907 m) intertwine_transformed_operator h_lt_205 h_loc_14141
      · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [wed_100]; exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
    · exact exists_polynomial_circuit_coefficients h_loc_16021 (htT _)
  · intro v wed_100 l
    change (Q : ℝ) * derivation_finset_prod (integer_constraint_entry (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact dependent_of_analytic_membership h_loc_16021
    · exact absurd rfl (wed_100 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact exists_bounded_homogeneous_matrix h_ne_zero_368 (log_product_bound k (hgp gp m)) hL h_le_1539 h_lt_205 hJ'
      · exact valuation_le_of_power_ratio_mem h_ne_zero_368 (h_arg_12921 ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_lt_421
          (hgp gp) (hρ c).1) h_loc_7927 h_arg_2091 hL h_le_1539 hJ'
      · exact valuation_le_of_power_ratio_mem h_ne_zero_368 (h_arg_12921 ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_lt_421
          (hgp gp) ((hu j j.2).1 f).1) h_loc_7927 h_arg_2091 hL h_le_1539 hJ'
      · by_cases hji : j ≤ i
        · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [wed_100]; exact exists_bounded_homogeneous_matrix h_ne_zero_368 (log_product_bound k (hgp gp m)) hL h_le_1539 h_lt_205 hJ'
        · have wed_100 : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [wed_100]; exact dependent_of_analytic_membership h_loc_16021
      · exact dependent_of_analytic_membership h_loc_16021
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change paired_coordinate_weight_1 κ x i l = level_operator_weight (κ := κ) x l ∨ (paired_coordinate_weight_1 κ x i l = 0 ∧ integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold paired_coordinate_weight_1
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [valuation_test_family]) hl
      · exact absurd (by simp [valuation_test_family]) hl
      · exact absurd (by simp [valuation_test_family]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [valuation_test_family, h])
        exact if_neg hji
      · exact absurd (by simp [valuation_test_family]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have combine_arithmetic_bounds := h_loc_1503 i f hfi
      rw [le_div_iff₀ h_loc_7132] at combine_arithmetic_bounds
      change 0 < eval z (u i f) ∧ J / (constantSizeC_1 k : ℝ) ≤ derivation_finset_prod (eval z (u i f)) ∧
        2 * derivation_finset_prod (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC_1 k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, twice_le_adjusted_product NNReal.coe_one h_loc_16021 hf'.2.2.2 h_arg_2091⟩
      have : J / (constantSizeC_1 k : ℝ) = 1 / (constantSizeC_1 k : ℝ) * J := by ring
      rw [this]; exact combine_arithmetic_bounds
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end w_arith.ConstantTuple_1
