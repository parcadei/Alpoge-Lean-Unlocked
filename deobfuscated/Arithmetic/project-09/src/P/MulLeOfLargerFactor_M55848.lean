import P.LevelOperatorEntry_M54061
import P.LeOneSubInvMul_M29216

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial ConstantTuple_1 ConstantTuple_1.ConstantTuplePolynomials

theorem mul_le_of_larger_factor {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (blo_104 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem polynomial_evaluation_condition_holds_7 : admissible_exponents_for_level_operator := by
  intro h_arg_12921 h_loc_5274 ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation Q J pl w g τ γ M q y e ρ x blo_104 hτ hw h_loc_19743 h_loc_11337 hρ h_arg_4358 hA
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
  have h_loc_7927 : ((Q:ℝ) + 1) * (constantSizeC_1 k : ℝ) ≤ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) := by nlinarith
  have h_lt_421 : 0 < (Q + 1) * constantSizeC_1 k := Nat.mul_pos (Nat.succ_pos Q) (one_le_constant_size k)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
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
  have log_height_le_of_size_bound : ∀ l, (Q:ℝ) * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_larger_factor h_ne_zero_368 hQQ' h_loc_16021 (h_loc_11337 l).2
  have h_loc_8439 : ∀ l : CompatibleLevelOperators ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((level_operator_weight (κ := κ) x l : ℝ) - 1 / (constantSizeC_1 k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_loc_16021
  have hs0 : ∀ a : ℤ, (Q:ℝ) * derivation_finset_prod a ≤ J → (Q:ℝ) * (derivation_finset_prod a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have mat_106 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (h_loc_11337 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 h_loc_16021
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((level_operator_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((level_operator_weight (κ := κ) x l : ℝ) - 1 / (constantSizeC_1 k : ℝ)) * J ∧
      (Q : ℝ) * (derivation_finset_prod (level_operator_entry (s := s) (k := k) n y w ρ pl v l) -
        ((level_operator_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨determinant_equations_of_local_bounds h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · refine ⟨exists_adjoin_generator_smul_sq NNReal.coe_one h_loc_16021 (mat_106 j f) h_arg_2091, ?_⟩
      have h := log_height_le_of_size_bound (pl j f)
      rw [h_arg_4358 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have wed_100 : level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have exi_115 : level_operator_exponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [wed_100, exi_115]; exact ⟨determinant_equations_of_local_bounds h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
      · have wed_100 : level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have exi_115 : level_operator_exponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [wed_100, exi_115]; exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (exists_bounded_homogeneous_matrix h_ne_zero_368 (log_product_bound k (hgp gp m)) hL h_le_1539 h_lt_205 hJ')⟩
    · exact ⟨h_loc_8439 _, hs0 _ (valuation_le_of_power_ratio_mem h_ne_zero_368 (h_arg_12921 ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        h_lt_421 (hgp gp) (hρ c)) h_loc_7927 h_arg_2091 hL h_le_1539 hJ')⟩
    · have wed_100 : level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [wed_100]
      exact ⟨h_loc_8439 _, hs0 _ (exists_bounded_homogeneous_matrix h_ne_zero_368 (log_product_bound k (hgp gp _)) hL h_le_1539 h_lt_205 hJ')⟩
    · by_cases hji : j ≤ i
      · have wed_100 : level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ (exists_bounded_homogeneous_matrix h_ne_zero_368 (log_product_bound k (hgp gp m)) hL h_le_1539 h_lt_205 hJ')⟩
      · have wed_100 : level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (dependent_of_analytic_membership h_loc_16021)⟩
  · intro v wed_100
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (wed_100 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change paired_coordinate_weight_1 κ x i l = level_operator_weight (κ := κ) x l ∨
      (paired_coordinate_weight_1 κ x i l = 0 ∧ level_operator_entry (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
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
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, h_mem_1975, h_le_8654⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * derivation_finset_prod (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC_1 k : ℝ)) * J
      exact ⟨hw0, fun hq => h_loc_19743 (hq.trans h_mem_1975), twice_le_adjusted_product NNReal.coe_one h_loc_16021 h_le_8654 h_arg_2091⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end w_arith.E.finsupp_integer_weight_compatibility
