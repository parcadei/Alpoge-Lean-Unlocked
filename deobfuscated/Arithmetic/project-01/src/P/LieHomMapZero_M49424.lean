import P.WittMonomialEvaluationCondition_M04705
import P.LeOneSubInvMul_M96792

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses ConstantTuplePolynomials translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
variable [Pol_100]

namespace polynomial_height_bounds_of_size_constraints

variable {F : Type} [Field F] [NumberField F]

theorem log_height_int_cast (a : ℤ) : lie_hom_of_commutator (a : 𝓞 F) = derivation_finset_prod a := by
  unfold lie_hom_of_commutator derivation_finset_prod
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := log_height_int_cast (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, derivation_finset_prod_zero]

theorem nat_cast_log_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    lie_hom_of_commutator (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : lie_hom_of_commutator (a : 𝓞 F) = derivation_finset_prod (a : ℤ) := by rw [← log_height_int_cast (F := F), Int.cast_natCast]
  rw [e]; exact log_product_bound k h

theorem mul_le_of_larger_factor {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (blo_104 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end polynomial_height_bounds_of_size_constraints

open polynomial_height_bounds_of_size_constraints in
theorem polynomial_height_condition_holds_2 : polynomial_height_bounds_of_size_constraints := by
  intro h_arg_12921 F _ _ ι κ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation h_loc_21703 Q J pl w g τ γ M q y e ρ x blo_104 hτ hw h_loc_11337 hρ h_arg_4358 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_arg_2091, intertwine_transformed_operator, h_le_1539, hL⟩ := regular_level_log_bounds h_loc_21703 hk
  have h_lt_205 : (0:ℝ) < Pol_100.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Pol_100.sz k : ℝ) ≤ J := by exact_mod_cast blo_104
  have h_ne_zero_368 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_loc_14141 : (Pol_100.sz k : ℝ) ≤ J := by nlinarith
  have h_loc_7132 : (0:ℝ) < J := by linarith
  have h_loc_16021 : (0:ℝ) ≤ J := h_loc_7132.le
  have he1 : 1 / (Pol_100.sz k : ℝ) ≤ assemble_modular_levels k / k := by
    have : 1 / (Pol_100.sz k : ℝ) ≤ 2 / (Pol_100.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_loc_7927 : ((Q:ℝ) + 1) * (Pol_100.sz k : ℝ) ≤ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) := by nlinarith
  have h_lt_421 : 0 < (Q + 1) * Pol_100.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := Pol_100.exi_138 k; omega)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_le_2318 : ∀ m, 1 / (Pol_100.sz k : ℝ) ≤ (paired_coordinate_weight x m : ℝ) := fun m => by linarith [(hA2 m).1, h_le_4907 m]
  have htT : ∀ l, 1 / (Pol_100.sz k : ℝ) ≤ (level_operator_weight (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Pol_100.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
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
  have log_height_le_of_size_bound : ∀ l, (Q:ℝ) * (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_larger_factor h_ne_zero_368 hQQ' h_loc_16021 (h_loc_11337 l).2
  have h_loc_8439 : ∀ l : CompatibleLevelOperators ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((level_operator_weight (κ := κ) x l : ℝ) - 1 / (Pol_100.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_loc_16021
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * lie_hom_of_commutator a ≤ J → (Q:ℝ) * (lie_hom_of_commutator a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_loc_12021 : (Q:ℝ) * lie_hom_of_commutator (0 : 𝓞 F) ≤ J := by rw [lie_hom_map_zero, mul_zero]; exact h_loc_16021
  have log_height_nat_cast_le_finrank_mul : ∀ a : ℕ, a ≤ chart_repr_eventually_eq_comp (Fintype.card ι) n k s → (Q:ℝ) * lie_hom_of_commutator (a : 𝓞 F) ≤ J := fun a ha =>
    exists_bounded_homogeneous_matrix h_ne_zero_368 (nat_cast_log_bound k ha) hL h_le_1539 h_lt_205 hJ'
  have mat_106 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_loc_11337 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 h_loc_16021
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((level_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((level_operator_weight (κ := κ) x l : ℝ) - 1 / (Pol_100.sz k : ℝ)) * J ∧
      (Q : ℝ) * (lie_hom_of_commutator (level_operator_entry_1 (s := s) (k := k) n y ρ pl v l) -
        ((level_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨determinant_equations_of_local_bounds h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨exists_adjoin_generator_smul_sq NNReal.coe_one h_loc_16021 (mat_106 j) h_arg_2091, log_height_le_of_size_bound (pl j)⟩
    · by_cases hji : j ≤ i
      · have wed_100 : level_operator_entry_1 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have exi_115 : level_exponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [wed_100, exi_115]; exact ⟨determinant_equations_of_local_bounds h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
      · have wed_100 : level_operator_entry_1 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have exi_115 : level_exponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [wed_100, exi_115]; exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ (log_height_nat_cast_le_finrank_mul _ (hgp gp m))⟩
    · exact ⟨h_loc_8439 _, hs0 _ (valuation_le_of_power_ratio_mem h_ne_zero_368 (h_arg_12921 F ι k _ (chart_repr_eventually_eq_comp (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        h_lt_421 (hgp gp) (hρ c)) h_loc_7927 h_arg_2091 hL h_le_1539 hJ')⟩
    · exact ⟨h_loc_8439 _, hs0 _ (log_height_nat_cast_le_finrank_mul _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have wed_100 : level_operator_entry_1 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ (log_height_nat_cast_le_finrank_mul _ (hgp gp m))⟩
      · have wed_100 : level_operator_entry_1 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
    · exact ⟨h_loc_8439 _, hs0 _ h_loc_12021⟩
  · intro v wed_100
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (wed_100 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change paired_coordinate_weight_1 κ x i l = level_operator_weight (κ := κ) x l ∨
      (paired_coordinate_weight_1 κ x i l = 0 ∧ level_operator_entry_1 (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold paired_coordinate_weight_1
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [valuation_test_family]) hl
      · exact absurd (by simp [valuation_test_family]) hl
      · exact absurd (by simp [valuation_test_family]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [valuation_test_family, h])
        exact ite_eq_right hji
      · exact absurd (by simp [valuation_test_family]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * log_residue_norm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (Pol_100.sz k : ℝ)) * J
    obtain ⟨-, h_mem_1975, h_le_8654⟩ := hw i i.2
    rw [h_arg_4358 i i.2]
    exact ⟨h_mem_1975, twice_le_adjusted_product NNReal.coe_one h_loc_16021 h_le_8654 h_arg_2091⟩

theorem finite_list_condition_holds_1 : paired_variable_data_finite := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
