import P.DegreeConstantBounds_M59922
import P.MulZeroTermLe_M14468

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1
open Ari_102 MvPolynomial

variable [Pol_100]

private theorem mul_le_of_larger_factor {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (blo_104 : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem finite_polynomial_condition_2 : polynomial_height_condition_41 := by
  intro h_arg_12921 ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds h_loc_21703 Q J pl w g τ γ M q y e ρ x blo_104 hτ hw
      h_loc_19743 h_loc_11337 hρ
      h_arg_4358 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_arg_2091, intertwine_transformed_operator, h_le_1539, hL⟩ := degree_constant_bounds_1 h_loc_21703 hk
  have h_lt_205 : (0:ℝ) < Pol_100.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Pol_100.sz k : ℝ) ≤ J := by exact_mod_cast blo_104
  have h_ne_zero_368 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_loc_14141 : (Pol_100.sz k : ℝ) ≤ J := by nlinarith
  have h_loc_7132 : (0:ℝ) < J := by linarith
  have h_loc_16021 : (0:ℝ) ≤ J := h_loc_7132.le
  have he1 : 1 / (Pol_100.sz k : ℝ) ≤ ArithmeticGrowth.degree_constant_3 k / k := by
    have : 1 / (Pol_100.sz k : ℝ) ≤ 2 / (Pol_100.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_loc_7927 : ((Q:ℝ) + 1) * (Pol_100.sz k : ℝ) ≤ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) := by nlinarith
  have h_lt_421 : 0 < (Q + 1) * Pol_100.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := Pol_100.exi_138 k; omega)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_le_2318 : ∀ m, 1 / (Pol_100.sz k : ℝ) ≤ (coordinate_norm x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, h_le_4907 m]
  have htT : ∀ l, 1 / (Pol_100.sz k : ℝ) ≤ (prime_family_weight (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Pol_100.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_lt_205]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_le_2318 m
    · exact h1
    · exact h1
    · exact h_le_2318 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k + 1)) m, ((gp m : ℕ)) ≤
      ArithmeticGrowth.four_parameter_polynomial_complexity_bound (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have log_height_le_of_size_bound : ∀ l, (Q:ℝ) * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_larger_factor h_ne_zero_368 hQQ' h_loc_16021 (h_loc_11337 l).2
  have h_loc_8439 : ∀ l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤
      ((prime_family_weight (κ := κ) x l : ℝ) - 1 /
      (Pol_100.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_loc_16021
  have hs0 : ∀ a : ℤ, (Q:ℝ) * derivation_finset_prod a ≤ J → (Q:ℝ) * (derivation_finset_prod a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have mat_106 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (h_loc_11337 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 h_loc_16021
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((PolynomialSpecialization_23.tower_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((prime_family_weight (κ := κ) x l : ℝ) - 1 / (Pol_100.sz k : ℝ)) * J ∧
      (Q : ℝ) * (derivation_finset_prod (PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl v l) -
        ((PolynomialSpecialization_23.tower_exponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨ArithmeticGrowth.le_sub_reciprocal_mul_of_gap h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · refine ⟨ArithmeticGrowth.le_gap_mul_index NNReal.coe_one h_loc_16021 (mat_106 j f) h_arg_2091, ?_⟩
      have h := log_height_le_of_size_bound (pl j f)
      rw [h_arg_4358 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have wed_100 : PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          if_pos hji
        have exi_115 : PolynomialSpecialization_23.tower_exponent (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := if_pos hji
        rw [wed_100, exi_115]; exact ⟨ArithmeticGrowth.le_sub_reciprocal_mul_of_gap h_loc_16021 (h_loc_11337 m).1 (hA2 m).1 he1, log_height_le_of_size_bound m⟩
      · have wed_100 : PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          if_neg hji
        have exi_115 : PolynomialSpecialization_23.tower_exponent (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := if_neg hji
        rw [wed_100, exi_115]; exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_le_of_scale_bounds_1 h_ne_zero_368
          (ArithmeticGrowth.integer_height_le_log_1 k (hgp gp m)) hL h_le_1539 h_lt_205 hJ')⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.scaled_index_le h_ne_zero_368
          (h_arg_12921 ι k _ (ArithmeticGrowth.four_parameter_polynomial_complexity_bound (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        h_lt_421 (hgp gp) (hρ c)) h_loc_7927 h_arg_2091 hL h_le_1539 hJ')⟩
    · have wed_100 : PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [wed_100]
      exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_le_of_scale_bounds_1 h_ne_zero_368
          (ArithmeticGrowth.integer_height_le_log_1 k (hgp gp _)) hL h_le_1539 h_lt_205 hJ')⟩
    · by_cases hji : j ≤ i
      · have wed_100 : PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_le_of_scale_bounds_1 h_ne_zero_368
            (ArithmeticGrowth.integer_height_le_log_1 k (hgp gp m)) hL h_le_1539 h_lt_205 hJ')⟩
      · have wed_100 : PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := if_neg hji
        rw [wed_100]; exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
    · exact ⟨h_loc_8439 _, hs0 _ (ArithmeticGrowth.mul_zero_term_le h_loc_16021)⟩
  · intro v wed_100
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (wed_100 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change prime_family_norm κ x i l = prime_family_weight (κ := κ) x l ∨
      (prime_family_norm κ x i l = 0 ∧ PolynomialSpecialization_23.coordinate_incidence_entry (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold prime_family_norm
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [ArithmeticGrowth.level_indices]) hl
      · exact absurd (by simp [ArithmeticGrowth.level_indices]) hl
      · exact absurd (by simp [ArithmeticGrowth.level_indices]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [ArithmeticGrowth.level_indices, h])
        exact if_neg hji
      · exact absurd (by simp [ArithmeticGrowth.level_indices]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, h_mem_1975, h_le_8654⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * derivation_finset_prod (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (Pol_100.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => h_loc_19743 (hq.trans h_mem_1975),
          ArithmeticGrowth.double_le_gap_mul_index NNReal.coe_one h_loc_16021 h_le_8654 h_arg_2091⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end ExplicitBounds_1.FinitePolynomialData
