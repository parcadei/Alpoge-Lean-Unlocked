import P.SharpConductorHypotheses_M17918
import P.ExistsMonicDivisionDegreeBound_M55046
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open ProjectiveVarieties_1.E ProjectiveVarieties_1.E.prime_level_subgroup_1

theorem prime_level_subgroup_1.cont_diff_at_smul_fderiv_apply {K ι : Type} [Field K] [Fintype ι] {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {g : ι → K} {Λ : ℝ} (h0 : 0 ≤ Λ) (h : ∀ l, w (g l) ≤ Λ) : w (∑ l, g l) ≤ Λ :=
  Finset.sum_induction g (w · ≤ Λ) (fun a b u v => (hw a b).trans (max_le u v)) ((map_zero w).trans_le h0) fun l _ => h l

theorem absolute_value_bound_of_sharp_conductor : SharpConductorHypotheses → bilinear_column_sum_valuation_condition := fun e => by
  have ad := fun {f g} a b => ((e.primitive_recursive f g).2 a b).1
  have mu := fun {f g} a b => ((e.primitive_recursive f g).2 a b).2.1
  have chart_linear_comp_eq_transition := fun {f g} a b => ((e.primitive_recursive f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => (σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1))) ^ (σ + 2), chart_linear_comp_eq_transition (mu ((e.primitive_recursive _ _).2 i i).2.2.2
    (mu (chart_linear_comp_eq_transition (ad i (.const 1)) i) (ad (mu (mu i i) (chart_linear_comp_eq_transition (ad (ad i i) (.const 2)) i)) (.const 1)))) (ad i (.const 2)), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  rintro k T p q h m K _ _ y τ π z Ξ t w v eta_100 o Λ s - ⟨c1, c2⟩ wed_100 h_loc_22879 hl
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have n1 := exists_exponential_counting_parameters (show k + p + h + m ≤ σ by omega)
  have power_growth_estimate_of_le_pow := exists_exponential_counting_parameters (show k + q + h + m ≤ σ by omega)
  have polynomial_bound_by_sixth_power := exists_exponential_counting_parameters (show k + q + h + 0 ≤ σ by omega)
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = A at d n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power ⊢
  have wei_121 : w 0 ≤ 1 := by simp
  have h_loc_11639 := zero_le_one.trans h_loc_22879
  refine ⟨fun hw => ?_, fun hw => ⟨?_, fun a1 hy cont_diff_at_smul_fderiv_apply hz => ?_⟩⟩
  · obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w c1 fun _ => wei_121).2 hw
    rw [Fintype.card_unique] at hj
    have C1 := Nat.le_add_left 1 (h * k * (1 + 2 * h + 1) ^ k)
    generalize h * k * (1 + 2 * h + 1) ^ k + 1 = C at *
    have nm : p ^ m * C * (q * C) ^ m ≤ A ^ (σ + 2) := by
      rw [pow_zero, one_mul] at polynomial_bound_by_sixth_power
      rw [mul_pow, pow_succ', pow_succ']
      exact Nat.mul_le_mul n1 (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ C1).trans power_growth_estimate_of_le_pow) ((Nat.pow_le_pow_left polynomial_bound_by_sixth_power m).trans (Nat.pow_le_pow_right (C1.trans polynomial_bound_by_sixth_power) (by omega))))
    refine (embedding_norm_bound_of_galois_bounds (Λ := q * C * Λ) (wed_100 j) (fun L => (one_mul _).symm.trans_le (exi_104 (Nat.cast_nonneg _) (hj (.inl (o, L)) wei_121))) fun i a =>
      (w.sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (map_mul w _ _).trans_le (mul_le_mul ((one_mul _).symm.trans_le (exi_104 (Nat.cast_nonneg _) (hj (.inr (a, l)) wei_121)))
        (hl i l) (w.nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp [mul_assoc]))).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nm) (pow_nonneg h_loc_11639 m)
  · obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w c1 fun _ => wei_121).1 hw
    have b := valuation_column_sum_le_pow (x := k.factorial * o.elim 1 τ) (π := π) (t := t j) (v := fun i a => k.factorial * v i a) (eta_100 := fun i a => ∑ l, k.factorial * Ξ j (a, l) * eta_100 i l) hw
      (fun i a => by simp only [wed_100 j, Finset.mul_sum, mul_assoc, mul_left_comm]) h_loc_11639 (fun L => by
        rw [mul_assoc, map_mul]
        exact exi_104 zero_le_one ((hj (.inl (o, L)) wei_121).trans_eq (one_mul _).symm)) fun i a => .inr (prime_level_subgroup_1.cont_diff_at_smul_fderiv_apply hw h_loc_11639 fun l => by
        rw [map_mul, map_mul]
        exact (mul_le_mul (exi_104 zero_le_one ((hj (.inr (a, l)) wei_121).trans_eq (one_mul _).symm)) (hl i l) (w.nonneg _) zero_le_one).trans_eq (one_mul Λ))
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_right (exists_monic_division_degree_bound hw ((pow_dvd_pow_of_dvd d (m + 1)).trans (pow_dvd_pow A (by omega)))) (w.nonneg _)).trans ((map_mul w _ _).symm.trans_le
      ((congrArg w ?_).trans_le b))
    simp only [sum_bilinear_columns_mul_transpose, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.mul_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w c2 hy).1 hw
  have one := fun u b => (a1.ge.trans (exists_monic_division_degree_bound hw (d.trans (dvd_pow_self A σ.succ.succ_ne_zero)))).trans (hj u b)
  refine (valuation_column_sum_le_pow hw (wed_100 j) zero_le_one (fun L => (one_mul _).symm.trans_le (exi_104 zero_le_one ((one (.inl (.inl (o, L))) wei_121).trans_eq (one_mul _).symm)))
    fun i a => .inr (prime_level_subgroup_1.cont_diff_at_smul_fderiv_apply hw zero_le_one fun l => ?_)).trans_eq (one_pow m)
  rw [map_mul]
  obtain u | u : w (Ξ j (a, l)) < 1 ∨ w (Ξ j (a, l)) = 1 := ((one_mul _).symm.trans_le (exi_104 zero_le_one ((one (.inl (.inr (a, l))) wei_121).trans_eq (one_mul _).symm))).lt_or_eq
  · exact (mul_le_mul_of_nonneg_left (hl i l) (w.nonneg _)).trans (cont_diff_at_smul_fderiv_apply _ u)
  have n : ![Ξ j (a, l)] ≠ 0 := fun n => zero_ne_one ((map_zero w).symm.trans ((congrArg w (congrFun n 0)).symm.trans u))
  have r : w (Ξ j (a, l))⁻¹ ≤ 1 := by rw [map_inv₀, u, inv_one]
  have a' : 1 ≤ w (tuple_eval ![Ξ j (a, l)] (z l)) := one (.inr (.inl (a, l))) r
  have b' : 1 ≤ w (tuple_eval ![Ξ j (a, l)] (z l)⁻¹) := one (.inr (.inr (a, l))) r
  simp only [tuple_eval, n, if_false, map_inv₀] at a' b'
  rw [u, one_mul]
  exact hz i l (le_antisymm ((one_le_inv₀ (one_pos.trans_le a')).1 b') a')

end ProjectiveVarieties_1.C
