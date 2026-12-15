import P.PolynomialProductBound_M51124

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

namespace polynomial_product_bound

theorem integer_height_mul_le (a b : ℤ) : derivation_finset_prod (a * b) ≤ derivation_finset_prod a + derivation_finset_prod b := by
  unfold derivation_finset_prod
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem product_complexity_le_sum {α : Type} (t : Finset α) (x : α → ℤ) : derivation_finset_prod (∏ i ∈ t, x i) ≤ ∑ i ∈ t, derivation_finset_prod (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [derivation_finset_prod]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integer_height_mul_le _ _).trans (by linarith)

theorem weighted_degree_le_total_degree_mul {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    weighted_degree w U ≤ U.totalDegree * B := by
  unfold weighted_degree
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem packing_parameter_cast (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [packing_parameter_bound_1]

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer
  rw [Nat.ceil_le, packing_parameter_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_weight_bounds (k : ℕ) (hk : 1 ≤ k) : 0 < inv_forty_mul_sixth_power k ∧ inv_forty_mul_sixth_power k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have abv_100 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold inv_forty_mul_sixth_power
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem packing_reciprocal_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (packing_parameter_bound_1 n k : ℝ) ∧ 1 / (packing_parameter_bound_1 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_9582 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [packing_parameter_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_loc_9582⟩

theorem level_operator_weight_nonneg (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ level_operator_weight n k := by
  have := polynomial_weight_bounds k hk
  have := packing_reciprocal_bounds n k hk
  unfold level_operator_weight
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem level_operator_weight_bound_1 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have polynomial_extension : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have h_loc_1715 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have lie_103 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold level_operator_weight inv_forty_mul_sixth_power diagonal_homeomorph
    rw [packing_parameter_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end polynomial_product_bound

open polynomial_product_bound in
theorem polynomial_product_bound_holds : polynomial_product_bound := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs integral_transform_congruence J z ρ u g τ γ M blo_104 hC hM h_loc_3483
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have aev_102 : (diagonal_homeomorph k : ℝ) = 4 * k := by simp [diagonal_homeomorph]
  have h_loc_3057 : (trace_projected_ad_mul_ad k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trace_projected_ad_mul_ad]
  have adj_101 := level_operator_weight_nonneg n k hk
  have hT := level_operator_weight_bound_1 n k hk hnk
  obtain ⟨he0, he1⟩ := polynomial_weight_bounds k hk
  obtain ⟨hr0, hr1⟩ := packing_reciprocal_bounds n k hk
  have hlo_139 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ augmented_variable_weight (s := s) n k τ u l ∧ augmented_variable_weight (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ∧ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤ 1 / 4
      have h_le_4696 : (exists_integral_lift_of_integer n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast lift_le_mul_sq n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) adj_101, ?_⟩
      calc (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k :=
            mul_le_mul_of_nonneg_right h_le_4696 adj_101
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ level_operator_weight n k ∧ level_operator_weight n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 adj_101
      exact ⟨adj_101, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (diagonal_homeomorph k : ℝ)) ∧ 1 / (4 * (diagonal_homeomorph k : ℝ)) ≤ 1 / 4
        rw [aev_102]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℝ) * level_operator_weight n k ∧ (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℝ) * level_operator_weight n k ≤ 1 / 4
        have h_le_374 : (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := weighted_degree_le_total_degree_mul (exists_integral_lift_of_integer n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => lift_le_mul_sq n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) adj_101, ?_⟩
        calc (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) : ℝ) * level_operator_weight n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * level_operator_weight n k :=
              mul_le_mul_of_nonneg_right h_le_374 adj_101
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) ∧ (1 / 4 + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) ≤ 1 / 4
        rw [aev_102]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) ∧
          (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) ≤ 1 / 4
        rw [aev_102]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have mat_106 : ∀ j < s, (∀ f, g j f ≤ trace_projected_ad_mul_ad k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      derivation_finset_prod (eval z (u j f)) ≤ (diagonal_homeomorph k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ transform_filtered_polynomial k γ j ∧
      transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ ∑ f, g j f * (derivation_finset_prod (eval z (u j f)) / (diagonal_homeomorph k * J)) := by
    intro j hj
    obtain ⟨hf, hlo_148, h_ne_zero_669, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hlo_148, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold trace_projected_ad_mul_ad
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [aev_102]
      have := mul_le_mul_of_nonneg_right hK blo_104.le
      linarith [(hf f).2.2.2]
    · unfold transform_filtered_polynomial
      rw [aev_102]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (derivation_finset_prod (eval z (u j f)) / (diagonal_homeomorph k * J)) =
          (∑ f, (g j f : ℝ) * (derivation_finset_prod (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [aev_102]
        ring
      rw [hsum]
      unfold transform_filtered_polynomial
      rw [aev_102, h_loc_3057]
      have h_loc_18716 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, mat_106, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have height_bound_prod : derivation_finset_prod (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, derivation_finset_prod (eval z (u j f)) :=
      (product_complexity_le_sum _ _).trans (Finset.sum_le_sum fun j _ => product_complexity_le_sum _ _)
    have h_loc_8207 : ∑ j : Fin s, ∑ f, derivation_finset_prod (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have h_loc_18314 : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have h_loc_7227 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have h_loc_24889 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have h_loc_7535 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have h_le_8543 : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK h_loc_7227 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right h_loc_24889 blo_104.le
    have hB := mul_le_mul_of_nonneg_right h_le_8543 (by linarith : (0 : ℝ) ≤ J / 4)
    have analytic_geometry : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) blo_104.le
    have h_le_3861 := integer_height_mul_le M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [h_loc_3057, aev_102]
    nlinarith

end w_arith.E.finsupp_integer_weight_compatibility
