import P.ComputableNatAdd_M67369
import P.SkolemBoundOfManyTerms_M74016
import P.NumberFieldEndomorphismBijective_M79110
import P.SkolemProblemReductionHolds_M97121
import P.HeightIndependenceConditionHolds_M55831

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem polynomial_eval_growth_bound {K : Type} [Field K] {k B : ℕ} (P : K[X])
    (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ k) (hP : ∀ j, positivity_bound ((B : ℝ) + 1) (P.coeff j)) (m : ℕ) :
    positivity_bound ((k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k) (P.eval (m : K)) := by
  have hsum : P.eval (m : K) = ∑ j ∈ Finset.range (k + 1), P.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation) _
  refine ⟨?_, fun σ => ?_⟩
  · rw [hsum]
    exact IsIntegral.sum _ fun j _ => (hP j).1.mul ((isIntegral_natCast m).pow j)
  · rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h_loc_5629 : ∀ j ∈ Finset.range (k + 1),
        ‖σ (P.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k := by
      intro j hj
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ hm0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact mul_le_mul ((hP j).2 σ) h2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum h_loc_5629).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem inv_bound_pow_le_embedding {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {x : K} (hX : 1 ≤ X) (hx : positivity_bound X x) (hx0 : x ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ x‖ := by
  have hL := height_independence_condition_holds K σ x hx0
  have hH : formHeight_1 ![x] ≤ Real.log X :=
    log_height_property K 1 X ![x] hX fun j => by fin_cases j; simpa using hx
  refine le_trans ?_ hL
  rw [← Real.exp_log (by positivity : (0 : ℝ) < X ^ Module.finrank ℚ K), ← Real.exp_neg,
    Real.log_pow]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))

theorem polynomial_lt_exponential {c K₀ E G m : ℕ} (hG : 0 < G)
    (hm : 4 * G * (K₀ * c * (4 * G) ^ E * E.factorial) + 1 ≤ m) :
    (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E < Real.exp (m / (2 * G)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set M : ℝ := (K₀ : ℝ) * c * (4 * G) ^ E * E.factorial with h_arg_5284
  have first_period_eq : 0 ≤ M := by positivity
  have h_loc_23855 : 4 * G * M + 1 ≤ (m : ℝ) := by
    rw [h_arg_5284]
    exact_mod_cast hm
  have hx : 0 ≤ ((m : ℝ) + 1) / (4 * G) := by positivity
  have ten_101 := Real.pow_div_factorial_le_exp _ hx E
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at ten_101
  have h1 : (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E ≤ M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    have h0 : (0 : ℝ) ≤ (K₀ : ℝ) * c := by positivity
    calc (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E
        ≤ (K₀ : ℝ) * c * (Real.exp (((m : ℝ) + 1) / (4 * G)) * ((4 * G) ^ E * E.factorial)) :=
          mul_le_mul_of_nonneg_left ten_101 h0
      _ = M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by rw [h_arg_5284]; ring
  have h2 : M < Real.exp (((m : ℝ) - 1) / (4 * G)) := by
    have h3 : M ≤ ((m : ℝ) - 1) / (4 * G) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (((m : ℝ) - 1) / (4 * G))]
  have h4 : Real.exp ((m : ℝ) / (2 * G)) =
      Real.exp (((m : ℝ) - 1) / (4 * G)) * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h4]
  exact h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.exp_pos _))

theorem skolem_positivity_bound_le_uniform {d k B : ℕ} (hd : d ≤ k.factorial) :
    skolem_positivity_bound_degree_height d (B + 1) ≤ finite_size_bound k B := by
  unfold finite_size_bound skolem_positivity_bound_degree_height
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hd))

theorem uniform_bound_pos (k B : ℕ) : 0 < finite_size_bound k B := by
  unfold finite_size_bound skolem_positivity_bound_degree_height
  positivity

theorem dominant_part_bound_of_conjugation {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : quaternary_bound_condition A) (hC : uniform_polynomial_bound_condition_3 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {k B n : ℕ}
    (α : Fin n → K) (P : Fin n → K[X]) (hnk : n ≤ k) (h_loc_1026 : Module.finrank ℚ K ≤ k.factorial)
    (hα : abc_tuple_condition α) (hP0 : ∀ i, P i ≠ 0) (exists_weighted_homogeneous_monic_relation : ∀ i, (P i).natDegree ≤ k)
    (h_loc_24293 : ∀ i, positivity_bound ((B : ℝ) + 1) (α i))
    (h_loc_24806 : ∀ i j, positivity_bound ((B : ℝ) + 1) ((P i).coeff j)) {R : ℝ}
    (hR : ∃ i, ‖σ (α i)‖ = R) (h_loc_14013 : ∀ i, ‖σ (α i)‖ ≤ R) (m : ℕ)
    (hm : composite_count_bound A C k B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo_118 : 0 < R := hi₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 i₀))
  set G := finite_size_bound k B with h_loc_7129
  have h_lt_1250 : 0 < G := uniform_bound_pos k B
  have hne_106 : (0 : ℝ) < G := by exact_mod_cast h_lt_1250
  set X : ℝ := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k with h_loc_21112
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB1) h2
  have h_loc_15161 : ∀ i, positivity_bound X ((P i).eval (m : K)) := fun i =>
    polynomial_eval_growth_bound (P i) (exists_weighted_homogeneous_monic_relation i) (h_loc_24806 i) m
  have h_le_1907 : B + 4 ≤ m := le_trans (by unfold composite_count_bound; omega) hm
  have h_loc_542 : ∀ i, (P i).eval (m : K) ≠ 0 := by
    intro i h
    have scaled_root_bound := skolem_problem_reduction_holds K ((B : ℝ) + 1) (P i) (hP0 i) hB1 (h_loc_24806 i) (m : ℤ)
      (by simpa using h)
    rw [Int.cast_natCast, abs_of_nonneg hm0] at scaled_root_bound
    have h_loc_23855 : (B : ℝ) + 4 ≤ m := by exact_mod_cast h_le_1907
    linarith
  have h_loc_19600 : ∀ i, number_field_height (α i) ≤ ((B + 1 : ℕ) : ℝ) := by
    intro i
    have h := log_height_property K 1 ((B : ℝ) + 1) ![α i] hB1 fun j => by
      fin_cases j; simpa using h_loc_24293 i
    have exh_100 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    unfold number_field_height
    push_cast
    linarith
  have hlo_167 : (skolem_positivity_bound_degree_height (Module.finrank ℚ K) (B + 1) : ℝ) ≤ G := by
    exact_mod_cast skolem_positivity_bound_le_uniform h_loc_1026
  have h_loc_5629 : ∀ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ X * ((1 - 1 / (G : ℝ)) * R) ^ m := by
    intro i hi
    have eva_108 : ¬ ‖σ (α i)‖ = R := (Finset.mem_filter.mp hi).2
    have hlt : ‖σ (α i)‖ < ‖σ (α i₀)‖ := hi₀ ▸ lt_of_le_of_ne (h_loc_14013 i) eva_108
    have weight_difference_bound := polynomial_bound_condition_holds K σ τ hστ (α i) (α i₀) (B + 1) (hα.1 i) (hα.1 i₀) (h_loc_19600 i)
      (h_loc_19600 i₀) hlt
    rw [hi₀] at weight_difference_bound
    have h_loc_10854 : ‖σ (α i)‖ ≤ (1 - 1 / (G : ℝ)) * R :=
      weight_difference_bound.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (by unfold skolem_positivity_bound_degree_height; positivity)) hlo_167) 1) hlo_118.le)
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((h_loc_15161 i).2 σ) (pow_le_pow_left₀ (norm_nonneg _) h_loc_10854 m) (by positivity)
      (by linarith)
  have continuous_matrix_eq : 0 ≤ 1 - 1 / (G : ℝ) := by
    rw [sub_nonneg, div_le_one hne_106]
    exact_mod_cast h_lt_1250
  have h_loc_16650 : (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ continuous_matrix_eq (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h_mem_588 : ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ k * X * Real.exp (-(m / G)) * R ^ m := by
    have hcard : ((Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card : ℝ) ≤ k := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
            ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card •
            (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := Finset.sum_le_card_nsmul _ _ _ h_loc_5629
      _ ≤ k * (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ k * (X * (Real.exp (-(m / G)) * R ^ m)) := by
          rw [mul_pow]
          gcongr
      _ = k * X * Real.exp (-(m / G)) * R ^ m := by ring
  have hlo_102 : (k : ℝ) * X ^ (k.factorial + 1) < Real.exp (m / (2 * G)) := by
    have exists_mvpolynomial_of_bivariate : 4 * G * (k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) *
        (4 * G) ^ (k * (k.factorial + 1)) * (k * (k.factorial + 1)).factorial) + 1 ≤ m :=
      le_trans (by rw [h_loc_7129]; unfold composite_count_bound factorial_index_bound; omega) hm
    have h := polynomial_lt_exponential (c := ((k + 1) * (B + 1)) ^ (k.factorial + 1)) (K₀ := k)
      (E := k * (k.factorial + 1)) h_lt_1250 exists_mvpolynomial_of_bivariate
    have h_loc_17965 : X ^ (k.factorial + 1) = (((k + 1) * (B + 1)) ^ (k.factorial + 1) : ℕ) *
        ((m : ℝ) + 1) ^ (k * (k.factorial + 1)) := by
      rw [h_loc_21112, mul_pow, pow_mul]
      push_cast
      ring
    rw [h_loc_17965, ← mul_assoc]
    exact h
  have h_loc_3096 : X ≤ X ^ (k.factorial + 1) := le_self_pow₀ hX1 (by omega)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (m / (2 * G)) * Real.exp (-(m / G)) = Real.exp (-(m / (2 * G))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  set I := Finset.univ.filter (fun i => ‖σ (α i)‖ = R) with h_arg_6165
  have hmem : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have h_le_5071 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
  refine lt_of_le_of_lt h_mem_588 ?_
  rcases Nat.lt_or_ge 1 I.card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, j₀, degree_budget⟩ : ∃ ι : Fin I.card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ i ∈ I, f i) ∧ ∃ j₀, ι j₀ = i₀ := by
      refine ⟨fun j => (I.equivFin.symm j : Fin n),
        fun i j hij => I.equivFin.symm.injective (Subtype.ext hij), fun f => ?_,
        I.equivFin ⟨i₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort I f]
      exact Equiv.sum_comp I.equivFin.symm (fun x => f x)
    have h_le_1264 : I.card ≤ k := ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    have h_loc_20630 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d (2 * G * (B + 1)) ≤ auxiliary_growth_bound A k B :=
      fun n' hn' d hd => (Finset.le_sup (f := fun d => A n' k d (2 * G * (B + 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun n' => (Finset.range (k.factorial + 1)).sup fun d =>
            A n' k d (2 * G * (B + 1))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    have h_loc_18780 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ diagonal_growth_bound_1 C k :=
      fun N hN d hd => (Finset.le_sup (f := fun d => C N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    have exists_homogeneous_specialization : ((auxiliary_growth_bound A k B : ℕ) : ℝ) *
        (1 + (k + 1) * ((B : ℝ) + 1) + (diagonal_growth_bound_1 C k : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have : auxiliary_growth_bound A k B * (1 + (k + 1) * (B + 1) + diagonal_growth_bound_1 C k * (B + 2)) ≤ m :=
        le_trans (by unfold composite_count_bound; omega) hm
      exact_mod_cast this
    have hnr : abc_tuple_condition fun j => α (ι j) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have h_mem_2016 := skolem_bound_of_many_terms hA hC σ (fun j => α (ι j)) (fun j => P (ι j)) h2
      h_le_1264 h_loc_1026 hnr (fun j => exists_weighted_homogeneous_monic_relation _) (fun j => h_loc_24293 _) (fun j l => h_loc_24806 _ l) h_loc_20630 h_loc_18780 m exists_homogeneous_specialization j₀
      (by rw [degree_budget]; exact h_loc_542 i₀)
    have hs := hsum fun i => σ ((P i).eval (m : K)) * σ (α i) ^ m
    beta_reduce at h_mem_2016 hs
    rw [degree_budget, hi₀, hs] at h_mem_2016
    refine lt_of_lt_of_le ?_ h_mem_2016
    have hq : 1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * G) := by
      have exh_100 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left exh_100 (by positivity : (0 : ℝ) ≤ 2 * G)]
    have h_le_873 : Real.exp (-(m / (2 * G))) ≤
        Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hq hm0
      have e1 : -(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [e1, neg_le_neg_iff]
      calc _ ≤ (m : ℝ) * (1 / (2 * G)) := this
        _ = m / (2 * G) := by ring
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < Real.exp (-(m / (2 * G))) := by
      rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad]
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      calc (k : ℝ) * X ≤ k * X ^ (k.factorial + 1) := mul_le_mul_of_nonneg_left h_loc_3096 matrix_comparison_of_local_data
        _ < _ := hlo_102
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < Real.exp (-(m / (2 * G))) * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos hlo_118 m)
      _ ≤ Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) *
            R ^ m := mul_le_mul_of_nonneg_right h_le_873 (pow_nonneg hlo_118.le m)
      _ = R ^ m *
            Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) :=
          mul_comm _ _
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 h_le_5071)
    have is_unit_of_invertible_change : a = i₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst is_unit_of_invertible_change
    rw [ha, Finset.sum_singleton, norm_mul, norm_pow, hi₀]
    have hei_109 := inv_bound_pow_le_embedding σ hX1 (h_loc_15161 a) (h_loc_542 a)
    have h_mem_1673 : (X ^ k.factorial)⁻¹ ≤ (X ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 h_loc_1026)
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < (X ^ k.factorial)⁻¹ := by
      have h_le_8709 : 0 < X ^ k.factorial := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ h_le_8709]
      have e1 : (k : ℝ) * X * Real.exp (-(m / G)) * X ^ k.factorial =
          (k * X ^ (k.factorial + 1)) * Real.exp (-(m / G)) := by ring
      rw [e1]
      calc _ < Real.exp (m / (2 * G)) * Real.exp (-(m / G)) :=
            mul_lt_mul_of_pos_right hlo_102 (Real.exp_pos _)
        _ = Real.exp (-(m / (2 * G))) := parabolic_lie_automorphism_exp_of_nilpotent_ad
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < (X ^ k.factorial)⁻¹ * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos hlo_118 m)
      _ ≤ ‖σ ((P a).eval (m : K))‖ * R ^ m :=
          mul_le_mul_of_nonneg_right (h_mem_1673.trans hei_109) (pow_nonneg hlo_118.le m)

end w_arith.Roth_1.Positivity_1
