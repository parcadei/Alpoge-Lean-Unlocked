import P.ExistsChartForParameterFiber_M53953
import P.GaloisEmbeddingEstimate_M32956
import P.BoundOfDisjointPrimeSupports_M31591
import P.Jump_M35996

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound.Moc_101
open Fintype (card)

open ExtensionMatrices in
theorem number_field_intermediate_field_criterion_1 : relative_field_bound_2 := by
  intro h_loc_6093 G G' hGG' hLP h_loc_4808 g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have has_matrix_derivative_at_ratio : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := has_matrix_derivative_at_ratio.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, h_loc_22687⟩ := h_loc_4808 g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at h_loc_22687
  obtain ⟨n, hn, hV0⟩ := exists_unit_ball_generators u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI joint_relation_ideal => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold differentiable_on_fderiv_apply at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | h_loc_6367
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.apply_le_iterate_succ h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (h_loc_6367.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨h_le_4971, nhds_within_eq_of_generation_bounds, h_arg_3398, h_arg_11729⟩ := h_loc_6093 F
  have eva_108 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have h_le_3902 : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine log_le_add_of_le_mul_exp (by positivity) hB1 h_le_3902 ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (h_loc_22687.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [adelic_height]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (finsum_le_of_finite_sum_bound hD h_arg_11729 fun w => ?_)) ?_
  ·
    obtain ⟨form_nonneg_of_mem, hwr, h_loc_21562, hlt⟩ := h_arg_3398 w
    haveI := Fact.mk (h_le_4971 w).2
    have hwq : w (((h_le_4971 w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h_le_4971 w).2.one_lt)) form_nonneg_of_mem.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, h_loc_4894, h_loc_345⟩ := h_loc_22687.2 (h_le_4971 w)
    obtain ⟨c, hc1, nor_101, hc3⟩ := h_loc_345 w hwq (joint_relation_ideal w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h_loc_1709 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((h_le_4971 w : ℕ) : ℝ) ^ nhds_within_eq_of_generation_bounds w := by exact_mod_cast h_loc_21562
    have log_height_nat_cast_le_finrank_mul : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := subextension_degree_bound.abs_rat_le_one_of_not_dvd_den hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (h_le_4971 w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have h_loc_17569 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((h_le_4971 w : ℕ) : ℝ) ^ nhds_within_eq_of_generation_bounds w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_loc_4894 a) _
    have e : V (joint_relation_ideal w) / x (joint_relation_ideal w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (joint_relation_ideal w) / x (joint_relation_ideal w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (joint_relation_ideal w) / x (joint_relation_ideal w)) ≤ max 1 (w c * ((h_le_4971 w : ℕ) : ℝ) ^ nhds_within_eq_of_generation_bounds w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine subextension_degree_bound.bound_of_disjoint_prime_supports w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (log_height_nat_cast_le_finrank_mul a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (subextension_degree_bound.bound_of_disjoint_prime_supports w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((h_le_4971 w : ℕ) : ℝ) ^ nhds_within_eq_of_generation_bounds w :=
              mul_le_mul (log_height_nat_cast_le_finrank_mul a) (h_loc_17569 a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact galois_embedding_estimate _ (by positivity) hy (by positivity) hc1 hN1 h_loc_1709 fun hp =>
      hlt c (nor_101 (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have h_le_3292 : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
      have integral_and_residue_independent : g * s ≤ G^[1 + 1] g := hG.mat_101 g1 s1
      have two_le_parameter : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.le_iterate_of_growth _ g)
      have valuation_aeval_eq_sup_coeff : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.lev_100 integral_and_residue_independent two_le_parameter
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have coordinate_neighborhood_of_valuation : s + 1 ≤ G^[1 + 1 + 1] g := hG.lev_100 s2 two_le_parameter
      have mul_vec_eq_zero_of_det_ne_zero : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have exists_uniform_valuation_bound_of_is_algebraic : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.pow_le_span_bounded_monomials valuation_aeval_eq_sup_coeff mul_vec_eq_zero_of_det_ne_zero
      have uniform_submodule_bound_of_valuation : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up coordinate_neighborhood_of_valuation (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.mat_101 uniform_submodule_bound_of_valuation exists_uniform_valuation_bound_of_is_algebraic
      have polynomial_bound_of_joint_filtration : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.le_iterate_of_growth _ g
      exact Lift.le hGG' (hG.mat_101 polynomial_bound_of_joint_filtration pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast h_le_3292
    have eval2_smul_of_is_homogeneous : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have h_le_4415 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have h_le_7457 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have con_105 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have h_loc_15222 : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul con_105 h_le_7457 (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [eval2_smul_of_is_homogeneous, mul_add, h_le_4415]
    linarith

end w_arith.ExtensionMatrices
