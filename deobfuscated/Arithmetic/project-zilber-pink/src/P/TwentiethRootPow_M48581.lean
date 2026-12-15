import P.ModelLiftingPrinciples_M89658
import P.PrimeResidueConditionHolds_M00409

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102

private theorem twentieth_root_pow {J : ℝ} (blo_104 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast blo_104]
  congr 1
  ring

private theorem two_pow_add_two_le_exp {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have hlo_200 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

private theorem exponential_error_bound_2 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (h_le_634 : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (tan_101 : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have exc_101 : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have tangent_size_one_of_height_axioms : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt tan_101
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr tangent_size_one_of_height_axioms
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have frame_sub_ne_zero : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, frame_sub_ne_zero]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          add_le_add (Ari_102.PrimeLocalAnalysis.ResidueSums.bin_entropy_le_two_mul_sqrt tan_101 tangent_size_one_of_height_axioms)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have h_le_3087 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

private theorem exists_large_primes_with_log_bound {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (blo_104 : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have h_loc_2875 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have abv_100 := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at abv_100
    linarith
  refine ⟨w_arith.E.prime_window_2 e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := w_arith.E.FlatUltrafilterModel.prime_window_bounds_1 he0 hq
    have h_loc_12663 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (h_loc_12663.trans tangent_size_one_of_height_axioms), ?_⟩
    have tan_101 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp tan_101]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := rat_norm_inv_two_le_one
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [w_arith.E.FlatUltrafilterModel.card_prime_window]
    have hc := w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_2 e h_loc_2875
    have h_lt_922 : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ h_lt_922 (by norm_num)
      _ ≤ _ := hc

theorem core_bound_of_prime_family : core_bound_condition_1 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨homogeneous_pred, h_loc_3267, -, ⟨h_arg_3286, -, -⟩, -, h_arg_14638, h_le_2407, trace_bound_of_entry_bounds, hcard, h_arg_5642, h_arg_11512, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, h_le_2579, h_le_1175, hUt⟩, -, -, ⟨h_loc_10909, exists_weighted_homogeneous_monic_relation⟩, ⟨-, -, -, log_height_le_of_size_bound⟩, -⟩ := hP.par
  have h_le_8402 := hP.exi_138.derivation_bound_of_gauss_valuation
  obtain ⟨aeval_tower_eq_eval_map, h_arg_6500, residue_comparison_sum_elim, h_arg_14479, h_loc_24655, -, h_arg_10862, eη⟩ := hP.above.eq
  have hN := hP.num
  have h_loc_22886 : (20 : ℝ) ≤ J := hP.exi_138.scale_power_mul_succ_le
  have h_loc_16021 : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have ten_101 := twentieth_root_pow h_loc_16021
  have frame_endpoint_sub_ne_zero : w ^ 20 = J := by rw [ten_101]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [ten_101]; norm_num
  have finite_prime_condition_of_max_valuation_diff : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [ten_101]; norm_num
  have integral_polynomial_hypothesis_of_aux_conditions : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [ten_101]; norm_num
  have h_loc_6614 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [ten_101]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans h_arg_3286
  have h_loc_270 : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := h_arg_3286
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast h_loc_270
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have wed_100 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_4486 : (8 : ℝ) ≤ V := by exact_mod_cast h_le_1175
  have h_le_4658 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_le_2579
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := h_arg_3286
  have h_loc_6260 : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_le_4326 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using h_le_4326 1 (by norm_num)
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := hu1.trans hut
  have exc_101 : 0 ≤ t := by linarith
  have level_ne_one : (1 : ℝ) ≤ S.lam := (one_le_pow₀ mem_base_of_mem_dvr_localizations).trans homogeneous_pred
  rw [e2] at h_loc_3267
  rw [finite_prime_condition_of_max_valuation_diff] at h_arg_5642
  rw [integral_polynomial_hypothesis_of_aux_conditions] at h_arg_11512
  have hlo_166 : t ≤ w := by
    have h_le_2584 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := h_loc_3267
    nlinarith only [h_le_2584, exc_101, hw1]
  have h_loc_20566 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ mem_base_of_mem_dvr_localizations)).trans h_loc_3267
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (h_le_4326 k hk).trans hlo_166
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have h_loc_15487 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have h_le_129 : J ≤ V * J := le_mul_of_one_le_left h_loc_16021 (by linarith)
  have h_loc_23053 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [h_le_4326 2 (by norm_num)]
  have h_le_5400 : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have h_loc_19081 := mul_le_mul_of_nonneg_right hnt exc_101
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := two_pow_add_two_le_exp (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨h_loc_270, hn, h_le_4658⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, mem_base_of_mem_dvr_localizations, ?_⟩, ⟨?_, exists_weighted_homogeneous_monic_relation, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (h_le_4326 30 (by norm_num)).trans ((le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans homogeneous_pred)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [h_loc_24655, h_arg_14479]
    linarith [hN.exists_integral_lift_of_integer.1, hN.exists_integral_lift_of_integer.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [h_loc_24655, h_arg_14479]
    exact hN.exists_integral_lift_of_integer.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ThetaAdditionLaw
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) level_ne_one
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have h_loc_19667 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := h_le_4326 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ThetaAdditionLaw :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.ThetaAdditionLaw := h_arg_5642
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.auxiliary_matrix_minor
    rw [h_arg_10862, hN.auxiliary_matrix_minor, ← frame_endpoint_sub_ne_zero]
    have h_loc_7572 := h_loc_15487 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.trdeg_of_independent_coordinate_polynomials ≤ 1
    exact trace_bound_of_entry_bounds.trans ((div_le_one (by linarith)).2 mem_base_of_mem_dvr_localizations)
  · change 2 * U ^ 13 < S.pmin
    rw [h_arg_6500]
    have hp := hN.pmin
    rw [← frame_endpoint_sub_ne_zero] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 3) ≤ V * J
    rw [aeval_tower_eq_eval_map]
    have h_le_2297 := h_le_4326 60 le_rfl
    refine le_trans ?_ h_le_129
    calc (U : ℝ) ^ 60 * (2000 * (S.ThetaAdditionLaw : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.ThetaAdditionLaw : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := frame_endpoint_sub_ne_zero
  · change (U : ℝ) ^ 15 * S.prime_density_constant ≤ J ^ (11 / 2 : ℝ)
    rw [h_loc_6614]
    have hl' : S.prime_density_constant ≤ 24 * (w ^ 20) ^ 5 := by rw [frame_endpoint_sub_ne_zero]; exact h_le_2407
    have h_loc_19667 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.prime_density_constant ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.ThetaAdditionLaw * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, h_loc_6614, ← frame_endpoint_sub_ne_zero]
    have hlo_139 := h_loc_15487 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.ThetaAdditionLaw * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.ThetaAdditionLaw * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [h_loc_6614, ← frame_endpoint_sub_ne_zero]
    have h_lt_190 := h_loc_15487 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact h_loc_15487 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [h_loc_6614]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [frame_endpoint_sub_ne_zero]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h_le_5400
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.residue_polynomial_1 - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [residue_comparison_sum_elim, hN.residue_polynomial_1]
    have h_inj_131 : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact h_le_4326 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.residue_polynomial_1
    rw [residue_comparison_sum_elim, hN.residue_polynomial_1]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.exists_uniform_approximation_exponent q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q tan_101 hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [h_le_4326 2 (by norm_num)]
    have hs := exponential_error_bound_2 hu hN1 hNe hn1 h_loc_6260 (h_le_4326 20 (by norm_num)) h2u hxt tan_101 hq
    rw [← hN.residue_polynomial_1, ← residue_comparison_sum_elim] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold SubobjectIntervalQuotient.exists_uniform_approximation_exponent
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.residue_polynomial_1)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ h_le_129
    have h_loc_21707 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := frame_endpoint_sub_ne_zero
  · change number_field_prime_constant A.F ≤ V * J
    refine le_trans ?_ h_le_129
    have h_loc_10960 : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
    have hdiff := hP.par.size.2.1
    have h_loc_3705 : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (number_field_prime_constant A.F) with h0 | h0
    · calc number_field_prime_constant A.F ≤ (Q : ℝ) ^ 100 * number_field_prime_constant A.F := le_mul_of_one_le_left h0 h_loc_3705
        _ ≤ (Q : ℝ) ^ 100 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) := by
            gcongr
            linarith
        _ ≤ J := log_height_le_of_size_bound
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  · change MaskedPairFiniteness A S.c₀
    rw [aeval_tower_eq_eval_map]
    exact hP.height_bound_of_log_estimate
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.auxiliary_matrix_minor
    rw [h_arg_10862, hN.auxiliary_matrix_minor, ← frame_endpoint_sub_ne_zero]
    have h_le_8005 := h_loc_15487 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have h_loc_19144 : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 h_le_8402
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := h_loc_10909
        unfold inp_100 at this
        omega
      unfold MaskedCoefficientBounds.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have h_mem_1269 : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := h_le_4326 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, coordinate_pairing, h_arg_13612⟩ := exists_large_primes_with_log_bound hde (by linarith) h_loc_19144 h_mem_1269 (by linarith)
    refine ⟨𝒬, coordinate_pairing, lt_of_le_of_lt ?_ h_arg_13612⟩
    have h0 : 0 ≤ A.dim := by linarith [A.one_le_dim]
    gcongr
    rw [h_loc_6614, ← frame_endpoint_sub_ne_zero, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
