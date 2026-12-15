import P.ExistsValuationAdaptedCoordinates_M37040
import P.ExistsNonzeroIdealElementLePlaceBounds_M97386
import P.IdealNormConditionHolds_M91635
import P.NumberFieldIdealConditionHolds_M75144
import P.HouseLeExpHeight_M84576

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Module IsDedekindDomain

namespace invariant_pair_family
variable {F : Type} [Field F] [NumberField F]

def relative_function_degree (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem valuation_le_exp_relative_degree (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((relative_function_degree v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem mem_ideal_pow_of_valuation_mul_le_one {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ relative_function_degree v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad] at hy
  unfold relative_function_degree
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with matrix_comparison_of_local_data | matrix_comparison_of_local_data
  · rw [Int.toNat_of_nonpos matrix_comparison_of_local_data]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg matrix_comparison_of_local_data.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem exists_integral_power_multiple {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((relative_function_degree v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases wed_100 : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((relative_function_degree v t + m - 1) / m)) ≤
            v.asIdeal ^ ((relative_function_degree v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((relative_function_degree v t + m - 1) / m)) wed_100)
        have hyv : y ∈ v.asIdeal ^ ((relative_function_degree v t + m - 1) / m) := hle hy
        have com_102 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at com_102
        have hq := Nat.div_add_mod (relative_function_degree v t + m - 1) m
        have hr := Nat.mod_lt (relative_function_degree v t + m - 1) (by omega : 0 < m)
        have hle : (relative_function_degree v t : ℤ) ≤ (m : ℤ) * (((relative_function_degree v t + m - 1) / m : ℕ) : ℤ) := by
          have : relative_function_degree v t ≤ m * ((relative_function_degree v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((relative_function_degree v t : ℕ) : ℤ) *
                WithZero.exp (-(((relative_function_degree v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (valuation_le_exp_relative_degree v t) (pow_le_pow_left' com_102 m)
          _ = WithZero.exp ((relative_function_degree v t : ℤ) - m * (((relative_function_degree v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v wed_100) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem finite_norm_product_le_exp (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ relative_function_degree v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * AbcStatement_1.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', h_arg_13827, height_ratio_le⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_arg_13827
  have h_loc_16767 : (a' : F) / (c' : F) = t := height_ratio_le
  have h_loc_1039 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have global_bound_of_local_estimates : (a' : F) = t * c' := by rw [← h_loc_16767]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, blo_104⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ne_150 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_4412 : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at blo_104; exact h_ne_150 blo_104
  have h_loc_14352 : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at blo_104; exact h_ne_150 blo_104
  have key : (S.inf fun v => v.asIdeal ^ relative_function_degree v t) = ∏ v ∈ S, v.asIdeal ^ relative_function_degree v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => relative_function_degree v t) (fun v => v) (fun _ _ _ _ h => h)
  have h_le_7274 : J ≤ ∏ v ∈ S, v.asIdeal ^ relative_function_degree v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => mem_ideal_pow_of_valuation_mul_le_one ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [blo_104]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ h_loc_1039; rw [hz', global_bound_of_local_estimates]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have h_ne_zero_231 : Ideal.absNorm J ≠ 0 := fun h => h_loc_4412 (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le h_le_7274
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ relative_function_degree v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_ne_zero_231) hdvd
  refine hle'.trans (le_of_eq ?_)
  have h_loc_13546 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_231
  have h_loc_18845 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_loc_14352 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : w_arith.F.log_residue_norm c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [blo_104, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold w_arith.F.log_residue_norm
    rw [← Real.log_mul h_loc_18845.ne' h_loc_13546.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have dimension_eq := w_arith.F.ideal_norm_condition_holds_1 F a' c' hc0
  rw [h_loc_16767, hnorm] at dimension_eq
  rw [← Real.exp_log h_loc_13546]; congr 1; linarith

theorem rounded_norm_product_bound (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((relative_function_degree v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ relative_function_degree v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (relative_function_degree v t + m - 1) m; omega)

theorem finrank_mul_log_residue_norm {y : 𝓞 F} (hy : y ≠ 0) :
    w_arith.F.log_residue_norm y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have definable_irreducible_chart_criterion : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold w_arith.F.log_residue_norm
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 definable_irreducible_chart_criterion) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem pol_103 {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have thr_100 : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have hlo_173 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have h_le_3771 : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul thr_100 hlo_173 (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem cone_condition_of_prime_windows {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (exc_101 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (AbcStatement_1.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have h_loc_21462 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lt_203 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_lt_203.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_le_6533 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, h_arg_14565⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [h_arg_14565] at h_le_6533 hY
  have h_le_8600 : w_arith.translated_modular_norm.number_field_log_bound F = 1 + Real.log |(discr F : ℝ)| := rfl
  have eval2_smul_of_is_homogeneous : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := finite_norm_product_le_exp S exc_101
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement_1.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have h_loc_15339 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_arg_12842⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((relative_function_degree v t + m - 1) / m) = b := ⟨_, rfl⟩
  have dedekind_bound_of_eliminant := rounded_norm_product_bound S t m
  rw [h_arg_12842] at dedekind_bound_of_eliminant
  have h_ne_zero_212 : Ideal.absNorm b ≠ 0 := by
    rw [← h_arg_12842, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_loc_15339 v)
  have hb : b ≠ ⊥ := fun h0 => h_ne_zero_212 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_arg_14565, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_loc_15339 v))).symm
  have h_loc_18338 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ relative_function_degree v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast dedekind_bound_of_eliminant
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_6100 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_loc_18338
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-w_arith.translated_modular_norm.number_field_log_bound F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have h_exists_120 : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-w_arith.translated_modular_norm.number_field_log_bound F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-w_arith.translated_modular_norm.number_field_log_bound F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, eval2_smul_of_is_homogeneous, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine h_le_6100.trans (Real.exp_le_exp.2 ?_)
    have spe_100 : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have shifted_commutator_sandwich_eq_zero : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left h_le_6533 h_loc_21462
    have mul_106 : (finrank ℚ F : ℝ) * (w_arith.translated_modular_norm.number_field_log_bound F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [h_le_8600]; linarith) (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, valuation_polynomial_data, hu0, huw⟩ :=
    w_arith.F.exists_nonzero_ideal_element_le_place_bounds F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) h_exists_120
  rw [← h_arg_12842] at valuation_polynomial_data
  obtain ⟨x, hx⟩ := exists_integral_power_multiple hm hS valuation_polynomial_data
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem infinite_place_power_estimate_1 {t : F} {m : ℕ} {L : ℝ} (height_pair_one : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (exc_101 : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (h_loc_21095 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - AbcStatement_1.ht t) ∧
      (finrank ℚ F : ℝ) * AbcStatement_1.ht t - finrank ℚ F ≤ w_arith.F.log_residue_norm x := by
  have eval2_smul_of_is_homogeneous : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero exc_101 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have h_ne_zero_226 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := w_arith.F.ideal_norm_condition_holds_1 F x (u ^ m) h_ne_zero_226
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have h_le_4652 : w_arith.F.log_residue_norm (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [finrank_mul_log_residue_norm h_ne_zero_226, ← hΛ, ← eval2_smul_of_is_homogeneous L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact h_loc_21095 w
  have h_ne_zero_861 : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_le_1172 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have h_loc_12662 : w_arith.F.log_residue_norm x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + w_arith.F.log_residue_norm (u ^ m) := by
    rw [finrank_mul_log_residue_norm hx0, finrank_mul_log_residue_norm h_ne_zero_226, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 exc_101).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (height_pair_one w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [eval2_smul_of_is_homogeneous, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end invariant_pair_family

open invariant_pair_family in
theorem invariant_pair_family_exists : invariant_pair_family := by
  intro d m F _ _ S t Y hd hm height_pair_one hS hY
  subst hd
  have h_loc_21462 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lt_203 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_lt_203.ne'
  have h_loc_14677 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := height_pair_one w.embedding; rwa [w.norm_embedding_eq] at this
  have exc_101 : t ≠ 0 := by
    intro h0
    have := h_loc_14677 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_le_6533 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have h_le_6454 : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have h_loc_13304 : 0 ≤ Y := by linarith
  have hh : 0 ≤ AbcStatement_1.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, h_loc_21095⟩ := cone_condition_of_prime_windows exc_101 hm hS hY
  obtain ⟨h_le_5632, h_loc_20391⟩ := infinite_place_power_estimate_1 h_loc_14677 exc_101 hu0 hx h_loc_21095
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement_1.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at h_loc_21095 h_le_5632
  have h_lt_325 : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero exc_101 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (h_loc_21095 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have h_loc_23710 : w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ L := w_arith.F.height_le_of_infinite_places x L h_lt_325 hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (h_loc_21095 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have h_loc_8896 : w_arith.translated_modular_norm.lie_hom_of_commutator u ≤ L / m := w_arith.F.height_le_of_infinite_places u _ (div_nonneg h_lt_325 h_lt_203.le) hwu
  have h_loc_15921 : (m : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator u ≤ L := by
    have := mul_le_mul_of_nonneg_left h_loc_8896 h_lt_203.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨exists_preimage_of_mem_degree_zero, h_ne_zero_861⟩ : ∃ exists_preimage_of_mem_degree_zero : Ideal (𝓞 F), Ideal.span {x, u ^ m} = exists_preimage_of_mem_degree_zero := ⟨_, rfl⟩
  rw [h_ne_zero_861] at h_le_5632
  have h_ne_180 : exists_preimage_of_mem_degree_zero ≠ ⊥ := by
    intro h0
    have : x ∈ exists_preimage_of_mem_degree_zero := h_ne_zero_861 ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_ne_zero_411 : Ideal.absNorm exists_preimage_of_mem_degree_zero ≠ 0 := fun h0 => h_ne_180 (Ideal.absNorm_eq_zero_iff.1 h0)
  have h_loc_10217 : (0 : ℝ) < Ideal.absNorm exists_preimage_of_mem_degree_zero := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_411
  have h_loc_23812 : Real.log (Ideal.absNorm exists_preimage_of_mem_degree_zero : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - AbcStatement_1.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have h_loc_5846 : (((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℤ) : F) := by push_cast; rfl
  have h_loc_18973 : house ((((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F)) : F) = Ideal.absNorm exists_preimage_of_mem_degree_zero := by
    rw [h_loc_5846, house_intCast]; simp
  have hmem : ((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : exists_preimage_of_mem_degree_zero ≤ Ideal.span {u, x} := by
      rw [← h_ne_zero_861, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem exists_preimage_of_mem_degree_zero)
  have h_loc_22842 : Y ≤ m * Y := le_mul_of_one_le_left h_loc_13304 hm1
  have h_le_5311 : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (AbcStatement_1.ht t + 2 * m * Y) :=
    (w_arith.D.ArithmeticCoordinateBounds.house_le_exp_height x).trans (Real.exp_le_exp.2 (by linarith))
  have h_loc_9044 : house (u : F) ≤ Real.exp (AbcStatement_1.ht t + 2 * (2 * m * Y)) := by
    refine (w_arith.D.ArithmeticCoordinateBounds.house_le_exp_height u).trans (Real.exp_le_exp.2 ?_)
    have finite_prime_condition_of_max_valuation_diff : L / m = AbcStatement_1.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have integral_polynomial_hypothesis_of_aux_conditions : AbcStatement_1.ht t / m ≤ AbcStatement_1.ht t := div_le_self hh hm1
    linarith
  have h_le_3312 : house (((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [h_loc_18973, ← Real.exp_log h_loc_10217]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have h_loc_24159 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have h_le_3333 : Real.exp (finrank ℚ F * AbcStatement_1.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log h_loc_24159]; exact Real.exp_le_exp.2 (by unfold w_arith.F.log_residue_norm at h_loc_20391; linarith)
  have mul_map_div_of_fixed : w_arith.F.log_residue_norm x ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ x) := by
    unfold w_arith.F.log_residue_norm w_arith.derivation_finset_prod; exact Real.log_le_log h_loc_24159 (le_max_right _ _)
  obtain ⟨u₁, finite_index_system_data, hrel, hu₂, hu₁⟩ :=
    w_arith.D.ArithmeticCoordinateBounds.integral_quotient_house_bound x u _ hx0 hh h_le_5311 hxh h_loc_9044 h_le_3312 h_le_3333 hmem
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := pol_103 h_loc_21462 hm1
  have h_le_3802 : w_arith.translated_modular_norm.lie_hom_of_commutator ((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm exists_preimage_of_mem_degree_zero : ℝ) := by
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    rw [h_loc_18973, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_ne_zero_411)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) h_loc_21462
    exact mul_le_mul_of_nonneg_right (this.trans c1) h_loc_13304
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 h_loc_13304; linarith
  have h_mem_2364 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right curve_point_vanishing_of_fiber_hypotheses h_loc_13304; linarith
  have h_loc_15306 : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 h_loc_13304
  have valuation_condition_of_analytic_hypotheses : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have prime_measure_eq_4 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, finite_index_system_data, ((Ideal.absNorm exists_preimage_of_mem_degree_zero : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [h_loc_5846, map_zero] at this
    exact h_ne_zero_411 (by exact_mod_cast this)
  · linarith
  · linarith
  · have := w_arith.D.ArithmeticCoordinateBounds.generator_bound_of_house_le u₁ (by linarith) hu₁; linarith
  · have := w_arith.D.ArithmeticCoordinateBounds.generator_bound_of_house_le finite_index_system_data (by linarith) hu₂; linarith
  · rw [h_le_3802]; linarith
  · linarith

end w_arith.IntegralPoints_1
