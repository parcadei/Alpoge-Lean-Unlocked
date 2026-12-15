module
public import P.DivisibilityScaleBound_M95805
public import P.ExistsUniformPrimeGrowthBound_M32319
public import P.UltrascaleProfileEstimate_M07908
public import P.AdmissibleScaleOfLe_M44134

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem finite_ball_estimate {n m : ℕ} {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : nonnegative_function_family_bound m a) (harnack_imaginary_part : ∀ j μ, a j μ ≤ 1) (hon : g.is_ball_bound a) :
    nonnegative_function_family_bound m (fun j μ => f (a j μ)) ∧ nonnegative_function_family_bound n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.is_ball_bound (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : nonnegative_function_family_bound m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (harnack_imaginary_part j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem exists_dyadic_between {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem exists_divisor_in_interval {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_dyadic_between hX
  push_cast at h
  have h_loc_12507 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast val_151, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have h_ne_zero_861 : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses h_ne_zero_861
      _ ≤ 2 ^ e' := h

private theorem small_rpow_le_quarter {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have adj_101 : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, h_arg_1444⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← h_arg_1444]
  have hx0 : 0 ≤ x := h_arg_1444 ▸ Real.rpow_nonneg adj_101 _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [h_arg_1444, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]
    norm_num
  have h_le_4468 : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem modular_scale_error_eq (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g → AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.InvariantPairApproximation sc q' a) (J' : w.InvariantPairApproximation sc q' fun m μ => a m μ - 1 / 2),
      SquareCornerBounds (global_bound_of_projective_image (1 / 2) J.toEquivariantApproximation.toInv_100) J'.toEquivariantApproximation.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  obtain ⟨cH, hH⟩ := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.divisibility_scale_bound
  obtain ⟨cG, hG⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound h_mem_412
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate h_mem_412 ce
  obtain ⟨cc, hcF, h_arg_1086, hlo_156⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have combine_polynomial_atlases : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW hco_100 h_loc_22471 he a m hm ha harnack_imaginary_part hon l L h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad h_mem_156 q q' _ _ h_arg_2474 h_loc_18293 exh_100 h_arg_8437 J J'
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 ≤ sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_2001 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101 h_le_1699
  have h_lt_228 := rational_ultrascale_bounds sc
  have h_le_4706 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_lt_528 : 0 ≤ sc.Y ^ sc.n := by linarith
  have h_lt_248 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have h_loc_17531 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_5769 : 0 ≤ Real.log q' := Real.log_nonneg h_loc_17531
  have hlq : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_loc_18716 := small_rpow_le_quarter h_loc_22471.1
  have h_loc_3603 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_4172 : Real.log q' ≤ sc.T / 4 := by linarith
  have h_le_5986 : Real.log q ≤ sc.T := by linarith
  have h_le_7880 : Real.log q' ≤ sc.T := by linarith
  have h_loc_19006 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul h_lt_248 (pow_le_pow_left₀ adj_101 h_le_2001 cc) (by positivity) h_lt_528
      _ ≤ q' := h_arg_8437
  have h_ne_zero_1243 : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ pol_110 hlo_156
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := h_loc_19006
  have h_loc_10235 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110)
    linarith
  have h_loc_15590 : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have h_loc_4483 : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_loc_15590]; exact le_mul_of_one_le_left (by linarith) tangent_size_one_of_height_axioms
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_loc_15590]; exact mul_le_mul_of_nonneg_left h_ne_zero_1243 (by linarith)
  have h_loc_20140 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_15590, Real.log_mul (lt_of_lt_of_le one_pos tangent_size_one_of_height_axioms).ne' (lt_of_lt_of_le one_pos h_loc_17531).ne']
    linarith
  have h_loc_13767 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have h_loc_23296 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], nonnegative_function_family_bound sc.n b → g.is_ball_bound b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.InvariantPairApproximation sc Q b) := by
    intro b Q _ hb hbt hb1 hQ h_le_4437
    exact hF w sc g (admissible_scale_of_le hcF hW) ((pow_le_pow_right₀ h_mem_2083 hcF).trans hco_100) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hcF) h_lt_528).trans (h_arg_8437.trans hQ)) h_le_4437
  have h_loc_2892 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], nonnegative_function_family_bound m b → (∀ j μ, b j μ ≤ 1) →
      g.is_ball_bound b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc Q b, ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro b Q _ hb hb1 hbt hbw hQ h_le_4437
    exact hG w sc g hR ((pow_le_pow_right₀ h_mem_2083 combine_polynomial_atlases).trans hco_100) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L h_loc_18130 (by exact_mod_cast parabolic_lie_automorphism_exp_of_nilpotent_ad) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) h_le_4437
  have h_loc_4496 : nonnegative_function_family_bound sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨h_arg_6802, h_arg_13894, h_arg_9757, h_arg_2913, h_arg_11991⟩ := finite_ball_estimate (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha harnack_imaginary_part hon
  obtain ⟨-, h_arg_8153, h_arg_11437, h_arg_4170, -⟩ := finite_ball_estimate (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha harnack_imaginary_part hon
  have h_loc_9827 : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨h_arg_5357, h_arg_9869, h_arg_7481, h_arg_5874, h_arg_13273⟩ := finite_ball_estimate (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) h_loc_9827
    hm ha harnack_imaginary_part hon
  have h_loc_9675 : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ pol_110)
  have h_loc_13743 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ pol_110 h_arg_1086
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have abv_100 : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left abv_100 (by positivity)
      _ ≤ q' := h_loc_19006
  obtain ⟨d, has_matrix_derivative_at_ratio, hdi_100, h_mem_1673, h_le_1245⟩ := exists_divisor_in_interval h_arg_2474 hX1 (one_le_pow₀ pol_110) h_loc_13743
  have : NeZero d := ⟨has_matrix_derivative_at_ratio.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have h_loc_9133 : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)) h_le_1245
  have h_loc_23795 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := h_mem_1673.trans h_loc_9133
  have h_le_6383 : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast has_matrix_derivative_at_ratio) h_loc_9133).trans h_le_4172
  have h_loc_13253 : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i :=
    fun j μ h => h_mem_156 j μ (h_arg_11991 j μ h)
  have h_loc_3631 : Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [h_loc_9675]
    exact h_loc_23296 _ q h_arg_9869 h_arg_5874 h_arg_7481 h_loc_10235 h_le_5986
  have h_exists_29 : ∃ ζ : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    rw [h_loc_9675]
    exact h_loc_2892 _ q' h_arg_5357 h_arg_7481 h_arg_5874 (fun j μ h => h_mem_156 j μ (h_arg_13273 j μ h)) h_loc_23795 h_le_4172
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) h_loc_22471 (by norm_num) hdi_100 h_le_1245
    h_loc_18293 h_loc_3603 (h_loc_23296 a q h_loc_4496 hon harnack_imaginary_part h_loc_10235 h_le_5986) (h_loc_23296 _ q h_arg_13894 h_arg_2913 h_arg_9757 h_loc_10235 h_le_5986)
    (h_loc_23296 _ q h_arg_8153 h_arg_4170 h_arg_11437 h_loc_10235 h_le_5986) (h_loc_2892 _ d h_arg_6802 h_arg_9757 h_arg_2913 h_loc_13253 h_mem_1673 h_le_6383)
    (Q₂ := q * q') hQ₂ h_loc_20140 (h_loc_23296 a (q * q') h_loc_4496 hon harnack_imaginary_part h_loc_4483 h_loc_13767)
    (h_loc_23296 _ (q * q') h_arg_13894 h_arg_2913 h_arg_9757 h_loc_4483 h_loc_13767) h_loc_3631 h_exists_29
    (h_loc_23296 _ q' h_arg_13894 h_arg_2913 h_arg_9757 le_rfl h_le_7880) J J'

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales
