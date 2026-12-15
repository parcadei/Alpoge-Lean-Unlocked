module
public import P.IdealHeightCondition_M76318

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement_1 UniqueFactorizationMonoid

private lemma card_le_nat_degree_prod (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have height_bound_prod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero height_bound_prod]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma card_normalized_factors_le_degree (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := card_le_nat_degree_prod (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma mem_normalized_factors_of_monic {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, h_loc_20502⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm h_loc_20502]
  exact Multiset.mem_toFinset.mpr hq

private lemma height_sub_le_1 {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma height_int_cast_le_log (hR : root_height_bound_of_coeff_bound) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (succ_add_basis_allowance 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have h_le_5311 : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans h_le_5311
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma exists_extension_with_root_of_unity (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma exists_threshold_for_log_and_power (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (framed_iteration_bound C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), uniform_iteration_bound C s J :=
    ⟨_, rfl⟩
  have hT : (framed_iteration_bound C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, framed_iteration_bound]; push_cast; ring
  rw [hT] at hY
  have h_loc_2275 : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have h_le_6500 : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have h_le_5584 : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h_lt_1171 : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  h_lt_1171]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have exc_100 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h_loc_1392 : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := h_le_5584
  · have hJY : ((J : ℝ) + 1) ^ (2 * (a + 1)) ≤ Y := by
      have : (0 : ℝ) ≤ 3 ^ N := by positivity
      linarith
    have h1 : (((J : ℝ) + 1) ^ (2 * (a + 1))) ^ (1 / ((a : ℝ) + 1) / 2) ≤
        Y ^ (1 / ((a : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hJY (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have he : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a : ℝ) + 1) / 2) = 1 := by
      push_cast; field_simp
    rw [he, Real.rpow_one] at h1
    linarith

theorem number_field_ideal_estimate_1 : number_field_norm_condition_4 := by
  intro C h_arg_7565 h_loc_14932 h_arg_11027 hRoot h_le_7493 r A a J Y hY f u v D m eq_zero_of_rat_mul_integral hfr h_loc_16179 h_loc_9115 hm com_102
  obtain ⟨h_le_5311, hL, hPJ⟩ := exists_threshold_for_log_and_power C r a J Y hY
  obtain ⟨η, h_arg_14563⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← h_arg_14563] at hPJ ⊢
  have hη : 0 < η := by rw [h_arg_14563]; positivity
  obtain ⟨c, h_arg_12545⟩ : ∃ c : ℝ, c = succ_add_basis_allowance r A := ⟨_, rfl⟩
  obtain ⟨c₁, h_arg_12230⟩ : ∃ c : ℝ, c = succ_add_basis_allowance 1 2 := ⟨_, rfl⟩
  obtain ⟨c', h_arg_2002⟩ : ∃ c : ℝ, c = twice_rank_sq_mul_augmented_bound r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := height_int_cast_le_log hRoot
  have hc' := h_le_7493 r A
  rw [← h_arg_12545] at hc
  rw [← h_arg_12230] at hc₁
  rw [← h_arg_2002] at hc'
  have hc0 : 0 ≤ c := by rw [h_arg_12545]; positivity
  have h_ne_zero_390 : 0 ≤ c₁ := by rw [h_arg_12230]; positivity
  have h_ne_zero_1184 : 0 ≤ c' := by rw [h_arg_2002]; positivity
  obtain ⟨j₁, h_arg_2656⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (succ_add_basis_allowance r A + succ_add_basis_allowance 1 2) + twice_rank_sq_mul_augmented_bound r A + 1) := ⟨_, rfl⟩
  have h_loc_16384 : scaled_auxiliary_rank_bound r A a = r * j₁ := by rw [h_arg_2656]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [h_arg_2656, h_arg_14563, h_arg_12545, h_arg_12230, h_arg_2002]
    push_cast
    field_simp
  rw [h_loc_16384]
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have h_lt_1171 : 0 < Y := by linarith
  have h_lt_325 : 0 < log Y := log_pos (by linarith)
  have h_le_110 : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow h_lt_1171 _
  have h_loc_9543 : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr eq_zero_of_rat_mul_integral
  have exists_weighted_homogeneous_monic_relation : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (card_normalized_factors_le_degree _ h_loc_9543).trans exists_weighted_homogeneous_monic_relation
  have h_loc_19714 : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨h_loc_702, p, hp, hpP, h_loc_2611, hp2⟩ := hS i hi
    have mat_106 : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_loc_2611 (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, h_loc_18451⟩ :=
      h_loc_14932 f (m + i) p hp mat_106 hp1 (com_102 i (mem_range.mp h_loc_702))
    exact ⟨g, mem_normalized_factors_of_monic h_loc_9543 hgm hgi hgd, p, hp, hpP, h_loc_2611, hp2, hgm,
      hgi, hgd, h_loc_18451⟩
  choose! invariant_eq_prod_one_sub_sq h_le_7478 h_mem_588 using h_loc_19714
  obtain ⟨g, I, hIS, h_integrable_83, h_loc_6318⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, invariant_eq_prod_one_sub_sq i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h_le_7478
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h_loc_6318)
  obtain ⟨-, -, -, -, -, -, h_arg_23, h_arg_444, -⟩ := h_mem_588 i₀ (hIS hi₀)
  rw [h_integrable_83 i₀ hi₀] at h_arg_23 h_arg_444
  obtain ⟨K, _, _, α, h_loc_3217, htop⟩ := exists_extension_with_root_of_unity g h_arg_23
  have h_loc_10515 : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := h_arg_444
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, h_loc_3217, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α h_loc_3217) h_arg_23.ne_zero).trans
      ((natDegree_le_of_dvd h_arg_444 h_loc_9543).trans exists_weighted_homogeneous_monic_relation)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply com_102 i hi
    have h_loc_5862 : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := h_loc_10515
    rw [h_loc_5862, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have h_loc_21518 : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, h_loc_2611, hp2, -, -, -, hw⟩ := h_mem_588 i (hIS hi)
    rw [h_integrable_83 i hi] at hw
    obtain ⟨w, hlo_148, hwv⟩ := hw K α h_loc_3217
    refine ⟨p, w, hp, hpP.le, hlo_148, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact h_arg_7565 K α f u v D (m + i) p hp h_loc_10515 h_loc_9115 h_loc_2611 hp2 w hlo_148 hwv
  have h_loc_8295 := h_arg_11027 (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi h_loc_21518
  have h_loc_12088 := hc K α f Y h_le_5311 eq_zero_of_rat_mul_integral hfr h_loc_16179 h_loc_10515
  have h_loc_7104 := hc₁ K m Y h_le_5311 hm
  have hdisc := hc' K α f Y h_le_5311 eq_zero_of_rat_mul_integral hfr h_loc_16179 h_loc_10515 htop
  have h_loc_4127 := height_sub_le_1 α (m : K)
  have hCs : (uniform_iteration_bound C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) :=
    single_le_sum (f := fun s => (uniform_iteration_bound C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [h_le_110] at h_loc_8295
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have h_loc_8813 : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast h_loc_6318
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with h_arg_579
  have hs0 : 1 ≤ s := by rw [h_arg_579]; exact_mod_cast hs1
  have h_lt_54 : s ≤ r := by rw [h_arg_579]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans h_lt_54
  set L := log Y with h_loc_21268
  have h_le_1544 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have mem_of_coeff_mem : 0 ≤ ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have h_loc_5194 : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (uniform_iteration_bound C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := h_loc_8295
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have first_period_eq : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) h_lt_325.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right h_lt_54 first_period_eq)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg h_ne_zero_1184 h_lt_325.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right h_loc_8813 (by positivity)
  have abv_100 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj h_lt_325.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have h_le_7100 : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (uniform_iteration_bound C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have h_loc_9582 : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have h_loc_102 : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have hlo_156 : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end Corollaries_1.power_nonresonance
