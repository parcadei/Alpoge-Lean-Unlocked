module
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularLog

open com_125

theorem sum_log_prime_divisors_le_1 (A : Finset Nat.Primes) {d : ℤ} (hd : d ≠ 0) :
    ∑ P ∈ A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) ≤ Real.log |(d : ℝ)| := by
  classical
  set B := A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d)
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hsub : B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩ ⊆ d.natAbs.primeFactors := by
    intro p hp
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    have h_loc_13041 : ((P : ℕ) : ℤ) ∣ d := (Finset.mem_filter.mp hP).2
    exact Nat.mem_primeFactors.mpr ⟨P.2, Int.natCast_dvd.mp h_loc_13041, hn⟩
  have h1 : ∑ P ∈ B, Real.log (P : ℕ) ≤ ∑ p ∈ d.natAbs.primeFactors, Real.log p := by
    have e : ∑ p ∈ B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩, Real.log (p : ℝ)
        = ∑ P ∈ B, Real.log ((P : ℕ) : ℝ) := Finset.sum_map _ _ _
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ d.natAbs.primeFactors, Real.log p = Real.log ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h3 : ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) ≤ |(d : ℝ)| := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd d.natAbs)
    have habs : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs]; exact_mod_cast hle
  have hpos : (0 : ℝ) < ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc ∑ P ∈ B, Real.log (P : ℕ) ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.log |(d : ℝ)| := Real.log_le_log hpos h3

theorem polynomial_height_scale_bound (ω : indexed_polynomial_family_parameter_condition) (c₁ : ℕ) {T H : ℝ} {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective ν)
    (s : ℤ) (hs : ∀ u, s ≠ ν u) (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ ((1 : ℝ) / 100)) (hH : 1 ≤ H)
    (h_le_6254 : Real.log H ≤ T ^ ((1 : ℝ) / 100)) (hν : ∀ u, (|ν u| : ℝ) ≤ H) (h_le_8393 : (|s| : ℝ) ≤ H)
    (hΛ : T ^ (c₁ + 2) ≤ ω.Λ) :
    ω.hol_101 (T ^ c₁)⁻¹ fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (ν v : ZMod P) ≠ (s : ZMod P) := by
  classical
  set encard_bounded_polynomial_pairs_le : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2) with h_le_1890
  set f : Nat.Primes → ℝ := fun P =>
    (∑ p ∈ encard_bounded_polynomial_pairs_le, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) +
      ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 with hf
  have eq_zero_of_rat_mul_integral : ∀ P, 0 ≤ f P := fun P => by
    simp only [hf]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have h_loc_12261 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hdiff : ∀ d : ℤ, d ≠ 0 → |(d : ℝ)| ≤ 2 * H →
      ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log (2 * H) := by
    intro d hd h_le_6266
    have hd' : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    calc ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ)
        = ∑ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
      _ ≤ Real.log |(d : ℝ)| := sum_log_prime_divisors_le_1 ω.S hd
      _ ≤ Real.log (2 * H) := Real.log_le_log hd' h_le_6266
  have hνs : ∀ u v, |((ν u - ν v : ℤ) : ℝ)| ≤ 2 * H := fun u v => by
    push_cast
    have := abs_sub (ν u : ℝ) (ν v); have := hν u; have := hν v; linarith
  have h_le_951 : ∀ u, |((s - ν u : ℤ) : ℝ)| ≤ 2 * H := fun u => by
    push_cast
    have := abs_sub (s : ℝ) (ν u); have := hν u; linarith
  have hB : ∑ P ∈ ω.S, f P * Real.log (P : ℕ) ≤ ((k : ℝ) ^ 2 + k) * Real.log (2 * H) := by
    simp only [hf, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := ω.S) (t := encard_bounded_polynomial_pairs_le), Finset.sum_comm (s := ω.S) (t := Finset.univ)]
    have hpc : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : encard_bounded_polynomial_pairs_le.card ≤ k * k := by
        calc encard_bounded_polynomial_pairs_le.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp
      rw [sq]; exact_mod_cast this
    have e1 : ∑ p ∈ encard_bounded_polynomial_pairs_le, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) ^ 2 * Real.log (2 * H) := by
      calc _ ≤ ∑ _p ∈ encard_bounded_polynomial_pairs_le, Real.log (2 * H) := Finset.sum_le_sum fun p hp => by
            refine hdiff _ ?_ (hνs _ _)
            have eva_108 : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            exact sub_ne_zero.mpr (hinj.ne eva_108)
        _ = encard_bounded_polynomial_pairs_le.card * Real.log (2 * H) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpc h_loc_12261
    have e2 : ∑ u : Fin k, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) * Real.log (2 * H) := by
      calc _ ≤ ∑ _u : Fin k, Real.log (2 * H) :=
            Finset.sum_le_sum fun u _ => hdiff _ (sub_ne_zero.mpr (hs u)) (h_le_951 u)
        _ = _ := by simp
    linarith
  have hM := ω.weighted_markov_bound f eq_zero_of_rat_mul_integral one_pos hB
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM ?_ ?_
  ·
    set t : ℝ := T ^ ((1 : ℝ) / 100) with ht
    have adj_101 : (0 : ℝ) < T := by linarith
    have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
    have h_loc_7220 : t ^ (100 : ℕ) = T := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have height_affine_pair_le : t ^ (3 : ℕ) ≤ T := by
      rw [← h_loc_7220]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlH : Real.log (2 * H) ≤ 2 * t := by
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h_le_515 : (k : ℝ) ^ 2 + k ≤ 2 * t ^ 2 := by nlinarith
    have h_loc_22652 : ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := by
      calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ (2 * t ^ 2) * (2 * t) :=
            mul_le_mul h_le_515 hlH h_loc_12261 (by positivity)
        _ = 4 * t ^ (3 : ℕ) := by ring
        _ ≤ 4 * T := by linarith
        _ ≤ T ^ 2 := by nlinarith
    have hme_102 : (0 : ℝ) < T ^ c₁ := pow_pos adj_101 _
    rw [one_mul, div_le_iff₀ ω.lambda_pos]
    calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := h_loc_22652
      _ = (T ^ c₁)⁻¹ * T ^ (c₁ + 2) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * ω.Λ := mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr hme_102.le)
  ·
    intro P _ hP
    have h_loc_17797 : ∀ p ∈ encard_bounded_polynomial_pairs_le, ¬ ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 := by
      intro p hp h_loc_17015
      have h1 : (1 : ℝ) ≤ ∑ p ∈ encard_bounded_polynomial_pairs_le, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun p : Fin k × Fin k => if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) hp
        simpa [h_loc_17015] using this
      have h2 : (0 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    have h_loc_4651 : ∀ u, ¬ ((P : ℕ) : ℤ) ∣ s - ν u := by
      intro u h_loc_17015
      have h1 : (1 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun u : Fin k => if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ u)
        simpa [h_loc_17015] using this
      have h2 : (0 : ℝ) ≤ ∑ p ∈ encard_bounded_polynomial_pairs_le, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    refine ⟨fun u v huv => ?_, fun v wed_100 => ?_⟩
    · by_contra eva_108
      have h_loc_17015 : ((P : ℕ) : ℤ) ∣ ν v - ν u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp huv
      exact h_loc_17797 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eva_108⟩) (by
        have := dvd_neg.mpr h_loc_17015; simpa using this)
    · exact h_loc_4651 v ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp wed_100)

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularLog
