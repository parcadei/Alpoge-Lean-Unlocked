module
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height Module IsDedekindDomain

section number_field_zeta_condition

variable {K : Type} [Field K] [NumberField K]

private lemma log_height_nat_cast_le_finrank_mul_log_1 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma log_height_int_le_of_abs_le (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using log_height_nat_cast_le_finrank_mul_log_1 (K := K) c.natAbs

private lemma log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma log_height_rat_cast_le (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := log_height_int_le_of_abs_le (K := K) c.num
  have h2 := log_height_int_le_of_abs_le (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_nat_mono (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_nat_mono (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma log_height_aeval_le_of_total_degree_le (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact log_height_rat_cast_le _

private lemma log_height_eval_le_support_bound {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact log_height_int_le_of_abs_le _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma affine_log_height_le {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end number_field_zeta_condition

section Primes

private lemma sum_log_prime_factors_le {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_nat_mono (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sum_union_le_of_nonneg {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma sum_bi_union_le {α : Type} [DecidableEq α] (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def exceptional_prime_indices (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma nat_denominator_ne_zero_1 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma sum_log_exceptional_primes_le (β : K) :
    ∑ q ∈ exceptional_prime_indices β, Real.log q ≤ logHeight₁ β := by
  have h0 := nat_denominator_ne_zero_1 β
  refine (sum_log_prime_factors_le h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma nat_cast_not_mem_prime_of_not_dvd (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma valuation_le_one_of_integral_mul (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (nat_cast_not_mem_prime_of_not_dvd w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma valuation_le_one_outside_exceptional_primes (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (h_mem_1460 : q ∉ exceptional_prime_indices β) :
    w.valuation K β ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_mem_1460 (Nat.mem_primeFactors.2 ⟨hq, h, nat_denominator_ne_zero_1 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma valuation_map_le_one_outside_exceptional_primes {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (h_mem_1460 : q ∉ exceptional_prime_indices β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_mem_1460 (Nat.mem_primeFactors.2 ⟨hq, h, nat_denominator_ne_zero_1 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma valuation_eq_one_of_inv_le (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Main

private lemma log_height_le_of_coordinate_bounds {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B Int_101 : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ Int_101) (hB : 0 ≤ B) (hBc : 0 ≤ Int_101) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (Int_101 + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have exh_100 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (log_height_aeval_le_of_total_degree_le p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have h_loc_5629 : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (Int_101 + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ Int_101 + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := log_height_nat_cast_le_finrank_mul_log_1 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have h_loc_10794 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) has_matrix_derivative_at_ratio
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (Int_101 + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (Int_101 + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (Int_101 + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma weighted_sum_growth_bound {w d T P C' eta_100 : ℝ} (hw : 0 ≤ w) (h_loc_18223 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ eta_100) :
    w * eta_100 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + eta_100) + d * (w * (P * T))) ≤
      w * ((eta_100 + (d + 1) * (2 * (C' * (d * P + 1) + eta_100) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans h_loc_18223
  have h_le_7061 : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * eta_100 ≤ w * (eta_100 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right h_loc_18223 h_le_7061
    linarith
  have spe_100 : 2 * w * (C' * (w * (P * T) + 1) + eta_100) ≤ 2 * w * (C' * ((d * P + 1) * T) + eta_100 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left (add_le_add_left spe_100 (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have integral_polynomial_hypothesis_of_aux_conditions : w * (eta_100 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      eta_100 * T)) = w * ((eta_100 + (d + 1) * (2 * (C' * (d * P + 1) + eta_100) + d * P)) * T) := by ring
  have eval_zero_combination_eq_sq : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + eta_100) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + eta_100)) := by ring
  linarith

private lemma weighted_linear_bound {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma log_add_weighted_terms_le {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (h_le_675 : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' h_le_675) hN
  have t2 := mul_le_mul_of_nonneg_right hw h_le_675
  linarith

theorem dedekind_extension_condition_30 : dedekind_uniform_bound_3 := by
  intro h_loc_15655 𝒞 g d PrimitiveIdempotentData C₀ a₀ α
  obtain ⟨ConvexCoordinateChart, h_loc_18780⟩ := h_loc_15655 d
  obtain ⟨P, hP, h_loc_8472⟩ : ∃ P : ℝ, 0 ≤ P ∧ C₀ ≤ P :=
    ⟨max C₀ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C', hC', h_arg_10036⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ConvexCoordinateChart ≤ C' :=
    ⟨max ConvexCoordinateChart 0, le_max_right _ _, le_max_left _ _⟩
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [has_matrix_derivative_at_ratio])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  have hK2 : ∀ f, 0 ≤ ∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ) := fun f =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hKf : ∀ f, 0 ≤ (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P := fun f =>
    add_nonneg (hK1 f) (mul_nonneg (hK2 f) hP)
  obtain ⟨h_loc_16890, h_le_4083, h_loc_7088⟩ : ∃ h_loc_16890 : ℝ, 0 ≤ h_loc_16890 ∧ ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ h_loc_16890 :=
    ⟨_, Finset.sum_nonneg fun f _ => hKf f,
      fun f => Finset.single_le_sum (fun f _ => hKf f) (Finset.mem_univ f)⟩
  obtain ⟨MultiplicativeBifiltration, h_loc_13737, h_arg_4975⟩ : ∃ MultiplicativeBifiltration : ℝ, 0 ≤ MultiplicativeBifiltration ∧ Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) = MultiplicativeBifiltration :=
    ⟨Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P),
      add_nonneg hlg (mul_nonneg (by linarith only [has_matrix_derivative_at_ratio]) (add_nonneg (mul_nonneg zero_le_two
        (add_nonneg (mul_nonneg hC' (add_nonneg (mul_nonneg has_matrix_derivative_at_ratio hP) zero_le_one)) hlg))
        (mul_nonneg has_matrix_derivative_at_ratio hP))), rfl⟩
  obtain ⟨A, h_loc_6093, h_le_2810, h_le_8619⟩ : ∃ A : ℝ, P ≤ A ∧ h_loc_16890 ≤ A ∧ MultiplicativeBifiltration ≤ A :=
    ⟨P + h_loc_16890 + MultiplicativeBifiltration, by linarith only [h_le_4083, h_loc_13737], by linarith only [hP, h_loc_13737],
      by linarith only [hP, h_le_4083]⟩
  have hA : 0 ≤ A := hP.trans h_loc_6093
  refine ⟨P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2), ?_⟩
  intro L L' _ _ _ _ _ t y D n hlo_168 hvalid hbdd h_loc_6734 h_loc_3150 hx hG hn h_le_4945
  classical
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize h_arg_14208 : number_field_family_height t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [blo_104, h_arg_14208]
  have adj_101 : 0 ≤ T := by linarith only [hT]
  have h_le_675 : 0 ≤ A * T := mul_nonneg hA adj_101
  have h_le_7061 : 0 ≤ P * T := mul_nonneg hP adj_101
  have h_le_1620 : finrank ℚ L' ≤ d := hlo_168.1
  have h_le_1649 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have h_loc_18223 : finrank ℚ L ≤ d := h_le_1649.trans h_le_1620
  have h_loc_2690 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_le_1620
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_loc_18223
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have h_le_822 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right h_loc_8472 adj_101
  have h_loc_9761 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_6093 adj_101) hw'
  have hxH : ∀ v, logHeight₁ (D.exi_109 t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    affine_log_height_le ((hx v).trans h_le_822)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := affine_log_height_le (hG.trans h_le_822)
  have h_le_8514 : logHeight₁ D.exists_rational_intertwiner_of_weight_vanishing ≤ finrank ℚ L * (P * T) :=
    affine_log_height_le (h_loc_3150.trans h_le_822)
  have h_le_6042 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.exi_109 t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (log_height_eval_le_support_bound (𝒞.W f) (D.exi_109 t y) _ hxH).trans
      (weighted_linear_bound hw' (hK1 f) hT ((h_loc_7088 f).trans h_le_2810))
  have h_loc_16179 : ∀ k, logHeight₁ ((minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (h_loc_18780 L h_loc_18223 D.exists_rational_intertwiner_of_weight_vanishing hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    have h0 : 0 ≤ logHeight₁ D.exists_rational_intertwiner_of_weight_vanishing + 1 := by linarith only [zero_le_logHeight₁ D.exists_rational_intertwiner_of_weight_vanishing]
    exact h.trans ((mul_le_mul_of_nonneg_right h_arg_10036 h0).trans
      (mul_le_mul_of_nonneg_left (by linarith only [h_le_8514]) hC'))
  have h_le_4026 : logHeight₁ (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing))) ≤
      finrank ℚ L * (A * T) := by
    have h := (log_height_le_of_coordinate_bounds h_loc_18223 h_le_8514 h_loc_16179 (mul_nonneg hw h_le_7061)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw h_le_7061) zero_le_one))).trans
      (weighted_sum_growth_bound hw hwr hT hP hC' hlg)
    rw [h_arg_4975] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_8619 adj_101) hw)
  have h_ne_zero_1184 : Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.exists_rational_intertwiner_of_weight_vanishing).aeval_derivative_ne_zero (minpoly.aeval ℚ D.exists_rational_intertwiner_of_weight_vanishing)
  have hne_106 : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.exi_109 t y (Sum.inl a₀) ≠ 0 := by
    have h : D.exi_109 t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 hlo_168.2.2.2.2.1)
  obtain ⟨f₀, h_ne_zero_699⟩ : ∃ f₀, MvPolynomial.aeval (D.exi_109 t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.exi_109 t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.exi_109 t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.exi_109 t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.exi_109 t y) fun f => MvPolynomial.aeval (D.exi_109 t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)),
    (Polynomial.aeval D.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ D.exists_rational_intertwiner_of_weight_vanishing)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans h_loc_9761
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans h_loc_9761)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans h_loc_9761)
      · exact (logHeight₁_inv _).le.trans (h_le_6042 f₀)
    · exact (hxH v).trans h_loc_9761
    · exact h_le_6042 f
  have h_le_2980 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact h_le_4026
    · exact (logHeight₁_inv _).le.trans h_le_4026
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => exceptional_prime_indices (e i)) ∪
    Finset.univ.biUnion fun i => exceptional_prime_indices (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold WeightedCoefficientTable.uniform_mordell_bound_1 WeightedCoefficientTable.vector_degree_condition WeightedCoefficientTable.dedekind_element_condition
    refine ⟨fun q hq module_condition_of_extension => ?_, fun q hq h_mem_1460 => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 module_condition_of_extension, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ exceptional_prime_indices (e i) := fun i h => h_mem_1460 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have h_loc_11752 : ∀ i, q ∉ exceptional_prime_indices (e₂ i) := fun i h => h_mem_1460 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have wed_100 : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => valuation_le_one_outside_exceptional_primes w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      valuation_map_le_one_outside_exceptional_primes w hq hw (h_loc_11752 i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => wed_100 w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => wed_100 w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => wed_100 w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine valuation_eq_one_of_inv_le w ((map_ne_zero _).2 h_ne_zero_1184) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact valuation_eq_one_of_inv_le w hne_106 (wed_100 w hw (Sum.inl 0)) (wed_100 w hw (Sum.inl 1))
    · exact valuation_eq_one_of_inv_le w hx0 (wed_100 w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (wed_100 w hw (Sum.inl 2))
    · exact valuation_eq_one_of_inv_le w h_ne_zero_699 (wed_100 w hw (Sum.inr (Sum.inr f₀))) (wed_100 w hw (Sum.inl 3))
  · have h_loc_3603 : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sum_union_le_of_nonneg
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => exceptional_prime_indices (e i))
      (t := Finset.univ.biUnion fun i => exceptional_prime_indices (e₂ i)) h_loc_3603
    have s2 := sum_union_le_of_nonneg (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => exceptional_prime_indices (e i)) h_loc_3603
    have mul_vec_eq_zero_of_det_ne_zero := sum_bi_union_le Finset.univ (fun i => exceptional_prime_indices (e i)) h_loc_3603
    have determinant_product_equations_of_pos := sum_bi_union_le Finset.univ (fun i => exceptional_prime_indices (e₂ i)) h_loc_3603
    have det_102 : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := sum_log_prime_factors_le (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have dominates_ackermann_of_graded_generators : ∑ i, ∑ q ∈ exceptional_prime_indices (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_exceptional_primes_le (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have inv_seven_mem_valuation_subring : ∑ i, ∑ q ∈ exceptional_prime_indices (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_exceptional_primes_le (e₂ i)).trans (h_le_2980 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h_loc_5823 := log_add_weighted_terms_le (h_le_4945.trans h_le_822) h_le_675 h_loc_2690 hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    linarith only [s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring, h_loc_5823]

end Main

end w_arith.AbelianHeights_1
