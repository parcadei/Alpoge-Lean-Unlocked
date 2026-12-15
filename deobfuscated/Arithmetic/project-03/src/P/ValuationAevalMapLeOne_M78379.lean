module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.LogHeightBaseChange_M06849

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module number_field_polynomial_2 IsDedekindDomain

private lemma log_den_le_log_height_1 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma log_max_abs_le_log_height (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma exists_common_height_denominator {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (wed_100 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ w_arith.derivation_finset_prod N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have h_loc_23713 : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have form_nonneg_of_mem : 0 < n := Nat.pos_of_ne_zero (h_loc_23713 _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have exh_100 : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast form_nonneg_of_mem) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (log_den_le_log_height_1 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, form_nonneg_of_mem, ?_, exh_100, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (h_loc_23713 s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact wed_100 q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have log_size_le : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have h_loc_15074 : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have matrix_comparison_of_local_data : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ matrix_comparison_of_local_data, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast form_nonneg_of_mem
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [log_size_le, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold w_arith.derivation_finset_prod
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add exh_100 ((log_max_abs_le_log_height _).trans (hB i))
        _ = _ := by ring

private lemma padic_den_le_of_valuation_lower_bound {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section h_arg_10255

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_le_one_of_is_integral_of_bounded {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma valuation_prime_and_j_constant_eq_one {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma unit_valuation_power_iff {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma exists_integral_multiple_coprime_to_prime {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, h_loc_22616⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := valuation_le_one_of_is_integral_of_bounded hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, valuation_prime_and_j_constant_eq_one hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [h_loc_22616] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, unit_valuation_power_iff k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma valuation_le_one_of_integral_multiple {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := valuation_le_one_of_is_integral_of_bounded hx w
  rwa [map_mul, valuation_prime_and_j_constant_eq_one hq hm w hw, one_mul] at h

end h_arg_10255

private lemma valuation_le_one_of_mem_ideal {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (wed_100 : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := exists_integral_multiple_coprime_to_prime hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact valuation_le_one_of_integral_multiple hq hm this v wed_100

private lemma minpoly_base_change_degree {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma power_basis_coefficients_unique {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (minpoly_base_change_degree hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma minpoly_coeff_den_eq_one {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma minpoly_eq_of_coefficients {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = rational_auxiliary_polynomial (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [minpoly_base_change_degree hθ, rational_auxiliary_polynomial, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma power_basis_rep_of_common_denominator {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : integer_power_relation θ n N α := by
  rw [integer_power_relation, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma valuation_aeval_map_le_one {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma prime_index_valuation_bound {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, h_mem_1800⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, h_mem_1800⟩
  obtain ⟨c', hc', h_le_1258⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := power_basis_coefficients_unique hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (padic_den_le_of_valuation_lower_bound (by rw [hcc]; exact h_le_1258 k)).trans (hidx q hq)

private lemma le_mul_max_of_div_le {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma mul_le_nonneg_part_mul {C Y Y' : ℝ} (hY : 0 ≤ Y) (h_loc_7458 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left h_loc_7458 (le_max_right _ _))

private lemma log_height_le_algebra_map {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have exists_weighted_homogeneous_monic_relation : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_lt_356 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at exists_weighted_homogeneous_monic_relation; omega
  have wed_100 : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [wed_100, w_arith.AnalyticHypotheses.log_height_base_change_1]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma computable_polynomial_majorant {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem dedekind_extension_bound_3 : recurrence_positivity_condition := by
  rintro ⟨ComplexMatrixHypotheses, -, hBC⟩ ⟨FC, h_mem_2065, h_loc_15655⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (computable_polynomial_majorant h_mem_2065).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K h_arg_7619 c₀ a₀ α hsize _ h_le_4383 _ h_arg_2517 L L' _ _ _ _ _ t y bounded_power_series_subring S hS hlo_168 hvalid hprim
    h_loc_6734 h_loc_3150 exists_ad_nilpotent_eigenvector_of_row_pairings hG hA
  obtain ⟨-, -, -, -, -, -, h_le_4186, h_irred_9, h_lt_355, -⟩ := hsize
  have hC₁ := h_loc_15655 N d h_le_4383
  have hC₂ := hBC N d 0 h_le_4383 (Nat.zero_le _)
  generalize h_arg_5360 : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize h_loc_21172 : ((h_arg_7619 : ℕ) : ℝ) = C₀ at h_loc_6734 h_loc_3150 exists_ad_nilpotent_eigenvector_of_row_pairings hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set assemble_coefficient_data : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with h_mem_1663
  have exists_weighted_homogeneous_monic_relation : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_lt_356 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_loc_11313 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at exists_weighted_homogeneous_monic_relation; omega
  have h_le_8710 : finrank ℚ L' ≤ d := hlo_168.1
  have h_loc_13903 : finrank ℚ L ≤ d := (exists_weighted_homogeneous_monic_relation ▸ Nat.le_mul_of_pos_right _ hrel).trans h_le_8710
  set X := number_field_family_height t + 1 with h_loc_21112
  have hX1 : 1 ≤ X := by
    have : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h_loc_24386 : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with h_le_6637
  set C₁' := max C₁ 0 with h_loc_23915
  have h_le_747 : 0 ≤ C₀' := le_max_right _ _
  have h_le_5561 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ assemble_coefficient_data := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have h_loc_19189 : C₁' = FC N := by rw [h_loc_23915, ← h_arg_5360]; exact max_eq_left (Nat.cast_nonneg _)
    have h_le_3044 : C₀' ≤ N := by
      rw [h_le_6637, ← h_loc_21172]; exact max_le (by exact_mod_cast h_arg_2517) (Nat.cast_nonneg _)
    have h_loc_21232 : (d : ℝ) ≤ N := by exact_mod_cast h_le_4383
    have h_loc_12539 : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [h_loc_19189, h_mem_1663]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have adj_101 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_le_747 h_loc_24386)
  obtain ⟨h_mem_684, h_arg_5172, -, hne_106, -⟩ := hvalid
  obtain ⟨⟨θ, h_loc_23201, h_arg_6017⟩, ⟨θ', h_loc_2001, h_arg_10494⟩, h_loc_16225⟩ := hprim
  rw [h_loc_2001] at h_mem_684 h_loc_6734
  rw [h_loc_23201] at h_arg_5172 h_loc_3150
  have h_loc_20056 : logHeight ![(1 : L'), (θ' : L')] ≤ T := le_mul_max_of_div_le h_lt_356 h_le_8710 h_loc_24386 h_loc_6734
  have h_loc_13919 : logHeight ![(1 : L), (θ : L)] ≤ T := le_mul_max_of_div_le h_loc_11313 h_loc_13903 h_loc_24386 h_loc_3150
  have h_loc_21019 : ∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] ≤ T :=
    fun v => le_mul_max_of_div_le h_lt_356 h_le_8710 h_loc_24386 (exists_ad_nilpotent_eigenvector_of_row_pairings v)
  have hHG : logHeight ![(1 : L'), bounded_power_series_subring.G] ≤ T := le_mul_max_of_div_le h_lt_356 h_le_8710 h_loc_24386 hG
  have h_loc_7096 : ∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] ≤ T :=
    fun f => le_mul_max_of_div_le h_lt_356 h_le_8710 h_loc_24386 (hA f)
  have h_loc_11970 : ∀ a, logHeight ![(1 : L), bounded_power_series_subring.s * t a] ≤ T :=
    fun a => (log_height_le_algebra_map (L' := L') _).trans (h_loc_21019 (Sum.inl a))
  have h_loc_13466 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have wed_100 : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [wed_100, w_arith.AnalyticHypotheses.log_height_base_change_1]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← exists_weighted_homogeneous_monic_relation]; push_cast; ring
      _ ≤ T := by
          have h1 := h_loc_3150
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h_loc_24386)
              (by exact_mod_cast h_le_8710) (Nat.cast_nonneg _) (mul_nonneg h_le_747 h_loc_24386)
          rw [hT]; linarith
  have h_mem_1035 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' bounded_power_series_subring.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨hei_109, h_loc_13721, -, h_loc_5205⟩ := h_loc_16225 q hq
    obtain ⟨f₀, hf₀⟩ := (h_loc_5205 w hw).2
    have hW : w.valuation L' (aeval (bounded_power_series_subring.exi_109 t y) (𝒞.W f₀)) ≤ 1 :=
      valuation_aeval_map_le_one w _ _ fun v => by
        rcases v with a | j
        · exact (hei_109 w hw).1 a
        · exact h_loc_13721 j w hw
    have hmul : bounded_power_series_subring.G * bounded_power_series_subring.omega t y f₀ = aeval (bounded_power_series_subring.exi_109 t y) (𝒞.W f₀) := by
      rw [WeightedCoefficientTable.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have h_mem_1946 : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (bounded_power_series_subring.s * t a) ≤ 1 :=
    fun a q hq => valuation_le_one_of_mem_ideal (hS q hq) fun w hw => ((h_loc_16225 q hq).1 w hw).1 a
  have hbc := (hC₂ L h_loc_13903).2 θ h_arg_5172
  have hbc' := (hC₂ L' h_le_8710).2 θ' h_mem_684
  have hch := (hC₁ L h_loc_13903 (θ : L) h_arg_5172).2
  have h_loc_9530 := (hC₁ L' h_le_8710 (θ' : L') h_mem_684).2
  obtain ⟨coordinate_field_const, h_loc_21733, h_arg_13767, h_arg_7172⟩ := prime_index_valuation_bound hS h_mem_684 h_arg_10494 hbc' h_loc_9530
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      valuation_le_one_of_is_integral_of_bounded (θ.isIntegral_coe.algebraMap) w
  choose extension_set_of_finset extension_size_le h_arg_11580 h_arg_430 using fun a =>
    prime_index_valuation_bound hS h_arg_5172 h_arg_6017 hbc hch (bounded_power_series_subring.s * t a) (h_mem_1946 a)
  choose cH h_mem_1800 h_arg_13313 h_arg_3916 using fun j =>
    prime_index_valuation_bound hS h_mem_684 h_arg_10494 hbc' h_loc_9530 (bounded_power_series_subring.exi_109 t y (Sum.inr j))
      fun q hq => (h_loc_16225 q hq).2.1 j
  obtain ⟨cG, combine_polynomial_atlases, h_arg_7844, h_arg_3675⟩ := prime_index_valuation_bound hS h_mem_684 h_arg_10494 hbc' h_loc_9530 bounded_power_series_subring.G h_mem_1035
  choose isa_101 h_loc_24499 h_arg_997 h_arg_3682 using fun f =>
    prime_index_valuation_bound hS h_mem_684 h_arg_10494 hbc' h_loc_9530 (bounded_power_series_subring.A f) fun q hq => (h_loc_16225 q hq).2.2.1 f
  let r : intermediate_field_data_3 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim coordinate_field_const
        (Sum.elim (fun p => extension_set_of_finset p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => isa_101 p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg h_le_5561 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun h_loc_13208 h_loc_17848 h_arg_647 h_arg_8026 => mul_le_nonneg_part_mul (by linarith) (by linarith)
  have wed_100 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, minpoly_coeff_den_eq_one]
    · simp [r, minpoly_coeff_den_eq_one]
    · exact h_arg_13767 k q hq
    · exact h_arg_11580 a k q hq
    · exact h_arg_13313 j k q hq
    · exact h_arg_7844 k q hq
    · exact h_arg_997 f k q hq
  have h_subset_119 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L h_loc_13903 (θ : L) h_arg_5172).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_loc_13919 adj_101
        simpa using this)
    · exact ((hC₁ L' h_le_8710 (θ' : L') h_mem_684).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_loc_20056 adj_101
        simpa using this)
    · exact (h_arg_7172 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_loc_20056 h_loc_13466)
    · exact (h_arg_430 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_loc_13919 (h_loc_11970 a))
    · exact (h_arg_3916 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) h_loc_20056 (h_loc_21019 (Sum.inr j)))
    · exact (h_arg_3675 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_loc_20056 hHG)
    · exact (h_arg_3682 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_loc_20056 (h_loc_7096 f))
  obtain ⟨n, form_nonneg_of_mem, h_loc_21909, h_loc_25213, hN⟩ := exists_common_height_denominator r S c₀ hS wed_100 B h_subset_119
  choose N log_size_le h_arg_3651 using hN
  have h_le_7275 : N (Sum.inl ()) = n := by
    have h := log_size_le (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast form_nonneg_of_mem.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := h_le_7275
  have h_loc_18213 : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast log_size_le i
  have hcard : (Fintype.card (intermediate_field_data_3 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (intermediate_field_data_3 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [intermediate_field_data_3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h_loc_13903
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h_le_8710
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h_le_8710
      nlinarith
    exact_mod_cast this
  have h_le_4222 : ((Fintype.card (intermediate_field_data_3 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      assemble_coefficient_data * X := by
    have h_loc_20011 : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left h_loc_20011 h_le_5561
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ assemble_coefficient_data * X := mul_le_mul_of_nonneg_right hconst h_loc_24386
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast form_nonneg_of_mem
  · rw [h_loc_2001]; exact minpoly_eq_of_coefficients h_mem_684 fun k => h_loc_18213 _
  · rw [h_loc_23201]; exact minpoly_eq_of_coefficients h_arg_5172 fun k => h_loc_18213 _
  · rw [h_loc_2001, h_loc_23201]; exact power_basis_rep_of_common_denominator h_loc_21733 fun k => h_loc_18213 _
  · intro a; rw [h_loc_23201]; exact power_basis_rep_of_common_denominator (extension_size_le a) fun k => h_loc_18213 _
  · intro j; rw [h_loc_2001]; exact power_basis_rep_of_common_denominator (h_mem_1800 j) fun k => h_loc_18213 _
  · rw [h_loc_2001]; exact power_basis_rep_of_common_denominator combine_polynomial_atlases fun k => h_loc_18213 _
  · intro f; rw [h_loc_2001]; exact power_basis_rep_of_common_denominator (h_loc_24499 f) fun k => h_loc_18213 _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using h_loc_21909 q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := h_loc_25213
      _ ≤ (Fintype.card (intermediate_field_data_3 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := h_le_4222
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [has_left_tag] at hl
      subst hl
      exact (h_arg_3651 i).trans h_le_4222
    · exact hl.elim

end w_arith.AbelianHeights_1
