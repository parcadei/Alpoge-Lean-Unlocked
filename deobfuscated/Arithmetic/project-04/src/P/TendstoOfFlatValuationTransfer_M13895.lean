import P.FiltrationBreakpoints_M92743

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial HeightTransfer_1 Brody_1

variable {M r : ℕ} {X : EquivariantResidueModel M} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem Wei_100.tendsto_of_flat_valuation_transfer {m k : ℕ} {f : X.K} (h : X.Wei_100 B m k f) : X.Wei_100 B 0 0 1 := by
  intro O b hO hb hi
  obtain ⟨u, hu, -, hU⟩ := h O b hO hb hi
  exact ⟨u, hu, by simp, hU⟩

theorem Wei_100.mul {m m' : ℕ} {f f' : X.K} (h : X.Wei_100 B m 0 f) (h' : X.Wei_100 B m' 0 f') :
    X.Wei_100 B (m + m') 0 (f * f') := by
  intro O b hO hb hi
  obtain ⟨u, hu, hf, hU⟩ := h O b hO hb hi
  obtain ⟨u', hu', hf', hU'⟩ := h' O b hO hb hi
  simp only [pow_zero, one_mul] at hf hf' ⊢
  by_cases hc : X.hilbert_growth_and_card_bound u' / X.hilbert_growth_and_card_bound u ∈ O
  · refine ⟨u, hu, ?_, hU⟩
    have : f * f' / X.hilbert_growth_and_card_bound u ^ (m + m') =
        f / X.hilbert_growth_and_card_bound u ^ m * (f' / X.hilbert_growth_and_card_bound u' ^ m') * (X.hilbert_growth_and_card_bound u' / X.hilbert_growth_and_card_bound u) ^ m' := by
      rw [div_pow]
      field_simp
      ring
    rw [this]
    exact mul_mem (mul_mem hf hf') (pow_mem hc _)
  · have hc' : X.hilbert_growth_and_card_bound u / X.hilbert_growth_and_card_bound u' ∈ O := by
      simpa [inv_div] using (O.mem_or_inv_mem _).resolve_left hc
    refine ⟨u', hu', ?_, hU'⟩
    have : f * f' / X.hilbert_growth_and_card_bound u' ^ (m + m') =
        f / X.hilbert_growth_and_card_bound u ^ m * (f' / X.hilbert_growth_and_card_bound u' ^ m') * (X.hilbert_growth_and_card_bound u / X.hilbert_growth_and_card_bound u') ^ m := by
      rw [div_pow]
      field_simp
      ring
    rw [this]
    exact mul_mem (mul_mem hf hf') (pow_mem hc' _)

theorem Wei_100.pow {m : ℕ} {f : X.K} (h : X.Wei_100 B m 0 f) (j : ℕ) :
    X.Wei_100 B (m * j) 0 (f ^ j) := by
  induction j with
  | zero => simpa using Wei_100.tendsto_of_flat_valuation_transfer h
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    exact Wei_100.mul ih h

theorem Wei_100.witt_filtration_finset_prod {m : ℕ} {f : X.K} (h₀ : X.Wei_100 B m 0 f) {ι : Type} [DecidableEq ι]
    (s : Finset ι) {w : ι → ℕ} {g : ι → X.K} (h : ∀ i, X.Wei_100 B (w i) 0 (g i)) :
    X.Wei_100 B (∑ i ∈ s, w i) 0 (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Wei_100.tendsto_of_flat_valuation_transfer h₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact Wei_100.mul (h a) ih

theorem monomial_family_span {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}
    (hz : AlgebraicIndependent ℚ z) :
    LinearIndependent ℚ fun s : Fin n →₀ ℕ => aeval z (monomial s (1 : ℚ)) := by
  have := (basisMonomials (Fin n) ℚ).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert this using 1
  ext s
  simp [coe_basisMonomials]

theorem number_field_extension_condition_holds_3 : filtration_extension_condition := by
  intro M r m B X f hn hm hf hind
  classical
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h0 => hind.transcendental ⟨0, hn⟩ (by simp [h0, isAlgebraic_zero])
  intro L
  set j := L + 1 with h_loc_22285
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with hz
  let σ : Fin (j ^ X.n) ≃ (Fin X.n → Fin j) := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : (Fin X.n → Fin j) → (Fin X.n →₀ ℕ) := fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have he : Function.Injective e := by
    intro a b hab
    funext i
    have := congrArg (fun s : Fin X.n →₀ ℕ => s i) hab
    exact Fin.ext (by simpa [e] using this)
  let F : Fin (j ^ X.n) → X.K := fun t => f 0 ^ (X.n * j) * aeval z (monomial (e (σ t)) (1 : ℚ))
  refine ⟨m * (X.n * j), 0, j ^ X.n, F, ?_, ?_, fun t => ?_, ?_⟩
  · have h1 : 1 ≤ m * X.n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' hn.ne')
    have h2 : L * (0 + 1) ≤ m * X.n * j := by
      rw [zero_add, mul_one]
      exact le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_left _ h1)
    simpa [mul_assoc] using h2
  · have h1 := ((monomial_family_span hind).comp _ he).comp _ σ.injective
    exact h1.map' (LinearMap.mulLeft ℚ (f 0 ^ (X.n * j)))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ eq_zero_of_rat_mul_integral)))
  · set a := σ t
    have hsum : ∑ i, (a i : ℕ) ≤ X.n * j := by
      calc ∑ i, (a i : ℕ) ≤ ∑ _i : Fin X.n, j := Finset.sum_le_sum fun i _ => (a i).2.le
        _ = X.n * j := by simp
    have hF : F t = f 0 ^ (X.n * j - ∑ i, (a i : ℕ)) * ∏ i, f i.succ ^ (a i : ℕ) := by
      simp only [F, aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp only [e, z, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [pow_sub₀ _ eq_zero_of_rat_mul_integral hsum]
      field_simp
      exact mul_comm _ _
    have hs := Wei_100.mul (Wei_100.pow (hf 0) (X.n * j - ∑ i, (a i : ℕ)))
      (Wei_100.witt_filtration_finset_prod (hf 0) Finset.univ fun i => Wei_100.pow (hf i.succ) (a i : ℕ))
    have hw : m * (X.n * j - ∑ i, (a i : ℕ)) + ∑ i, m * (a i : ℕ) = m * (X.n * j) := by
      rw [← Finset.mul_sum, ← mul_add, Nat.sub_add_cancel hsum]
    rw [hF, ← hw]
    exact hs
  · exact le_of_eq (by rw [mul_pow, mul_pow, mul_pow]; ring)

end w_arith.ProjectiveHeights_1
