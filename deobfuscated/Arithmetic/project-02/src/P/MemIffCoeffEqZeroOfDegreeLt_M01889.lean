import P.BoundedIntegralFrame_M67895

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial

section h_arg_2997
variable {R : Type} [CommRing R] {r : ℕ}

private def degree_truncation_ideal (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem mem_iff_coeff_eq_zero_of_degree_lt {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ degree_truncation_ideal R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem mem_truncation_ideal_zero (η : MvPolynomial (Fin r) R) : η ∈ degree_truncation_ideal R r 0 :=
  mem_iff_coeff_eq_zero_of_degree_lt.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem degree_truncation_ideal_antitone {a b : ℕ} (h : a ≤ b) : degree_truncation_ideal R r b ≤ degree_truncation_ideal R r a :=
  fun _ hη => mem_iff_coeff_eq_zero_of_degree_lt.2 fun μ hμ => mem_iff_coeff_eq_zero_of_degree_lt.1 hη μ (lt_of_lt_of_le hμ h)

private theorem mul_mem_truncation_add {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ degree_truncation_ideal R r a) (hy : y ∈ degree_truncation_ideal R r b) : x * y ∈ degree_truncation_ideal R r (a + b) := by
  classical
  refine mem_iff_coeff_eq_zero_of_degree_lt.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [mem_iff_coeff_eq_zero_of_degree_lt.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [mem_iff_coeff_eq_zero_of_degree_lt.1 hy _ h2]

private theorem variable_mem_truncation_ideal_one (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ degree_truncation_ideal R r 1 := by
  refine mem_iff_coeff_eq_zero_of_degree_lt.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomial_mem_degree_truncation (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ degree_truncation_ideal R r ν.degree := by
  classical
  refine mem_iff_coeff_eq_zero_of_degree_lt.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem sub_constant_mem_truncation {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ degree_truncation_ideal R r 1 := by
  refine mem_iff_coeff_eq_zero_of_degree_lt.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem polynomial_congruence_iff_sub_mem {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    polynomial_congruence m η η' ↔ η - η' ∈ degree_truncation_ideal R r m := by
  simp only [polynomial_congruence, mem_iff_coeff_eq_zero_of_degree_lt, coeff_sub, sub_eq_zero]

private theorem prod_mem_and_sub_prod_mem {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ degree_truncation_ideal R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ degree_truncation_ideal R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ degree_truncation_ideal R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ degree_truncation_ideal R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨mem_truncation_ideal_zero _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have val_151 := hx k (Finset.mem_insert_self k S)
    have valuation_condition_of_analytic_hypotheses := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mul_mem_truncation_add val_151 h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mul_mem_truncation_add valuation_condition_of_analytic_hypotheses h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ degree_truncation_ideal R r (a k) := by
        have h4 := Ideal.sub_mem _ val_151 (degree_truncation_ideal_antitone (Nat.le_succ _) valuation_condition_of_analytic_hypotheses)
        simpa using h4
      have h5 := mul_mem_truncation_add hyk h2
      rwa [← add_assoc] at h5

private theorem pow_sub_pow_mem_weight_filtration {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ degree_truncation_ideal R r a) (hxy : x - y ∈ degree_truncation_ideal R r (a + 1)) (n : ℕ) :
    x ^ n ∈ degree_truncation_ideal R r (n * a) ∧ x ^ n - y ^ n ∈ degree_truncation_ideal R r (n * a + 1) := by
  have h := prod_mem_and_sub_prod_mem (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end h_arg_2997

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem taylor_subst_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylor_hom_subst s (P + Q) = taylor_hom_subst s P + taylor_hom_subst s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem taylor_mul_preserves_condition (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylor_hom_subst s (P * Q) = taylor_hom_subst s P * taylor_hom_subst s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem taylor_substitution_pow (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    taylor_hom_subst s (P ^ n) = taylor_hom_subst s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem taylor_substitution_prod {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : taylor_hom_subst s (∏ k ∈ S, P k) = ∏ k ∈ S, taylor_hom_subst s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem taylor_subst_zero (s : Fin r → 𝓞 F) : taylor_hom_subst s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem taylor_coeff_zero_1 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (taylor_hom_subst s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem exists_substitution_difference (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def integral_vanishing_condition (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - taylor_hom_subst s P ∈ degree_truncation_ideal (𝓞 F) r m

private theorem integral_vanishing_of_mem_truncation (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ degree_truncation_ideal (𝓞 F) r m) : integral_vanishing_condition s m η :=
  ⟨0, by rwa [taylor_subst_zero, sub_zero]⟩

private theorem integral_vanishing_condition.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : integral_vanishing_condition s m η) (h' : integral_vanishing_condition s m η') : integral_vanishing_condition s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [taylor_subst_add, show η + η' - (taylor_hom_subst s P + taylor_hom_subst s P') =
    (η - taylor_hom_subst s P) + (η' - taylor_hom_subst s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem integral_vanishing_sum {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, integral_vanishing_condition s m (η k)) :
    integral_vanishing_condition s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (integral_vanishing_condition s m) (fun _ _ => integral_vanishing_condition.add)
    (integral_vanishing_of_mem_truncation s (Submodule.zero_mem _)) h

private theorem integral_vanishing_condition.taylor_mul_preserves_condition {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : integral_vanishing_condition s m η) (Q : MvPolynomial (Fin r) ℤ) : integral_vanishing_condition s m (taylor_hom_subst s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [w_arith.AllDegreesForm_1.taylor_mul_preserves_condition, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem taylor_monomial_congruence {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylor_hom_subst s (Q i) ∈ degree_truncation_ideal (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    integral_vanishing_condition s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨has_bounded_polynomial_representation, hPa⟩ := exists_substitution_difference s hs a
  have h_mem_1673 : ∀ i, d * X i ∈ degree_truncation_ideal (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (variable_mem_truncation_ideal_one i)
  have ten_101 : ∀ i, (d * X i) ^ μ i ∈ degree_truncation_ideal (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - taylor_hom_subst s (Q i) ^ μ i ∈ degree_truncation_ideal (𝓞 F) r (μ i + 1) := fun i => by
    simpa using pow_sub_pow_mem_weight_filtration (h_mem_1673 i) (hQ i) (μ i)
  have height_bound_prod := prod_mem_and_sub_prod_mem μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => taylor_hom_subst s (Q i) ^ μ i) (fun i _ => (ten_101 i).1) (fun i _ => (ten_101 i).2)
  rw [← Finsupp.degree_apply] at height_bound_prod
  have h_mem_1968 : C a - taylor_hom_subst s has_bounded_polynomial_representation ∈ degree_truncation_ideal (𝓞 F) r 1 := by
    have h := sub_constant_mem_truncation (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := sub_constant_mem_truncation (R := 𝓞 F) (η := taylor_hom_subst s has_bounded_polynomial_representation)
      ((taylor_coeff_zero_1 s has_bounded_polynomial_representation).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨has_bounded_polynomial_representation * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, w_arith.AllDegreesForm_1.taylor_mul_preserves_condition, taylor_substitution_prod]
  simp only [taylor_substitution_pow]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      taylor_hom_subst s has_bounded_polynomial_representation * ∏ i ∈ μ.support, taylor_hom_subst s (Q i) ^ μ i =
      (C a - taylor_hom_subst s has_bounded_polynomial_representation) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        taylor_hom_subst s has_bounded_polynomial_representation * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, taylor_hom_subst s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ height_bound_prod.2)
  have h := mul_mem_truncation_add h_mem_1968 height_bound_prod.1
  rwa [add_comm 1] at h

private theorem taylor_truncation_step {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylor_hom_subst s (Q i) ∈ degree_truncation_ideal (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ degree_truncation_ideal (𝓞 F) r j) :
    integral_vanishing_condition s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine integral_vanishing_sum _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [mem_iff_coeff_eq_zero_of_degree_lt.1 hη ν h, monomial_zero, mul_zero]
    exact integral_vanishing_of_mem_truncation s (Submodule.zero_mem _)
  · subst h
    exact taylor_monomial_congruence hs hQ ν _
  · exact integral_vanishing_of_mem_truncation s (Ideal.mul_mem_left _ _
      (degree_truncation_ideal_antitone (by omega) (monomial_mem_degree_truncation ν _)))

private theorem taylor_polynomial_approximation {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {h_loc_3095 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, taylor_hom_subst s h_loc_3095 * X i - taylor_hom_subst s (Q i) ∈ degree_truncation_ideal (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : integral_vanishing_condition s k (taylor_hom_subst s h_loc_3095 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact integral_vanishing_of_mem_truncation s (mem_truncation_ideal_zero _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := taylor_truncation_step hs hQ k hP
    refine ⟨h_loc_3095 ^ (2 * k + 1) * P + h_loc_3095 ^ (k + 1) * Q', ?_⟩
    rw [taylor_subst_add, w_arith.AllDegreesForm_1.taylor_mul_preserves_condition, w_arith.AllDegreesForm_1.taylor_mul_preserves_condition, taylor_substitution_pow,
      taylor_substitution_pow]
    rw [show taylor_hom_subst s h_loc_3095 ^ ((k + 1) ^ 2) * η -
        (taylor_hom_subst s h_loc_3095 ^ (2 * k + 1) * taylor_hom_subst s P + taylor_hom_subst s h_loc_3095 ^ (k + 1) * taylor_hom_subst s Q') =
        taylor_hom_subst s h_loc_3095 ^ (k + 1) * (taylor_hom_subst s h_loc_3095 ^ k * (taylor_hom_subst s h_loc_3095 ^ (k ^ 2) * η -
          taylor_hom_subst s P) - taylor_hom_subst s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem sq_le_of_cube_lt_add {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem number_field_bound_condition_holds_1 : exists_taylor_substitution_congruent := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨h_loc_3095, h_le_7579⟩ := exists_substitution_difference s hs δ
  set d := taylor_hom_subst s h_loc_3095 with hd
  have hε : C δ - d ∈ degree_truncation_ideal (𝓞 F) r 1 := by
    have h := sub_constant_mem_truncation (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := sub_constant_mem_truncation (R := 𝓞 F) (η := d) ((taylor_coeff_zero_1 s h_loc_3095).trans h_le_7579)
    simpa using Ideal.sub_mem _ h h'
  have h_mem_828 : ∀ i, d * X i - taylor_hom_subst s (Q i) ∈ degree_truncation_ideal (𝓞 F) r 2 := fun i => by
    have h1 := mul_mem_truncation_add hε (variable_mem_truncation_ideal_one (R := 𝓞 F) i)
    have h2 := (polynomial_congruence_iff_sub_mem (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - taylor_hom_subst s (Q i) =
      -((C δ - d) * X i) - (taylor_hom_subst s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have h_loc_3471 : integral_vanishing_condition s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine integral_vanishing_sum _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases global_bound_of_local_estimates_1 : m ≤ m ^ 3 - k
    · refine integral_vanishing_of_mem_truncation s ?_
      have h := (pow_sub_pow_mem_weight_filtration (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (degree_truncation_ideal_antitone global_bound_of_local_estimates_1 h)
    · have valuation_condition_of_analytic_hypotheses : m ^ 2 ≤ k := sq_le_of_cube_lt_add hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (taylor_polynomial_approximation hs h_mem_828 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).taylor_mul_preserves_condition
        (h_loc_3095 ^ (k - m ^ 2))
      rw [taylor_substitution_pow, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel valuation_condition_of_analytic_hypotheses, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := h_loc_3471
  exact ⟨P, (polynomial_congruence_iff_sub_mem (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end w_arith.AllDegreesForm_1
