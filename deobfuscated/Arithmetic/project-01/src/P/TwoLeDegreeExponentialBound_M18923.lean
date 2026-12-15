import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

section NormalizedMomentBounds
variable {R : Type} [CommRing R] {r : ℕ}

private def mv_polynomial_level_condition (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma polynomial_level_zero (p : MvPolynomial (Fin r) R) : mv_polynomial_level_condition 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma mv_polynomial_level_condition.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : mv_polynomial_level_condition a p)
    (hb : b ≤ a) : mv_polynomial_level_condition b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma mv_polynomial_level_condition.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : mv_polynomial_level_condition a p)
    (hq : mv_polynomial_level_condition b q) : mv_polynomial_level_condition (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have exists_weighted_homogeneous_monic_relation : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma level_one_of_constant_coeff_zero {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    mv_polynomial_level_condition 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma mv_polynomial_level_condition.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : mv_polynomial_level_condition a p) (k : ℕ) :
    mv_polynomial_level_condition (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact polynomial_level_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma polynomial_level_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, mv_polynomial_level_condition (a i) (f i)) :
    mv_polynomial_level_condition (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_level_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polynomial_level_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, mv_polynomial_level_condition n (f i)) : mv_polynomial_level_condition n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma polynomial_level_aeval {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : mv_polynomial_level_condition n p) : mv_polynomial_level_condition n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine polynomial_level_sum _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have height_bound_prod : mv_polynomial_level_condition d.degree (∏ i, Φ i ^ d i) := by
    have := polynomial_level_prod Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (level_one_of_constant_coeff_zero (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (polynomial_level_zero (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (height_bound_prod.mono hn)

private lemma polynomial_congruence_aeval_1 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : polynomial_congruence m η η') : polynomial_congruence m (aeval Φ η) (aeval Φ η') := by
  have hd : mv_polynomial_level_condition m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := polynomial_level_aeval hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end NormalizedMomentBounds

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constant_coeff_taylor_substitution (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (taylor_hom_subst s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylor_hom_subst]
  | add p q hp hq => simp only [taylor_hom_subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [taylor_hom_subst, map_mul] at hp ⊢; rw [hp]; simp

private lemma mem_witt_constraints_of_taylor {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ witt_constraint_polynomials s)
    (h : polynomial_congruence m (taylor_hom_subst s P') (taylor_hom_subst s P)) : P' ∈ witt_constraint_polynomials s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (taylor_hom_subst s P') = constantCoeff (taylor_hom_subst s P) at h0
  rw [constant_coeff_taylor_substitution, constant_coeff_taylor_substitution] at h0
  simp only [witt_constraint_polynomials, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degree_lt_of_mem_ceiling_bounds {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ witt_root_ceiling_bounds r m) :
    μ.degree < m := by
  simp only [witt_root_ceiling_bounds, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma coeff_le_degree_of_nonneg (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma log_discriminant_nonneg_3 : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma two_le_degree_exponential_bound : 2 ≤ degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_3 F)
  have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_degree_bound_le_twice_height : Real.log (degree_exponential_bound F) ≤ matrix_height_constant F := by
  unfold matrix_height_constant
  have hc := two_le_degree_exponential_bound F
  have := Real.log_le_log (by linarith) (by linarith : degree_exponential_bound F ≤ 3 * degree_exponential_bound F)
  linarith [log_discriminant_nonneg_3 F]

variable (F) in
private lemma matrix_height_constant_nonnegative : 0 ≤ matrix_height_constant F := by
  have := Real.log_nonneg (by linarith [two_le_degree_exponential_bound F] : (1 : ℝ) ≤ degree_exponential_bound F)
  linarith [log_degree_bound_le_twice_height F]

variable (F) in
private lemma log_independence_constant_nonnegative : 0 ≤ Real.log (independence_constant F) := by
  unfold independence_constant
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma two_le_indicator_decomposition : (2 : ℝ) ≤ inp_100 F := by
  unfold inp_100
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma eight_pow_le_exp (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_neg_add_exp_neg_le {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end CommonModulusApproximation_1

theorem bounded_polynomial_construction_of_local_data : polynomial_coefficient_condition_of_descent := by
  intro h_exists_120 hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ h_mem_15 h_exists_173 h_arg_7042
  obtain ⟨h_ne_zero_134, h_loc_7648, h_arg_3526⟩ := hs.size
  have h_loc_5253 := matrix_height_constant_nonnegative F
  have hbl := log_independence_constant_nonnegative F
  have con_105 := two_le_indicator_decomposition F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have h_loc_9986 : (r : ℝ) ≤ Λ := by linarith
  have h_le_3906 : matrix_height_constant F ≤ Λ := by linarith
  have h_le_6476 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 h_ne_zero_134
    linarith
  have h_le_3902 : 0 ≤ Λ := by linarith
  have h_lt_325 : 0 ≤ Λ + inp_100 F := by linarith
  have h_ne_zero_173 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + inp_100 F) := mul_nonneg (by positivity) h_lt_325
  have h_loc_1940 : (0 : ℝ) ≤ m ^ 5 * matrix_height_constant F + 40 * m ^ 4 * (r + inp_100 F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) h_loc_5253) (by positivity)
  have bounded_field_representation_one : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have h_loc_15492 : witt_root_ceiling_bounds r m = ∅ := by
      unfold witt_root_ceiling_bounds
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [h_loc_15492]
      simp
    · rw [bounded_field_representation_one]
      exact Real.one_le_exp h_ne_zero_173
    · simp [h_loc_15492]
    · simp [h_loc_15492]
    · rw [h_loc_15492, Finset.sum_empty]
      exact h_loc_1940
  have par_101 : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast par_101
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (value_1 s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.presentation_relation.lift x
    exact ⟨c, hc⟩
  have h_ne_zero_669 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have h_loc_10185 := h_exists_120 F r m s δ hsurj h_exists_173
  have h_loc_21541 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * matrix_height_constant F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (matrix_height_constant F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) h_mem_15 _
      _ = Real.exp (m ^ 3 * matrix_height_constant F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h_loc_7573 := two_le_degree_exponential_bound F
  have h_loc_8213 := log_degree_bound_le_twice_height F
  have h_le_8334 : 0 ≤ Real.log (degree_exponential_bound F) := Real.log_nonneg (by linarith)
  obtain ⟨β, h_arg_7427⟩ : ∃ β : ℝ, β = Real.log (degree_exponential_bound F) + m ^ 3 * matrix_height_constant F := ⟨_, rfl⟩
  obtain ⟨A, h_arg_14139⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have h_le_8682 : 0 ≤ (m : ℝ) ^ 3 * matrix_height_constant F := mul_nonneg (by positivity) h_loc_5253
  have h_ne_zero_1056 : 0 ≤ β := by rw [h_arg_7427]; linarith
  have h_le_3501 : β ≤ A := by
    rw [h_arg_14139]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have h_ne_zero_861 : 0 ≤ A := by linarith
  have h_loc_1271 : degree_exponential_bound F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [h_arg_7427, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left h_loc_21541 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A par_101 h12 h_ne_zero_669 h_loc_10185 h_arg_7042 h_loc_1271 h_le_3501
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.polynomial_degree_condition_85 i).1
  have h_loc_20222 := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 h_ne_zero_134 h_ne_zero_1056 h_arg_14139.ge hΦ h_ne_zero_669 h_loc_10185 h_loc_1271
  obtain ⟨⟨rank, h_inj_173, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have h_loc_3015 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + inp_100 F) ≤ (m : ℝ) ^ 5 * (Λ + inp_100 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) h_lt_325
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + inp_100 F) := by
    have p1 : (m : ℝ) ^ 3 * matrix_height_constant F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left h_le_3906 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left h_loc_9986 (by positivity)
    have transpose_mul_form_eq_form_mul : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 h_le_3902
    have closed_pair_orbit_bound : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left h_le_3902 (one_le_pow₀ hM1)
    have meromorphic_data : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + inp_100 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have eip_100 : 0 ≤ (m : ℝ) ^ 3 * inp_100 F := by positivity
    rw [h_arg_14139, h_arg_7427]
    linarith
  have h_loc_6497 : 500 * (m : ℝ) ^ 5 * (Λ + inp_100 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + inp_100 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) h_lt_325
  have h_loc_8621 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + inp_100 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have h_lt_1324 : (m : ℝ) ^ 3 * (r + inp_100 F) ≤ (m : ℝ) ^ 3 * (Λ + inp_100 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + inp_100 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, h_inj_173, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨h_ne_zero_669, h_loc_21541.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * matrix_height_constant F ≤ (m : ℝ) ^ 3 * (Λ + inp_100 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [bounded_field_representation_one]; exact Real.one_le_exp h_ne_zero_173⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degree_lt_of_mem_ceiling_bounds hμ).le
    have harnack_imaginary_part : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast coeff_le_degree_of_nonneg μ i₁
    have polynomial_differentiation : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast coeff_le_degree_of_nonneg μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) ≤
          (m : ℝ) ^ 3 * matrix_height_constant F := by
      split_ifs
      · exact ⟨h_le_8682, le_rfl⟩
      · exact ⟨le_rfl, h_le_8682⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul h_le_6476 hD (Nat.cast_nonneg _) h_le_3902
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg h_ne_zero_134 (Nat.cast_nonneg _)
    have spe_100 : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (polynomial_differentiation.trans hD) h_ne_zero_861
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_861
    have integral_polynomial_hypothesis_of_aux_conditions : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (harnack_imaginary_part.trans hD) h_ne_zero_861
    have eval_zero_combination_eq_sq : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_861
    have h_loc_14860 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + inp_100 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have differential_control_of_integrality : (m : ℝ) ^ 3 * matrix_height_constant F ≤ (m : ℝ) ^ 3 * (Λ + inp_100 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have field_condition_of_matrix_valuation : (m : ℝ) * 2 ≤ m * (Λ + inp_100 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have frame_sub_ne_zero : Λ * m ≤ m * (Λ + inp_100 F) := by
      have : 0 ≤ (m : ℝ) * inp_100 F := by positivity
      linarith
    have h_loc_8636 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + inp_100 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have exists_weighted_homogeneous_monic_relation := degree_lt_of_mem_ceiling_bounds hμ
    obtain ⟨P, h_loc_15554, h_loc_8653, h_loc_11745, hle_118⟩ := h_loc_20222 μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) := by
      split_ifs
      · exact h_loc_21541
      · simp
    obtain ⟨P', h_loc_24639, h_le_1876⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hle_118
    refine ⟨P', mem_witt_constraints_of_taylor (by omega) h_loc_15554 h_loc_24639, ?_, ?_, ?_⟩
    · rw [polynomial_congruence_aeval_1 h_loc_3015 h_loc_24639 μ exists_weighted_homogeneous_monic_relation]
      exact h_loc_8653
    · intro ν hν hlt
      rw [polynomial_congruence_aeval_1 h_loc_3015 h_loc_24639 ν (degree_lt_of_mem_ceiling_bounds hν)]
      refine h_loc_11745 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨h_le_1876.1, fun ν => (h_le_1876.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + inp_100 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + inp_100 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (eight_pow_le_exp m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have h_loc_15793 : 30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + inp_100 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + inp_100 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have h_loc_13279 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + inp_100 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + inp_100 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + inp_100 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + inp_100 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + inp_100 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + inp_100 F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_neg_add_exp_neg_le h_loc_15793 h_loc_13279)
  · have h_loc_5629 : ∀ μ ∈ witt_root_ceiling_bounds r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ witt_root_ceiling_bounds r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 3 * m) ≤
        ∑ μ ∈ witt_root_ceiling_bounds r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ witt_root_ceiling_bounds r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * matrix_height_constant F else 0) ≤
        ∑ μ ∈ (witt_root_ceiling_bounds r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * matrix_height_constant F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) h_le_8682
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h_loc_14222 : ((witt_root_ceiling_bounds r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have h_loc_4731 : (((witt_root_ceiling_bounds r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + inp_100 F := by linarith
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right h_loc_14222
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 3 * m))
    have mul_106 : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + inp_100 F) + 3 * m) ≤
        40 * m ^ 4 * (r + inp_100 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + inp_100 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have map_ring_bifiltration_exp_mul_exp : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left mul_106 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right h_loc_4731
      (mul_nonneg (by positivity) h_le_8682 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * matrix_height_constant F))
    linarith

end w_arith.AllDegreesForm_1
