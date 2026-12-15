import P.PolynomialProductBound_M51124

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

section Height

theorem arithmetic_product_nonneg (a : ℤ) : 0 ≤ derivation_finset_prod a := Real.log_nonneg (le_max_left _ _)

theorem integer_derivation_eq_zero {a : ℤ} (h : |(a : ℝ)| ≤ 1) : derivation_finset_prod a = 0 := by
  unfold derivation_finset_prod
  rw [max_eq_left h, Real.log_one]

theorem log_height_neg (a : ℤ) : derivation_finset_prod (-a) = derivation_finset_prod a := by
  unfold derivation_finset_prod
  rw [Int.cast_neg, abs_neg]

theorem log_height_add_le_1 (a b : ℤ) : derivation_finset_prod (a + b) ≤ derivation_finset_prod a + derivation_finset_prod b + Real.log 2 := by
  unfold derivation_finset_prod
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem log_height_sub_le (a b : ℤ) : derivation_finset_prod (a - b) ≤ derivation_finset_prod a + derivation_finset_prod b + Real.log 2 := by
  rw [sub_eq_add_neg, ← log_height_neg b]
  exact log_height_add_le_1 a (-b)

theorem derivation_coeff_mul_vars_eq_zero {σ : Type} (i j : σ) (m : σ →₀ ℕ) : derivation_finset_prod ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_derivation_eq_zero
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem log_height_coeff_one {σ : Type} (m : σ →₀ ℕ) : derivation_finset_prod ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_derivation_eq_zero
  rw [coeff_one]
  split_ifs <;> simp

theorem log_height_coeff_sub_quadratic {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    derivation_finset_prod ((F - X i * X j).coeff m) ≤ derivation_finset_prod (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := log_height_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [derivation_coeff_mul_vars_eq_zero] at h
  linarith

theorem log_height_coeff_quadratic_relation {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    derivation_finset_prod ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := log_height_sub_le ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_height_add_le_1 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [derivation_coeff_mul_vars_eq_zero, derivation_coeff_mul_vars_eq_zero] at h2
  rw [log_height_coeff_one] at h1
  linarith

theorem total_degree_mul_vars_le_two {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem map_weighted_polynomial (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem homogenized_exponent_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, aeval_sum_eq_zero_iff, Finsupp.single_apply] using this

theorem coeff_homogenization (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : augmented_variable_index ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (homogenized_exponent_injective w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem scaled_coeff_homogenization_le {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (blo_104 : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * derivation_finset_prod (U.coeff a) ≤ J) (m : augmented_variable_index ι φ s →₀ ℕ) :
    (Q : ℝ) * derivation_finset_prod ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases coeff_homogenization w E U m with h | ⟨a, h⟩
  · rw [h, integer_derivation_eq_zero (by simp), mul_zero]
    exact blo_104
  · rw [h]
    exact hU a

theorem total_degree_homogenization_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [map_weighted_polynomial]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem weight_le_constant_mul_degree {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem weight_le_weighted_degree (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ weighted_degree w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem weighted_degree_le_mul_total_degree {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    weighted_degree w U ≤ B * d := by
  unfold weighted_degree
  refine Finset.sup_le fun a ha => (weight_le_constant_mul_degree w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem aeval_weighted_monomial_1 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aeval_homogenization {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : augmented_variable_index ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x aeval_sum_eq_zero_iff ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x aeval_sum_eq_zero_iff ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aeval_sum_eq_zero_iff ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [map_weighted_polynomial, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_weighted_monomial_1, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aeval_integer_cast {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section RankLevelSizeBounds

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer
  rw [Nat.ceil_le]
  unfold packing_parameter_bound_1
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem cubic_expression_le_growth_bound {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ trace_projected_ad_mul_ad k := by
  unfold trace_projected_ad_mul_ad
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem two_le_growth_bound {k : ℕ} (hk : 1 ≤ k) : 2 ≤ trace_projected_ad_mul_ad k := by
  unfold trace_projected_ad_mul_ad
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end RankLevelSizeBounds

section Values

theorem rational_power_cancellation (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (valuation_map_eq_one_1 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (valuation_map_eq_one_1 : ℚ) -
      (valuation_map_eq_one_1 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (valuation_map_eq_one_1 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem rational_power_successor_identity (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (valuation_map_eq_one_1 : ℤ) (hu : valuation_map_eq_one_1 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuation_map_eq_one_1 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuation_map_eq_one_1) / valuation_map_eq_one_1 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((valuation_map_eq_one_1 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h_le_5948 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / valuation_map_eq_one_1 = B
  push_cast
  rw [h_le_5948]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem packing_coefficient_bound {n s k integral_transform_congruence Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_le_6143 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ integral_transform_congruence)
    (hC : ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (i : base_or_paired_fiber_index κ φ s) :
    has_negligible_height (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (augmented_polynomial_family n k τ ρ u i) := by
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_loc_16021 : 0 ≤ J := h_ne_zero_368.trans h_le_6143
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hle_124 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_6877 : 3 * J ≤ (diagonal_homeomorph k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold diagonal_homeomorph
    push_cast
    nlinarith
  have h_le_6758 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left exh_100 h_ne_zero_368).trans (by linarith)
  have h_le_4696 : ∀ l, exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := lift_le_mul_sq n k τ (fun l => (hC.1 l).2)
  have exists_weighted_homogeneous_monic_relation := cubic_expression_le_growth_bound hk hnk
  have h2 := two_le_growth_bound hk
  have h_loc_16179 : ∀ P : MvPolynomial ι ℤ, has_negligible_height k integral_transform_congruence J P → ∀ a, (Q' : ℝ) * derivation_finset_prod (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (arithmetic_product_nonneg _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, has_negligible_height k integral_transform_congruence J P →
      (hom (φ := φ) (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) P) P).totalDegree ≤ trace_projected_ad_mul_ad k ∧
      ∀ m, (Q' : ℝ) * derivation_finset_prod ((hom (φ := φ) (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(total_degree_homogenization_le _ _ _ hP.1).trans ((Nat.add_le_add_left (weighted_degree_le_mul_total_degree _ h_le_4696 _ hP.1) k).trans exists_weighted_homogeneous_monic_relation),
      scaled_coeff_homogenization_le _ _ _ h_loc_16021 (h_loc_16179 P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show has_negligible_height (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J)
        (hom (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f) - X (augmented_variable j f 0) * X (augmented_variable j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((total_degree_mul_vars_le_two _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_height_coeff_sub_quadratic
        (hom (φ := φ) (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f)) (augmented_variable j f 0) (augmented_variable j f 1) m) h_ne_zero_368
      have h4 := hc m
      nlinarith
    · show has_negligible_height (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((total_degree_mul_vars_le_two _ _).trans h2) ((total_degree_mul_vars_le_two _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (log_height_coeff_quadratic_relation
          (augmented_variable j f 2 : augmented_variable_index ι φ s) aeval_sum_eq_zero_iff (augmented_variable j f 3) (augmented_variable j f 0) m) h_ne_zero_368
        nlinarith

theorem packing_polynomial_coordinate_bound_1 {n s k integral_transform_congruence : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (i : base_or_paired_fiber_index κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (augmented_polynomial_family n k τ ρ u i) = 0 := by
  have tan_101 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : augmented_variable_index ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x aeval_sum_eq_zero_iff ^ exists_integral_lift_of_integer n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ polynomial_size_bound_of_real_parameter n k q J) ^ exists_integral_lift_of_integer n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i)) = 0
    rw [aeval_homogenization _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weighted_degree _ _ ha), aeval_integer_cast,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f) - X (augmented_variable j f 0) * X (augmented_variable j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aeval_homogenization _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weighted_degree _ _ ha), aeval_integer_cast]
      exact rational_power_cancellation q (polynomial_size_bound_of_real_parameter n k q J) (weighted_polynomial_degree q z u j f) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) tan_101 _
    · show aeval x (X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact rational_power_successor_identity q (polynomial_size_bound_of_real_parameter n k q J) (weighted_polynomial_degree q z u j f) tan_101 _ hu.ne'

theorem auxiliary_coordinate_apply {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (determinant_equations_of_special_linear s j f) = eval z (u j f) := by
  rw [determinant_equations_of_special_linear, dif_pos hj]
  rfl

end Main

theorem polynomial_specialization_result : polynomial_support_condition_4 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ integral_transform_congruence Q' J z ρ u g τ γ q blo_104 one_sub_commutes_ad hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have h_le_6143 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) blo_104
  exact ⟨fun i => ⟨packing_coefficient_bound hk hnk h_le_6143 (by omega) hC i, packing_polynomial_coordinate_bound_1 q hq hC i⟩,
    fun j hj f => auxiliary_coordinate_apply z u hj f⟩

end w_arith.E.finsupp_integer_weight_compatibility
