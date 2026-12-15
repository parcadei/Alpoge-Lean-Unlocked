import P.HouseTransformLe_M94622

noncomputable section
namespace w_arith.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_nonneg_3 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem house_zero_of_integer : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem house_one_le_1 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem house_add_le_2 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_mul_le_1 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem house_neg (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem house_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [house_zero_of_integer]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (house_add_le_2 _ _).trans (by linarith)

private theorem house_nsmul_le (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, house_zero_of_integer]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (house_add_le_2 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def bivariate_polynomial_bound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((projective_coefficient P e : 𝓞 F) : F) ≤ B

theorem bivariate_polynomial_bound.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : bivariate_polynomial_bound P B) (hB : B ≤ B') : bivariate_polynomial_bound P B' :=
  fun e => (h e).trans hB

theorem bivariate_polynomial_bound.nonneg_of_invariant_approximation {P : (𝓞 F)[X][X]} {B : ℝ} (h : bivariate_polynomial_bound P B) : 0 ≤ B :=
  (house_nonneg_3 _).trans (h (0, 0))

theorem bivariate_polynomial_bound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bivariate_polynomial_bound P B) (hQ : bivariate_polynomial_bound Q C) :
    bivariate_polynomial_bound (P + Q) (B + C) := fun e => by
  unfold projective_coefficient
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (house_add_le_2 _ _).trans (add_le_add (hP e) (hQ e))

theorem bivariate_polynomial_bound.exi_106 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : bivariate_polynomial_bound P B) : bivariate_polynomial_bound (-P) B := fun e => by
  unfold projective_coefficient
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, house_neg]
  exact hP e

theorem bivariate_polynomial_bound.fg_adjoin_and_is_transcendence_basis {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bivariate_polynomial_bound P B) (hQ : bivariate_polynomial_bound Q C) :
    bivariate_polynomial_bound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.exi_106

private theorem antidiagonal_indicator_sum_le (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem antidiagonal_indicator_sum_nonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem bivariate_polynomial_bound.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (height_bound_scaled_monomial : bivariate_polynomial_bounds A T P) (hP : bivariate_polynomial_bound P B)
    (hQ : bivariate_polynomial_bound Q C) : bivariate_polynomial_bound (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_of_invariant_approximation
  have hC := hQ.nonneg_of_invariant_approximation
  have h_loc_5629 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (house_mul_le_1 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_nonneg_3 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (height_bound_scaled_monomial.2 x.1) (not_le.1 hy)), zero_mul,
          house_zero_of_integer, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt height_bound_scaled_monomial.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, house_zero_of_integer, if_neg hx]
      simp
  unfold projective_coefficient
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (house_sum_le_1 _ _).trans (Finset.sum_le_sum fun x _ => house_sum_le_1 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h_loc_5629 x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (antidiagonal_indicator_sum_le i A) (antidiagonal_indicator_sum_le j T)
          (antidiagonal_indicator_sum_nonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem coeff_derivative_transform_1 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (house_transform_le_1 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [house_transform_le_1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem bivariate_polynomial_bound.derivative_coeff_bound {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_bound_scaled_monomial : bivariate_polynomial_bounds A T P) (hP : bivariate_polynomial_bound P B) :
    bivariate_polynomial_bound (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_of_invariant_approximation
  unfold projective_coefficient
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (house_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (house_nonneg_3 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt height_bound_scaled_monomial.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, house_zero_of_integer]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem bivariate_polynomial_bound.house_transform_le_1 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_bound_scaled_monomial : bivariate_polynomial_bounds A T P) (hP : bivariate_polynomial_bound P B) :
    bivariate_polynomial_bound (house_transform_le_1 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_of_invariant_approximation
  unfold projective_coefficient
  simp only
  rw [coeff_derivative_transform_1, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (house_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (house_nonneg_3 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (height_bound_scaled_monomial.2 i) (by omega)), zero_mul,
      house_zero_of_integer]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem bivariate_polynomial_bounds.mono {A T A' T' : ℕ} {u : R[X][X]} (h : bivariate_polynomial_bounds A T u) (hA : A ≤ A') (hT : T ≤ T') :
    bivariate_polynomial_bounds A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem bivariate_polynomial_bounds.derivative_coeff_bound {A T : ℕ} {u : R[X][X]} (h : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem bivariate_polynomial_bounds.house_transform_le_1 {A T : ℕ} {u : R[X][X]} (h : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds A T (house_transform_le_1 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [coeff_derivative_transform_1, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [coeff_derivative_transform_1]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem bidegree_monomial (e : ℕ × ℕ) : bivariate_polynomial_bounds e.1 e.2 (bivariate_monomial e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [bivariate_monomial, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem decode_bidegree_bounds {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (decode_bidegree A T k).1 ≤ A ∧ (decode_bidegree A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem iterated_polynomial_coeff (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    projective_coefficient (to_iterated_polynomial G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [projective_coefficient, to_iterated_polynomial, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem WeightedMonicPolynomial.period_quadratic_expansion {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem WeightedMonicPolynomial.bidegree_of_weighted_monic_1 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) :
    bivariate_polynomial_bounds N (a * N) (to_iterated_polynomial G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := iterated_polynomial_coeff G i j
  simp only [projective_coefficient] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.period_quadratic_expansion hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem bivariate_monomial_bound (e : ℕ × ℕ) : bivariate_polynomial_bound (bivariate_monomial e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [projective_coefficient, bivariate_monomial, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact house_one_le_1
    · rw [house_zero_of_integer]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, house_zero_of_integer]
    norm_num

theorem WeightedMonicPolynomial.house_bound_of_log_coeff_le {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : WeightedMonicPolynomial a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    bivariate_polynomial_bound (to_iterated_polynomial G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [iterated_polynomial_coeff]
  refine (house_sum_le_1 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.period_quadratic_expansion hm.1).2
    have h2 := (hG.period_quadratic_expansion hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact house_zero_of_integer
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem quadratic_size_bound_1 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem linear_size_le_quadratic_bound {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem log_max_le_of_exp_bound {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem number_field_polynomial_bound_holds_7 : bivariate_matrix_entry_log_bound := by
  intro a N F _ _ rational_matrix_algebra_extension_condition Λ hΛ hG h_loc_16179
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (degree_cutoff_2 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold degree_cutoff_2; positivity)
  have hK : (degree_cutoff_2 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold degree_cutoff_2
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have height_bound_scaled_monomial : bivariate_polynomial_bounds N (a * N) (to_iterated_polynomial rational_matrix_algebra_extension_condition) := hG.bidegree_of_weighted_monic_1
  have hne_106 : bivariate_polynomial_bound (to_iterated_polynomial rational_matrix_algebra_extension_condition) (Real.exp Λ) := hG.house_bound_of_log_coeff_le h_loc_16179
  have h_loc_5356 := height_bound_scaled_monomial.derivative_coeff_bound
  have hg := hne_106.derivative_coeff_bound height_bound_scaled_monomial
  have h_loc_22526 := height_bound_scaled_monomial.house_transform_le_1
  have ht := hne_106.house_transform_le_1 height_bound_scaled_monomial
  have h_le_7671 : ∀ A k, A ≤ N → bivariate_polynomial_bounds N (a * N) (bivariate_monomial (decode_bidegree A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (bidegree_monomial _).mono ((decode_bidegree_bounds k).1.trans hA) (decode_bidegree_bounds k).2
  have coefficient_linear_map_3 : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (degree_cutoff_2 a N : ℝ) * Real.exp Λ ^ 2 := linear_size_le_quadratic_bound hn hm hB hK
  have exists_square_parameter_configuration : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (degree_cutoff_2 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) coefficient_linear_map_3
  have hR : ∀ k, bivariate_polynomial_bound (bivariate_polynomial_transform_6 (to_iterated_polynomial rational_matrix_algebra_extension_condition) (bivariate_monomial (decode_bidegree (N - 1) (a * N) k)))
      ((degree_cutoff_2 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := bivariate_monomial_bound (F := F) (decode_bidegree (N - 1) (a * N) k)
    have hk := h_le_7671 (N - 1) k (Nat.sub_le _ _)
    have h1 : bivariate_polynomial_bound (bivariate_polynomial_transform (to_iterated_polynomial rational_matrix_algebra_extension_condition) (bivariate_monomial (decode_bidegree (N - 1) (a * N) k))) _ :=
      (bivariate_polynomial_bound.mul h_loc_5356 hg (hu.house_transform_le_1 hk)).fg_adjoin_and_is_transcendence_basis (bivariate_polynomial_bound.mul h_loc_22526 ht (hu.derivative_coeff_bound hk))
    have h2 : bivariate_polynomial_bound (bivariate_polynomial_transform (to_iterated_polynomial rational_matrix_algebra_extension_condition) (derivative (to_iterated_polynomial rational_matrix_algebra_extension_condition))) _ :=
      (bivariate_polynomial_bound.mul h_loc_5356 hg (hg.house_transform_le_1 h_loc_5356)).fg_adjoin_and_is_transcendence_basis (bivariate_polynomial_bound.mul h_loc_22526 ht (hg.derivative_coeff_bound h_loc_5356))
    exact ((bivariate_polynomial_bound.mul h_loc_5356 hg h1).fg_adjoin_and_is_transcendence_basis (bivariate_polynomial_bound.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (quadratic_size_bound_1 hn hm hK))
  refine ⟨fun o c => log_max_le_of_exp_bound hK1 hΛ ?_, fun o c => log_max_le_of_exp_bound hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left eventually_one_le_weighted_norm_sq =>
      simp only [bivariate_coefficient_matrix, Fin.addCases_left]
      exact hR eventually_one_le_weighted_norm_sq _
    | right bounded_weighted_family_estimate =>
      simp only [bivariate_coefficient_matrix, Fin.addCases_right]
      exact (bivariate_polynomial_bound.mul height_bound_scaled_monomial hne_106 (bivariate_monomial_bound _)).exi_106.mono
        ((le_of_eq (by ring)).trans (exists_square_parameter_configuration 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left complex_of_rooted_direction_system =>
      simp only [bivariate_coefficient_matrix_1, Fin.addCases_left]
      exact (bivariate_polynomial_bound.mul (h_le_7671 (N - 1) complex_of_rooted_direction_system (Nat.sub_le _ _)) (bivariate_monomial_bound _) hne_106).mono
        ((le_of_eq (by ring)).trans (exists_square_parameter_configuration 1 zero_le_one (by linarith))) _
    | right exists_residue_unit_generator =>
      simp only [bivariate_coefficient_matrix_1, Fin.addCases_right]
      exact (bivariate_polynomial_bound.mul (h_le_7671 (N - 1) exists_residue_unit_generator (Nat.sub_le _ _)) (bivariate_monomial_bound _) hg).mono
        ((le_of_eq (by ring)).trans (exists_square_parameter_configuration N hn hnn)) _

end w_arith.D
