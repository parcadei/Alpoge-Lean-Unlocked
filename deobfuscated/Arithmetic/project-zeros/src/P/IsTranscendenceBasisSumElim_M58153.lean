module
public import P.MapPolynomialFamilyComp_M57794

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldPolynomial_9

variable {L : Type} [Field L] [NumberField L]

def power_series_lift_of_generators (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem power_series_lift_nonneg (x : 𝓞 L) : 0 ≤ power_series_lift_of_generators x := NumberField.house_nonneg _

theorem power_series_lift_of_generators_zero : power_series_lift_of_generators (0 : 𝓞 L) = 0 := by
  simp [power_series_lift_of_generators, NumberField.house]

theorem generator_lift_one : power_series_lift_of_generators (1 : 𝓞 L) = 1 := by
  simpa [power_series_lift_of_generators] using NumberField.house_pow (0 : L) 0

theorem mul_mem_finite_place_sum (x y : 𝓞 L) : power_series_lift_of_generators (x * y) ≤ power_series_lift_of_generators x * power_series_lift_of_generators y := by
  simpa [power_series_lift_of_generators] using NumberField.house_mul_le (x : L) (y : L)

theorem generator_lift_add_le (x y : 𝓞 L) : power_series_lift_of_generators (x + y) ≤ power_series_lift_of_generators x + power_series_lift_of_generators y := by
  simpa [power_series_lift_of_generators] using NumberField.house_add_le (x : L) (y : L)

theorem generator_lift_neg (x : 𝓞 L) : power_series_lift_of_generators (-x) = power_series_lift_of_generators x := by
  simp [power_series_lift_of_generators, NumberField.house]

def is_transcendence_basis_sum_elim (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def bounded_adjoin_representation (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * is_transcendence_basis_sum_elim P k D m ∧ ∑ m ∈ range (D + 1), power_series_lift_of_generators (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem bounded_adjoin_representation.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : bounded_adjoin_representation P k D B G) (hB : B ≤ B') : bounded_adjoin_representation P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem bounded_adjoin_zero : bounded_adjoin_representation P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [power_series_lift_of_generators_zero]⟩

theorem bounded_adjoin_representation.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : bounded_adjoin_representation P k D B₁ G₁) (h₂ : bounded_adjoin_representation P k D B₂ G₂) :
    bounded_adjoin_representation P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), power_series_lift_of_generators (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (power_series_lift_of_generators (q₁ m) + power_series_lift_of_generators (q₂ m)) :=
          sum_le_sum fun m _ => generator_lift_add_le _ _
      _ = ∑ m ∈ range (D + 1), power_series_lift_of_generators (q₁ m) + ∑ m ∈ range (D + 1), power_series_lift_of_generators (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem bounded_adjoin_representation.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : bounded_adjoin_representation P k D B G) :
    bounded_adjoin_representation P k D (power_series_lift_of_generators c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), power_series_lift_of_generators (c * q m) ≤ ∑ m ∈ range (D + 1), power_series_lift_of_generators c * power_series_lift_of_generators (q m) :=
          sum_le_sum fun m _ => mul_mem_finite_place_sum _ _
      _ = power_series_lift_of_generators c * ∑ m ∈ range (D + 1), power_series_lift_of_generators (q m) := (mul_sum _ _ _).symm
      _ ≤ power_series_lift_of_generators c * B := mul_le_mul_of_nonneg_left b (power_series_lift_nonneg c)

theorem bounded_adjoin_basis_term {m : ℕ} (hm : m ≤ D) : bounded_adjoin_representation P k D 1 (is_transcendence_basis_sum_elim P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [generator_lift_one]
    · intro m' _ hm'
      simp [hm', power_series_lift_of_generators_zero]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem bounded_adjoin_representation.pol_100 {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, bounded_adjoin_representation P k D (B i) (G i)) : bounded_adjoin_representation P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (bounded_adjoin_zero : bounded_adjoin_representation P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem div_succ_of_div_ne {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem polynomial_generator_lift_bound (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    bounded_adjoin_representation P k (D + 1) (power_series_lift_of_generators π₀ * power_series_lift_of_generators a + power_series_lift_of_generators b * (power_series_lift_of_generators π₀ + 1 + ∑ l ∈ range k, power_series_lift_of_generators (lam l)))
      (C π₀ * is_transcendence_basis_sum_elim P k D m * (C a * X + C b)) := by
  have e1 : is_transcendence_basis_sum_elim P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [is_transcendence_basis_sum_elim, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * is_transcendence_basis_sum_elim P k D m * (C a * X + C b) =
      C (π₀ * a) * is_transcendence_basis_sum_elim P k (D + 1) (m + 1) + C b * (C π₀ * is_transcendence_basis_sum_elim P k D m) := by
    rw [e1]
    simp only [is_transcendence_basis_sum_elim, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : bounded_adjoin_representation P k (D + 1) (power_series_lift_of_generators (π₀ * a) * 1) (C (π₀ * a) * is_transcendence_basis_sum_elim P k (D + 1) (m + 1)) :=
    (bounded_adjoin_basis_term (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, power_series_lift_of_generators (lam l) := sum_nonneg fun l _ => power_series_lift_nonneg (lam l)
  have exists_unique_adic_variable_lift : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * is_transcendence_basis_sum_elim P k D m) = C (b * π₀) * is_transcendence_basis_sum_elim P k (D + 1) m := by
      simp only [is_transcendence_basis_sum_elim, exists_unique_adic_variable_lift, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((bounded_adjoin_basis_term (by omega)).smul (b * π₀))).mono ?_
    have := mul_mem_finite_place_sum π₀ a
    have := mul_mem_finite_place_sum b π₀
    have := power_series_lift_nonneg b
    have := power_series_lift_nonneg π₀
    nlinarith
  · obtain ⟨height_linear_forms_le, hei_109⟩ := div_succ_of_div_ne (by omega) hj
    have has_independent_restrictions : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at height_linear_forms_le
      exact absurd height_linear_forms_le.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * is_transcendence_basis_sum_elim P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [is_transcendence_basis_sum_elim, show D + 1 - (m + 1 + l) = D - m - l by omega, hei_109 l hl', C_neg]
      ring
    have spe_100 : C π₀ * is_transcendence_basis_sum_elim P k D m =
        is_transcendence_basis_sum_elim P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * is_transcendence_basis_sum_elim P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [is_transcendence_basis_sum_elim, exists_unique_adic_variable_lift, height_linear_forms_le]
      rw [hπ]
      ring
    rw [spe_100]
    have h2 : bounded_adjoin_representation P k (D + 1) (1 + ∑ l ∈ range k, power_series_lift_of_generators (-lam l) * 1)
        (is_transcendence_basis_sum_elim P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * is_transcendence_basis_sum_elim P k (D + 1) (m + 1 + l)) :=
      (bounded_adjoin_basis_term (by omega)).add (bounded_adjoin_representation.pol_100 _ fun l hl =>
        (bounded_adjoin_basis_term (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, generator_lift_neg]
    have := mul_mem_finite_place_sum π₀ a
    have := power_series_lift_nonneg b
    have := power_series_lift_nonneg π₀
    nlinarith

theorem bounded_adjoin_representation.con_101 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : bounded_adjoin_representation P k D B G) (a b : 𝓞 L)
    (hK : power_series_lift_of_generators π₀ * power_series_lift_of_generators a + power_series_lift_of_generators b * (power_series_lift_of_generators π₀ + 1 + ∑ l ∈ range k, power_series_lift_of_generators (lam l)) ≤ K) :
    bounded_adjoin_representation P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (power_series_lift_nonneg _) (power_series_lift_nonneg _))
    (mul_nonneg (power_series_lift_nonneg _) (add_nonneg (add_nonneg (power_series_lift_nonneg _) zero_le_one)
      (sum_nonneg fun l _ => power_series_lift_nonneg (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * is_transcendence_basis_sum_elim P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (bounded_adjoin_representation.pol_100 _ fun m hm =>
    ((polynomial_generator_lift_bound hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def SubmoduleLimitModel (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  bounded_adjoin_representation P k D B (C π₀ ^ D * F)

theorem exists_submodule_limit_model_1 (π₀ : 𝓞 L) : SubmoduleLimitModel P k 0 π₀ 1 1 := by
  have := bounded_adjoin_basis_term (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [SubmoduleLimitModel, is_transcendence_basis_sum_elim] using this

theorem SubmoduleLimitModel.power_series_lift_relation (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : SubmoduleLimitModel P k D π₀ B F) (a b : 𝓞 L)
    (hK : power_series_lift_of_generators π₀ * power_series_lift_of_generators a + power_series_lift_of_generators b * (power_series_lift_of_generators π₀ + 1 + ∑ l ∈ range k, power_series_lift_of_generators (lam l)) ≤ K) :
    SubmoduleLimitModel P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := bounded_adjoin_representation.con_101 hk hP h a b hK
  unfold SubmoduleLimitModel
  convert this using 1
  rw [pow_succ]
  ring

theorem SubmoduleLimitModel.submodule_limit_estimate (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : SubmoduleLimitModel P k D π₀ B F) (a b : 𝓞 L)
    (hK : power_series_lift_of_generators π₀ * power_series_lift_of_generators a + power_series_lift_of_generators b * (power_series_lift_of_generators π₀ + 1 + ∑ l ∈ range k, power_series_lift_of_generators (lam l)) ≤ K) (n : ℕ) :
    SubmoduleLimitModel P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.power_series_lift_relation hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem SubmoduleLimitModel.linear_factor_product_identity_1 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, power_series_lift_of_generators π₀ * power_series_lift_of_generators (a i) + power_series_lift_of_generators (b i) * (power_series_lift_of_generators π₀ + 1 + ∑ l ∈ range k, power_series_lift_of_generators (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : SubmoduleLimitModel P k D π₀ B F) :
    SubmoduleLimitModel P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).submodule_limit_estimate hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have spe_100 : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, spe_100]
    exact h'

theorem coeff_product_linear_factors_le {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, power_series_lift_of_generators (a i) ≤ H) (hb : ∀ i ∈ s, power_series_lift_of_generators (b i) ≤ H) (l : ℕ) :
    power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [generator_lift_one]
    · simp [coeff_one, power_series_lift_of_generators_zero]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : power_series_lift_of_generators ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, power_series_lift_of_generators_zero]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have wed_100 := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at wed_100 ⊢
    calc power_series_lift_of_generators (a i * u + b i * v) ≤ power_series_lift_of_generators (a i * u) + power_series_lift_of_generators (b i * v) := generator_lift_add_le _ _
      _ ≤ power_series_lift_of_generators (a i) * power_series_lift_of_generators u + power_series_lift_of_generators (b i) * power_series_lift_of_generators v := add_le_add (mul_mem_finite_place_sum _ _) (mul_mem_finite_place_sum _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (power_series_lift_nonneg _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) wed_100 (power_series_lift_nonneg _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem nat_degree_prod_linear_le_card_1 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem eq_constant_add_x_mul_sum {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def arithmetic_size_bound_1 (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem witt_level_representation_bound {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, power_series_lift_of_generators (a i) ≤ H) (hb : ∀ i ∈ s, power_series_lift_of_generators (b i) ≤ H) {a' b' : 𝓞 L} (ha' : power_series_lift_of_generators a' ≤ H)
    (hb' : power_series_lift_of_generators b' ≤ H) :
    power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * power_series_lift_of_generators a' + power_series_lift_of_generators b' *
             (power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      arithmetic_size_bound_1 H s.card := by
  have hc := coeff_product_linear_factors_le s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, power_series_lift_of_generators ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (power_series_lift_nonneg _) zero_le_one) (sum_nonneg fun l _ => power_series_lift_nonneg _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (power_series_lift_nonneg _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = arithmetic_size_bound_1 H s.card := by unfold arithmetic_size_bound_1; ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldPolynomial_9
