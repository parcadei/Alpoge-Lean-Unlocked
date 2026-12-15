module
public import P.PeriodMatrixFactor_M88359
import P.HeightMulLe_M99787

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.NumberFieldSubextension_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section DifferentialCoordinateSystem
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def has_degree_height_bounds (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def bounded_linear_representation (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem has_degree_height_bounds.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : has_degree_height_bounds n h p)
    (hn : n ≤ n') (hh : h ≤ h') : has_degree_height_bounds n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem degree_height_bounds_zero {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : has_degree_height_bounds n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem degree_height_bounds_const {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    has_degree_height_bounds n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem degree_height_bounds_neg {n : ℕ} {h : ℝ} {p : F[X]} (hp : has_degree_height_bounds n h p) :
    has_degree_height_bounds n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, height_neg]; exact hp.2 j⟩

theorem height_sum_le_sum {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (y a) (∑ i ∈ s, y i)]

theorem height_sum_uniform {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have exh_100 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (height_sum_le_sum s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem degree_height_bounds_sum {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, has_degree_height_bounds n (c * A) (p i)) :
    has_degree_height_bounds n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact height_sum_uniform s _ hA fun i hi => (hp i hi).2 j

theorem degree_height_bounds_sub {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : has_degree_height_bounds n (c * A) p) (hp' : has_degree_height_bounds n (c * A) p') :
    has_degree_height_bounds n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have exh_100 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := height_sub_le_1 (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem degree_height_bounds_mul {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : has_degree_height_bounds n (c * A) p) (hp' : has_degree_height_bounds n' (c' * A) p') :
    has_degree_height_bounds (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have h_ne_zero_861 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), height_zero]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (height_sum_uniform _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (height_mul_le_2 _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem degree_height_bounds_derivative {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : has_degree_height_bounds n (c * A) p) : has_degree_height_bounds n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have h_ne_zero_861 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, height_zero]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (height_sum_uniform _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem aeval_ne_zero_of_independent_vars (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem basis_multiplication_expansion (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (h_loc_5482 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, h_loc_5482, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem span_maximal_ideal_iff (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (h_loc_5482 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_loc_14595 : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, h_loc_14595, basis_multiplication_expansion x b v Q E h_loc_5482 C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem polynomial_relation_of_basis (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (wed_100 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_ne_zero_368 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (h_loc_5482 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_loc_14595 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, analytic_geometry⟩ := hf
  have hQx := aeval_ne_zero_of_independent_vars x b hb hM h_ne_zero_368
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set ThetaAdditionLaw : Fin M → ι → F[X] := fun l i => C0 l i % Q with h_le_8075
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => ThetaAdditionLaw l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (ThetaAdditionLaw l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, h_le_8075, map_add, map_mul]
    ring
  rw [basis_multiplication_expansion x b v Q E h_loc_5482 U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (ThetaAdditionLaw l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, wed_100, mul_one]
  have h_loc_18569 : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, analytic_geometry, h1]
  refine ⟨C', fun l i => ?_, h_loc_18569⟩
  have h_le_774 : ∀ l i, (ThetaAdditionLaw l i).natDegree ≤ n := by
    intro l i
    by_cases h_loc_7783 : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree h_ne_zero_368, h_loc_7783]
        rfl
      simp only [h_le_8075, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ h_loc_7783).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (h_le_774 l i).trans (by omega)
  subst hi
  have exists_mvpolynomial_of_bivariate := (span_maximal_ideal_iff x b hb v f Q hQx E R h_loc_5482 h_loc_14595 C').1 h_loc_18569 l
  have h_loc_1940 : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := h_loc_5482 i l'
      rw [wed_100, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, h_loc_1940, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at exists_mvpolynomial_of_bivariate
  have h_ne_zero_107 := eq_sub_of_add_eq exists_mvpolynomial_of_bivariate
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, h_ne_zero_107.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at h_ne_zero_107
    rcases mul_eq_zero.mp h_ne_zero_107 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h h_ne_zero_368
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := h_le_774 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem coeff_linear_combination_1 {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem eq_sum_fin_coeff_mul_pow {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem nat_degree_fin_sum_le {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem height_coeff_fin_sum_le {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ht (w j) ≤ B) (k : ℕ) :
    ht ((∑ j : Fin N, C (w j) * X ^ (j : ℕ)).coeff k) ≤ B := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simpa using hw _
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hB
    · intro j _
      rw [ite_eq_right_iff]
      intro h
      have := j.2
      omega

theorem integral_specialization_height_estimate (hS : linear_system_solution_height_spec) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (wed_100 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_ne_zero_368 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : has_degree_height_bounds n (c * A) Q) (hE : ∀ i l a, has_degree_height_bounds n (c * A) (E i l a))
    (hR : ∀ a, has_degree_height_bounds n (c * A) (R a))
    (h_loc_5482 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_loc_14595 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    bounded_linear_representation F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := aeval_ne_zero_of_independent_vars x b hb hM h_ne_zero_368
  obtain ⟨C', exists_weighted_homogeneous_monic_relation, hC'⟩ := polynomial_relation_of_basis x b hb hM v i₀ wed_100 f Q h_ne_zero_368 E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) h_loc_5482 h_loc_14595 hf
  have exists_mvpolynomial_of_bivariate := (span_maximal_ideal_iff x b hb v f Q hQx E R h_loc_5482 h_loc_14595 C').1 hC'
  have h_mem_2316 : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have h_loc_7048 : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set even_height_reindex := Fintype.equivFinOfCardEq h_mem_2316
  set h_loc_17283 := Fintype.equivFinOfCardEq h_loc_7048
  let h_loc_8448 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((h_loc_17283.symm s).2.2 : ℕ) *
      E (h_loc_17283.symm s).2.1 (h_loc_17283.symm s).1 (even_height_reindex.symm r).1).coeff (even_height_reindex.symm r).2
  let h_loc_18526 : Fin (M * (3 * n + 1)) → F := fun r => (R (even_height_reindex.symm r).1).coeff (even_height_reindex.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      h_loc_8448.mulVec (fun s => w (h_loc_17283.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (even_height_reindex.symm r).1).coeff (even_height_reindex.symm r).2 := by
    intro w r
    rw [coeff_linear_combination_1]
    simp only [Matrix.mulVec, dotProduct, h_loc_8448, Matrix.of_apply]
    exact Equiv.sum_comp h_loc_17283.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (even_height_reindex.symm r).1).coeff (even_height_reindex.symm r).2 * w s)
  have h_loc_2412 : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (eq_sum_fin_coeff_mul_pow _ (by have := exists_weighted_homogeneous_monic_relation l i; omega)).symm
  have h_exists_165 : ∃ w, h_loc_8448.mulVec w = h_loc_18526 := by
    refine ⟨fun s => (C' (h_loc_17283.symm s).1 (h_loc_17283.symm s).2.1).coeff (h_loc_17283.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [h_loc_2412, exists_mvpolynomial_of_bivariate] at this
    exact this
  have h_loc_576 : ∀ r s, ht (h_loc_8448 r s) ≤ c * A := by
    intro r s
    simp only [h_loc_8448, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [height_zero]; positivity
  have h_le_6523 : ∀ r, ht (h_loc_18526 r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, h_loc_7383⟩ := hS F _ _ h_loc_8448 h_loc_18526 (c * A) (by positivity) h_loc_576 h_le_6523 h_exists_165
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (h_loc_17283 s) with hz
  have hzw : (fun s => z (h_loc_17283.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (nat_degree_fin_sum_le _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine height_coeff_fin_sum_le _ (by positivity) (fun j => ?_) k
    refine (h_loc_7383 _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [span_maximal_ideal_iff x b hb v f Q hQx E R h_loc_5482 h_loc_14595]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (even_height_reindex (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [h_loc_18526] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end DifferentialCoordinateSystem

end Corollaries_1.Curves_1.NumberFieldSubextension_1
