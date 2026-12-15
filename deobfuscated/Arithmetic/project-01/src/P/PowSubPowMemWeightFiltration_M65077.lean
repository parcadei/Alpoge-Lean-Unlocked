import P.CharacteristicPhaseAction_M55994

noncomputable section

namespace w_arith.FixedDegree_1

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def indexed_polynomial_ideal (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem mem_indexed_ideal_zero (p : MvPolynomial ι A) : p ∈ indexed_polynomial_ideal 0 :=
  fun _ _ => Nat.zero_le _

private theorem indexed_polynomial_ideal_antitone {m n : ℕ} (h : m ≤ n) :
    (indexed_polynomial_ideal n : Ideal (MvPolynomial ι A)) ≤ indexed_polynomial_ideal m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem mul_mem_indexed_ideal {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ indexed_polynomial_ideal m)
    (hq : q ∈ indexed_polynomial_ideal n) : p * q ∈ indexed_polynomial_ideal (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem variable_mem_indexed_ideal_one (j : ι) : (X j : MvPolynomial ι A) ∈ indexed_polynomial_ideal 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeff_eq_zero_of_degree_lt_1 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ indexed_polynomial_ideal n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem mul_sub_mul_mem_indexed_ideal {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ indexed_polynomial_ideal β) (hx' : x' ∈ indexed_polynomial_ideal α) (hx : x - x' ∈ indexed_polynomial_ideal (n + α - 1))
    (hy' : y - y' ∈ indexed_polynomial_ideal (n + β - 1)) : x * y - x' * y' ∈ indexed_polynomial_ideal (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (indexed_polynomial_ideal_antitone ?_ (mul_mem_indexed_ideal hx hy))
    (indexed_polynomial_ideal_antitone ?_ (mul_mem_indexed_ideal hx' hy')) <;> omega

private theorem pow_mem_indexed_ideal {x : MvPolynomial ι A} (hx : x ∈ indexed_polynomial_ideal 1) (e : ℕ) :
    x ^ e ∈ indexed_polynomial_ideal e := by
  induction e with
  | zero => exact mem_indexed_ideal_zero _
  | succ e ih => rw [pow_succ]; exact mul_mem_indexed_ideal ih hx

private theorem pow_sub_pow_mem_weight_filtration {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ indexed_polynomial_ideal 1)
    (hy : y ∈ indexed_polynomial_ideal 1) (hxy : x - y ∈ indexed_polynomial_ideal n) (e : ℕ) :
    x ^ e - y ^ e ∈ indexed_polynomial_ideal (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mul_sub_mul_mem_indexed_ideal (α := e) (β := 1) hx (pow_mem_indexed_ideal hy e) ih (by simpa using hxy)

private theorem prod_pow_mem_indexed_ideal {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ indexed_polynomial_ideal 1)
    (wed_100 : ∀ i, v i ∈ indexed_polynomial_ideal 1) (huv : ∀ i, u i - v i ∈ indexed_polynomial_ideal n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ indexed_polynomial_ideal (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ indexed_polynomial_ideal (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using mem_indexed_ideal_zero 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mul_mem_indexed_ideal (pow_mem_indexed_ideal (hu i) _) ih.1,
      mul_sub_mul_mem_indexed_ideal ih.1 (pow_mem_indexed_ideal (wed_100 i) _) (pow_sub_pow_mem_weight_filtration (hu i) (wed_100 i) (huv i) _)
        ih.2⟩

private theorem aeval_eq_sum_over_support (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem aeval_preserves_indexed_ideal {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ indexed_polynomial_ideal 1)
    {p : MvPolynomial ι A} (hp : p ∈ indexed_polynomial_ideal k) : aeval u p ∈ indexed_polynomial_ideal k := by
  rw [aeval_eq_sum_over_support]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (prod_pow_mem_indexed_ideal (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact indexed_polynomial_ideal_antitone (hp a ha) this

private theorem weight_filtration_congr {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ indexed_polynomial_ideal 1) (wed_100 : ∀ i, v i ∈ indexed_polynomial_ideal 1) (huv : ∀ i, u i - v i ∈ indexed_polynomial_ideal n)
    {p : MvPolynomial ι A} (hp : p ∈ indexed_polynomial_ideal k) :
    aeval u p - aeval v p ∈ indexed_polynomial_ideal (n + k - 1) := by
  rw [aeval_eq_sum_over_support, aeval_eq_sum_over_support, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (indexed_polynomial_ideal_antitone ?_ (prod_pow_mem_indexed_ideal hu wed_100 huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem aeval_aeval_int (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def matrix_apply_polynomial (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem matrix_apply_polynomial_mul (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    matrix_apply_polynomial M (matrix_apply_polynomial N y) i = matrix_apply_polynomial (M * N) y i := by
  simp only [matrix_apply_polynomial, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem matrix_apply_polynomial_one [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    matrix_apply_polynomial 1 y i = y i := by
  simp [matrix_apply_polynomial, Matrix.one_apply]

private theorem matrix_apply_polynomial_sub (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    matrix_apply_polynomial M y i - matrix_apply_polynomial M z i = matrix_apply_polynomial M (fun j => y j - z j) i := by
  simp [matrix_apply_polynomial, mul_sub, Finset.sum_sub_distrib]

private theorem matrix_apply_polynomial_mem_ideal {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : matrix_apply_polynomial M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem aeval_matrix_apply_polynomial (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (matrix_apply_polynomial M X i) = matrix_apply_polynomial M g i := by
  simp [matrix_apply_polynomial, algebraMap_eq]

private theorem matrix_apply_variable_coeff (M : Matrix ι ι A) (i j : ι) :
    (matrix_apply_polynomial M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [matrix_apply_polynomial, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem coeff_matrix_apply_eq_zero_of_degree_ne_one (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (matrix_apply_polynomial M X i).coeff a = 0 := by
  classical
  simp only [matrix_apply_polynomial, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def mv_polynomial_transform (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def mv_polynomial_family_coordinate (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - matrix_apply_polynomial (mv_polynomial_transform h) X i

private theorem polynomial_eq_linear_add_remainder (h : ι → MvPolynomial ι A) (i : ι) :
    h i = matrix_apply_polynomial (mv_polynomial_transform h) X i + mv_polynomial_family_coordinate h i := by
  simp [mv_polynomial_family_coordinate]

private theorem coordinate_mem_quadratic_ideal {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    mv_polynomial_family_coordinate h i ∈ indexed_polynomial_ideal 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [mv_polynomial_family_coordinate, coeff_sub, h0, coeff_matrix_apply_eq_zero_of_degree_ne_one _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [mv_polynomial_family_coordinate, coeff_sub, matrix_apply_variable_coeff, mv_polynomial_transform, Matrix.of_apply, sub_self]

end Matrix

private def filtered_coeff_condition (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ indexed_polynomial_ideal k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem alg_of_size_add {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have spe_100 : 3 * c * d = 3 * (c * d) := by ring
  have finite_prime_condition_of_max_valuation_diff : 2 * c * k = 2 * (c * k) := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : 3 * c * e = 3 * (c * e) := by ring
  have eval_zero_combination_eq_sq : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq]
  omega

private theorem degree_loss_bound {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem step_eq_read {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem filtered_coeff_condition.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : filtered_coeff_condition Φ c k f)
    (hg : filtered_coeff_condition Φ c l g) : filtered_coeff_condition Φ c (k + l) (f * g) := by
  refine ⟨mul_mem_indexed_ideal hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← alg_of_size_add (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem filtered_coeff_condition.polynomial_congruence_prod_pow {u : ι → MvPolynomial ι A}
    (hu : ∀ i, filtered_coeff_condition Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    filtered_coeff_condition Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have bounded_field_representation_one : filtered_coeff_condition Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨mem_indexed_ideal_zero 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have ten_101 : ∀ i n, filtered_coeff_condition Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using bounded_field_representation_one
    | succ n ih => rw [pow_succ]; exact filtered_coeff_condition.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using bounded_field_representation_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact filtered_coeff_condition.mul hmul (ten_101 i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem remainder_coeff_mem (j : ι) (b : ι →₀ ℕ) : (mv_polynomial_family_coordinate h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (mv_polynomial_family_coordinate h j).support
  · have := coordinate_mem_quadratic_ideal h0 j b hb
    rw [mv_polynomial_family_coordinate, coeff_sub, coeff_matrix_apply_eq_zero_of_degree_ne_one _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem inverse_step_coeff_mem {g : ι → MvPolynomial ι A}
    (hg : ∀ i, filtered_coeff_condition Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (mv_polynomial_family_coordinate h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [aeval_eq_sum_over_support, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := coordinate_mem_quadratic_ideal h0 j b hb
    have hP := filtered_coeff_condition.polynomial_congruence_prod_pow h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (degree_loss_bound hb2 (hP.1 a ha))
        (hmul _ _ _ _ (remainder_coeff_mem h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def polynomial_matrix_component (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  matrix_apply_polynomial B (fun j => X j - aeval g (mv_polynomial_family_coordinate h j)) i

include hmono h1 h0 hc in
private theorem filtered_matrix_component {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, filtered_coeff_condition Φ c 1 (g i)) (i : ι) :
    filtered_coeff_condition Φ c 1 (polynomial_matrix_component h B g i) := by
  have h_loc_11950 : polynomial_matrix_component h B g i ∈ indexed_polynomial_ideal 1 :=
    matrix_apply_polynomial_mem_ideal B (fun j => sub_mem (variable_mem_indexed_ideal_one j) (indexed_polynomial_ideal_antitone (by norm_num)
      (aeval_preserves_indexed_ideal (fun l => (hg l).1) (coordinate_mem_quadratic_ideal h0 j)))) i
  refine ⟨h_loc_11950, fun a => ?_⟩
  by_cases ha : a ∈ (polynomial_matrix_component h B g i).support
  · have hd := h_loc_11950 a ha
    rw [polynomial_matrix_component, matrix_apply_polynomial, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (step_eq_read hd)
      (hmul _ _ _ _ (hB i j) (inverse_step_coeff_mem hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem auxiliary_polynomial_degree_estimate {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, filtered_coeff_condition Φ c 1 ((polynomial_matrix_component h B)^[n] 0 i)) ∧
      ∀ i, (polynomial_matrix_component h B)^[n + 1] 0 i - (polynomial_matrix_component h B)^[n] 0 i ∈ indexed_polynomial_ideal (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, filtered_coeff_condition Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (filtered_matrix_component hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (polynomial_matrix_component h B)^[n + 1] 0 = polynomial_matrix_component h B ((polynomial_matrix_component h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (polynomial_matrix_component h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := filtered_matrix_component hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [polynomial_matrix_component, polynomial_matrix_component, matrix_apply_polynomial_sub]
    refine matrix_apply_polynomial_mem_ideal B (fun j => ?_) i
    have := weight_filtration_congr (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (coordinate_mem_quadratic_ideal h0 j)
    have e : X j - aeval (polynomial_matrix_component h B s) (mv_polynomial_family_coordinate h j) - (X j - aeval s (mv_polynomial_family_coordinate h j)) =
        -(aeval (polynomial_matrix_component h B s) (mv_polynomial_family_coordinate h j) - aeval s (mv_polynomial_family_coordinate h j)) := by ring
    rw [e]
    exact neg_mem (indexed_polynomial_ideal_antitone (by omega) this)

end Bounds

private theorem matrix_substitution_coeff_mem_filtration [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (h_loc_12207 : B * mv_polynomial_transform h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, filtered_coeff_condition Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ indexed_polynomial_ideal (t + 1)) ∧
      ∀ i, g i - matrix_apply_polynomial B X i ∈ indexed_polynomial_ideal 2 := by
  have h_loc_12512 : mv_polynomial_transform h * B = 1 := mul_eq_one_comm.1 h_loc_12207
  obtain ⟨hbs, hdiff⟩ := auxiliary_polynomial_degree_estimate hmono h1 hmul h0 hc hB t
  refine ⟨(polynomial_matrix_component h B)^[t + 1] 0, (auxiliary_polynomial_degree_estimate hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (polynomial_matrix_component h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := filtered_matrix_component hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have coefficient_linear_map_3 : matrix_apply_polynomial (mv_polynomial_transform h) (polynomial_matrix_component h B s) i = X i - aeval s (mv_polynomial_family_coordinate h i) := by
      rw [show polynomial_matrix_component h B s = matrix_apply_polynomial B (fun j => X j - aeval s (mv_polynomial_family_coordinate h j)) from rfl,
        matrix_apply_polynomial_mul, h_loc_12512, matrix_apply_polynomial_one]
    rw [polynomial_eq_linear_add_remainder h i, map_add, aeval_matrix_apply_polynomial, coefficient_linear_map_3]
    have := weight_filtration_congr (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (coordinate_mem_quadratic_ideal h0 i)
    have e : X i - aeval s (mv_polynomial_family_coordinate h i) + aeval (polynomial_matrix_component h B s) (mv_polynomial_family_coordinate h i) - X i =
        aeval (polynomial_matrix_component h B s) (mv_polynomial_family_coordinate h i) - aeval s (mv_polynomial_family_coordinate h i) := by ring
    rw [e]
    exact indexed_polynomial_ideal_antitone (by omega) this
  · rw [polynomial_matrix_component, matrix_apply_polynomial_sub]
    refine matrix_apply_polynomial_mem_ideal B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aeval_preserves_indexed_ideal (fun l => (hbs l).1) (coordinate_mem_quadratic_ideal h0 j))

theorem polynomial_complexity_condition_holds : polynomial_inverse_mod_high_degree := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB h_loc_12207
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have h_loc_2742 : B * mv_polynomial_transform h = 1 := h_loc_12207
  obtain ⟨g, hgb, h_loc_23285, h_loc_1820⟩ := matrix_substitution_coeff_mem_filtration Φ c t h B hmono h1 hmul h0 hc hB h_loc_2742
  have h_loc_5382 : mv_polynomial_transform g = B := by
    ext i j
    have := coeff_eq_zero_of_degree_lt_1 (h_loc_1820 i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, matrix_apply_variable_coeff, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeff_eq_zero_of_degree_lt_1 (hgb i).1 (by simp)
  obtain ⟨k, residue_matrix_finset_property, hgk, -⟩ := matrix_substitution_coeff_mem_filtration (fun _ => (⊤ : AddSubgroup A)) 0 t g (mv_polynomial_transform h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [h_loc_5382]; exact mul_eq_one_comm.1 h_loc_2742)
  have hg1 : ∀ i, g i ∈ indexed_polynomial_ideal 1 := fun i => (hgb i).1
  have val_151 : ∀ i, k i ∈ indexed_polynomial_ideal 1 := fun i => (residue_matrix_finset_property i).1
  have h_le_3732 : ∀ i, h i ∈ indexed_polynomial_ideal 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ indexed_polynomial_ideal (t + 1) := by
    intro i
    have h_mem_1358 : ∀ j, aeval k (g j) ∈ indexed_polynomial_ideal 1 := fun j => aeval_preserves_indexed_ideal val_151 (hg1 j)
    have e1 := weight_filtration_congr h_mem_1358 variable_mem_indexed_ideal_one hgk (h_le_3732 i)
    rw [aeval_X_left_apply, ← aeval_aeval_int] at e1
    have e2 := aeval_preserves_indexed_ideal val_151 (h_loc_23285 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => h_loc_23285 i a ha, fun a ha => ?_⟩⟩
  have spe_100 := weight_filtration_congr h_le_3732 val_151 hhk (hg1 i)
  have := add_mem spe_100 (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ indexed_polynomial_ideal (t + 1)) a ha

end w_arith.FixedDegree_1
