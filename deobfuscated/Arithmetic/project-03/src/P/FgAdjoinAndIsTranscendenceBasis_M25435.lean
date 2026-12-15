module
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem bivariate_degree_iff_coeff : bivariate_total_degree_le_1 d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem bivariate_total_degree_le_1.mono (h : bivariate_total_degree_le_1 d q) (hd : d ≤ d') : bivariate_total_degree_le_1 d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem bivariate_total_degree_le_1.minpoly_nat_degree_le_of_size (h : bivariate_total_degree_le_1 d q) : q.natDegree ≤ d := by
  rcases bivariate_degree_iff_coeff.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem bivariate_total_degree_le_1.coeff_degree_le_of_order (h : bivariate_total_degree_le_1 d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases bivariate_degree_iff_coeff.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem bivariate_total_degree_le_1.coeff_eq_zero_of_degree_bound (h : bivariate_total_degree_le_1 d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem bivariate_total_degree_le_1.add (h : bivariate_total_degree_le_1 d q) (h' : bivariate_total_degree_le_1 d q') : bivariate_total_degree_le_1 d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeff_eq_zero_of_degree_bound hlt, h'.coeff_eq_zero_of_degree_bound hlt, add_zero] at hij
  exact hij rfl

theorem bivariate_total_degree_le_1.fg_adjoin_and_is_transcendence_basis (h : bivariate_total_degree_le_1 d q) (h' : bivariate_total_degree_le_1 d q') : bivariate_total_degree_le_1 d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeff_eq_zero_of_degree_bound hlt, h'.coeff_eq_zero_of_degree_bound hlt, sub_zero] at hij
  exact hij rfl

theorem bivariate_total_degree_le_1.mul (h : bivariate_total_degree_le_1 d q) (h' : bivariate_total_degree_le_1 d' q') : bivariate_total_degree_le_1 (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem bivariate_total_degree_le_1.pow (h : bivariate_total_degree_le_1 d q) (m : ℕ) : bivariate_total_degree_le_1 (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem bivariate_total_degree_le_1.pol_100 {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, bivariate_total_degree_le_1 d (f i)) :
    bivariate_total_degree_le_1 d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (bivariate_total_degree_le_1 d) (fun _ _ => bivariate_total_degree_le_1.add) (fun i j hij => by simp at hij) h

theorem bivariate_degree_constant {p : R[X]} (hp : p.natDegree ≤ d) : bivariate_total_degree_le_1 d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem bivariate_degree_y : bivariate_total_degree_le_1 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem bivariate_total_degree_le_1.derivative_coeff_bound (h : bivariate_total_degree_le_1 d q) : bivariate_total_degree_le_1 (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem bivariate_total_degree_le_1.map (h : bivariate_total_degree_le_1 d q) (f : R →+* S) : bivariate_total_degree_le_1 d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem bivariate_total_degree_le_1.matrix_bound_of_split_map {f : R →+* S} (hf : Function.Injective f)
    (h : bivariate_total_degree_le_1 d (q.map (mapRingHom f))) : bivariate_total_degree_le_1 d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem bivariate_total_degree_le_1.iterated_aeval_eq_sum [Algebra R S] (h : bivariate_total_degree_le_1 d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.minpoly_nat_degree_le_of_size)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.coeff_degree_le_of_order j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem bivariate_total_degree_le_1.binary_eval_eq_map_eval [Algebra R S] (h : bivariate_total_degree_le_1 d q) (u v : S) :
    aevalAeval u v q = polynomial_map_of_coefficients d q 1 u v := by
  rw [h.iterated_aeval_eq_sum, polynomial_map_of_coefficients]
  simp only [one_pow, mul_one]

theorem polynomial_map_smul [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    polynomial_map_of_coefficients d q (t * w) (t * u) (t * v) = t ^ d * polynomial_map_of_coefficients d q w u v := by
  simp only [polynomial_map_of_coefficients, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem bivariate_total_degree_le_1.subset_polynomial_expansion {E : Type} [Field E] [Algebra R E] (h : bivariate_total_degree_le_1 d q) {w : E}
    (hw : w ≠ 0) (u v : E) : polynomial_map_of_coefficients d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.binary_eval_eq_map_eval, ← polynomial_map_smul, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section DifferentialExactness

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mem_monomial_span_iff_homogeneous_eval {s : S} :
    s ∈ bounded_monomial_span R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [bounded_monomial_span, Submodule.mem_map]

theorem bounded_monomial_span_one : bounded_monomial_span R e 1 = Submodule.span R (Set.range e) := by
  rw [bounded_monomial_span, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem mul_mem_bounded_monomial_span_1 {s t : S} (hs : s ∈ bounded_monomial_span R e m) (ht : t ∈ bounded_monomial_span R e m') :
    s * t ∈ bounded_monomial_span R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_monomial_span_iff_homogeneous_eval.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_monomial_span_iff_homogeneous_eval.1 ht
  exact mem_monomial_span_iff_homogeneous_eval.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem pow_mem_bounded_monomial_span {s : S} (hs : s ∈ bounded_monomial_span R e m) (j : ℕ) :
    s ^ j ∈ bounded_monomial_span R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_monomial_span_iff_homogeneous_eval.1 hs
  exact mem_monomial_span_iff_homogeneous_eval.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem polynomial_map_mem_bounded_monomial_span {w u v : S} (hw : w ∈ bounded_monomial_span R e 1) (hu : u ∈ bounded_monomial_span R e 1)
    (wed_100 : v ∈ bounded_monomial_span R e 1) (d : ℕ) (q : R[X][Y]) : polynomial_map_of_coefficients d q w u v ∈ bounded_monomial_span R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert mul_mem_bounded_monomial_span_1 (pow_mem_bounded_monomial_span hu i)
    (mul_mem_bounded_monomial_span_1 (pow_mem_bounded_monomial_span wed_100 j) (pow_mem_bounded_monomial_span hw (d - i - j))) using 2
  omega

end DifferentialExactness

end w_arith.scalar_extension_condition_1
