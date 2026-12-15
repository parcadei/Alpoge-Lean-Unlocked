module
public import P.IntegralHeightCondition_M15122
public import P.ExistsCoordinateBound_M34543

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

def four_integer_relations : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def five_coefficients (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def five_coordinates_2 (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def five_coordinate_row (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def five_coordinate_index : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem five_coordinates_reindex (a x y : F) (i : Fin 5) :
    five_coordinates_2 a x y (five_coordinate_index i) = five_coordinates a x y i := by
  fin_cases i <;> simp [five_coordinates_2, five_coordinate_index, five_coordinates]

theorem minor_eq_five_coordinates (a x y : F) (i : Fin 5) :
    coordinate_minor (five_coordinates_2 a x y) (five_coordinate_row a x y) (fun _ => five_coordinate_index i) = five_coordinates_1 a x y i := by
  rw [coordinate_minor, Matrix.det_unique]
  fin_cases i <;> simp [five_coordinates_2, five_coordinate_index, five_coordinate_row, five_coordinates_1]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def bounded_integral_polynomial {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma coeff_mass_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma bounded_integral_polynomial.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_integral_polynomial d s P)
    (hQ : bounded_integral_polynomial d t Q) : bounded_integral_polynomial d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (coeff_mass_add_le P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma bounded_integral_polynomial.exi_106 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_integral_polynomial d s P) :
    bounded_integral_polynomial d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma bounded_integral_polynomial.fg_adjoin_and_is_transcendence_basis {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_integral_polynomial d s P)
    (hQ : bounded_integral_polynomial d t Q) : bounded_integral_polynomial d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.exi_106

private lemma sum_nat_abs_coeff_monomial_1 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma bounded_integral_variable_pow {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    bounded_integral_polynomial d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, sum_nat_abs_coeff_monomial_1]; rfl

private lemma bounded_integral_polynomial_var {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    bounded_integral_polynomial d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using bounded_integral_variable_pow hd i

private lemma bounded_integral_polynomial_var_mul_var {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    bounded_integral_polynomial d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, sum_nat_abs_coeff_monomial_1]; rfl

private lemma bounded_integral_polynomial_one {σ : Type} (d : ℕ) : bounded_integral_polynomial d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, sum_nat_abs_coeff_monomial_1]; rfl

private lemma bounded_integral_polynomial.bounded_integral_polynomial_two_mul {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_integral_polynomial d s P) :
    bounded_integral_polynomial d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma bounded_integral_polynomial.bounded_integral_polynomial_three_mul {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_integral_polynomial d s P) :
    bounded_integral_polynomial d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem coordinate_polynomial_bounded {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : Bounded_1 g (four_integer_relations i) := by
  have h_loc_9582 : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, bounded_integral_polynomial 3 s (four_integer_relations i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans h_loc_9582)⟩
  fin_cases i <;> simp only [four_integer_relations]
  · exact ⟨_, by norm_num, (((bounded_integral_variable_pow (by norm_num) _).fg_adjoin_and_is_transcendence_basis (bounded_integral_variable_pow (by norm_num) _)).fg_adjoin_and_is_transcendence_basis
      (bounded_integral_polynomial_var_mul_var (by norm_num) _ _)).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_var (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((bounded_integral_polynomial_var (by norm_num) _).bounded_integral_polynomial_two_mul).fg_adjoin_and_is_transcendence_basis
      ((bounded_integral_variable_pow (by norm_num) _).bounded_integral_polynomial_three_mul)).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_var (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((bounded_integral_polynomial_var (by norm_num) _).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_var (by norm_num) _)).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_one _)⟩
  · exact ⟨_, by norm_num, (((((bounded_integral_variable_pow (by norm_num) _).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_var (by norm_num) _).bounded_integral_polynomial_two_mul).add
      (bounded_integral_polynomial_one _)).fg_adjoin_and_is_transcendence_basis (bounded_integral_variable_pow (by norm_num) _)).fg_adjoin_and_is_transcendence_basis (bounded_integral_polynomial_var_mul_var (by norm_num) _ _)).fg_adjoin_and_is_transcendence_basis
      (bounded_integral_polynomial_var (by norm_num) _)⟩

private lemma pderiv_numeral_eq_zero {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem weierstrass_coordinate_identity [CharZero F] {a b x y : F} (c : F) (h_loc_11649 : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : polynomial_direction_condition_2 four_integer_relations (five_coefficients a b c) (five_coordinates_2 a x y) (five_coordinate_row a x y) := by
  unfold polynomial_direction_condition_2
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [four_integer_relations, five_coefficients, five_coordinates_2]
    all_goals first | linear_combination h_loc_11649 | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (five_coefficients a b c) (five_coordinates_2 a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (four_integer_relations i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [four_integer_relations, five_coefficients, five_coordinates_2, MvPolynomial.pderiv_X, pderiv_numeral_eq_zero]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [five_coordinate_row]
  · fin_cases i <;>
      simp [four_integer_relations, five_coefficients, five_coordinates_2, five_coordinate_row, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, pderiv_numeral_eq_zero] <;>
      field_simp <;> ring

end Corollaries_1.Integral
