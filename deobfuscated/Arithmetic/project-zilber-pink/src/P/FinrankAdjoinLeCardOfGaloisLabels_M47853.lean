import P.PadicComplexValuation_M31693
import P.IsDependentOverSetMono_M79974
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.PolynomialExpressionBoundMapOfMonomial_M00421

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem GradedGeneratorBounds.id_le_prime_power_window (h : GradedGeneratorBounds ζ F) (R : ℕ) : R ≤ F R := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (h.transfer_invariant_valuation_predicate.le R)
theorem GradedGeneratorBounds.le (h : GradedGeneratorBounds ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.id_le_prime_power_window k R
theorem GradedGeneratorBounds.mono (h : GradedGeneratorBounds ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.id_le_prime_power_window l R
theorem GradedGeneratorBounds.exi_138 (h : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 R) (k : ℕ) : ContainsSpecialLinear_1 (F^[k] R) := le_trans b (h.le k R)
theorem GradedGeneratorBounds.valuation_le_aeval_pow (h : GradedGeneratorBounds ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.transfer_invariant_valuation_predicate.mono.iterate k l
theorem iterate_mono_index_input (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem GradedGeneratorBounds.generated_subring_le (h : GradedGeneratorBounds ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (NumberFieldPolynomials_5.up p l).trans ((h.transfer_invariant_valuation_predicate.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem GradedGeneratorBounds.ackermann_iterate_bound (h : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 R) {x : ℕ} (p : x ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.generated_subring_le (j := 1) (p.trans (AckermannBounds_1.special_linear_small_rank (h.exi_138 b k) l))
theorem GradedGeneratorBounds.pair_eq_code_of_equality (h : GradedGeneratorBounds ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.transfer_invariant_valuation_predicate.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem GradedGeneratorBounds.valuation_map_le_one_of_mem (h : GradedGeneratorBounds ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.pair_eq_code_of_equality k R)

abbrev coefficient_bound_of_algebraic_independence (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev specialize_integer_variables : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def lie_functional_bound : Prop := ∃ P, PolynomialMatrix_4.finite_encoding_bound.PolynomialExpressionBound d L P ∧ Q = specialize_integer_variables ζ P
theorem specialize_monomial_1 (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : specialize_integer_variables ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem coefficient_bound_sum_elim (u : τ →₀ ℕ) (w : κ →₀ ℕ) : coefficient_bound_of_algebraic_independence (u.sumElim w) = coefficient_bound_of_algebraic_independence u + coefficient_bound_of_algebraic_independence w := Finsupp.sum_sumElim _ _ _
theorem exists_sum_elim_finsupp (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem sum_elim_eq_iff_1 {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem exists_bounded_polynomial_lift_2 {P : MvPolynomial κ ℤ} (h : PolynomialMatrix_4.finite_encoding_bound.PolynomialExpressionBound d L P) (a : d ≤ R) (b : L ≤ R) : PolynomialExpressionBound R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem lie_functional_bound.residue_factors_through_zmod (h : lie_functional_bound ζ d L Q) (a : d ≤ R) (b : L ≤ R) : complex_polynomial_condition_2 ζ R Q := h.imp fun _ h => ⟨exists_bounded_polynomial_lift_2 h.1 a b, h.2⟩
theorem complex_polynomial_condition_2.mono (h : complex_polynomial_condition_2 ζ R Q) (l : R ≤ R') : complex_polynomial_condition_2 ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem complex_polynomial_condition_2.homogeneous_frobenius_lift [Fintype κ] (h : complex_polynomial_condition_2 ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : lie_functional_bound ζ R (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (AckermannBounds_1.mat_101 (AckermannBounds_1.support_card_and_exponents_le (by simpa using n) (h.1.1.trans l)) (l.trans (AckermannBounds_1.translated_subobject_le _)))⟩, h.2⟩
theorem complex_polynomial_condition_2.lie_functional_bound_iterate [Fintype κ] (h : complex_polynomial_condition_2 ζ R Q) (o : GradedGeneratorBounds ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    lie_functional_bound ζ R (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[k + 1] R')) Q :=
  h.homogeneous_frobenius_lift (R' := AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic (F^[k + 1] R')) (l.trans (AckermannBounds_1.translated_subobject_le _)) (by nlinarith [AckermannBounds_1.reduced_gram_coordinate_bound (F^[k + 1] R'), o.valuation_map_le_one_of_mem k R'])
namespace lie_functional_bound
theorem mono (h : lie_functional_bound ζ d L Q) (a : d ≤ d') (b : L ≤ L') : lie_functional_bound ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem exists_bounded_local_ideal_expansion : lie_functional_bound ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .exists_bounded_local_ideal_expansion _ _, (map_zero _).symm⟩
theorem tendsto_of_flat_valuation_transfer : lie_functional_bound ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .tendsto_of_flat_valuation_transfer, (map_one _).symm⟩
theorem X (i : κ) : lie_functional_bound ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : lie_functional_bound ζ d L Q) (h' : lie_functional_bound ζ d L' Q') : lie_functional_bound ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem fg_adjoin_and_is_transcendence_basis (h : lie_functional_bound ζ d L Q) (h' : lie_functional_bound ζ d L' Q') : lie_functional_bound ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.fg_adjoin_and_is_transcendence_basis h', (map_sub _ _ _).symm⟩
theorem mul (h : lie_functional_bound ζ d L Q) (h' : lie_functional_bound ζ d' L' Q') : lie_functional_bound ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem exi_106 (h : lie_functional_bound ζ d L Q) : lie_functional_bound ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.exi_106, (map_neg _ _).symm⟩
theorem pow (h : lie_functional_bound ζ d L Q) (n : ℕ) : lie_functional_bound ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : lie_functional_bound ζ d L Q) (c : ℤ) : lie_functional_bound ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : lie_functional_bound ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (tendsto_of_flat_valuation_transfer (ζ := ζ) (κ := κ)).smul c
theorem linear_differential_operator_identity (c : ℕ) : lie_functional_bound ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem pol_100 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, lie_functional_bound ζ d (L i) (p i)) : lie_functional_bound ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .pol_100 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem witt_filtration_finset_prod {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, lie_functional_bound ζ (d i) (L i) (p i)) :
    lie_functional_bound ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .witt_filtration_finset_prod S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, lie_functional_bound ζ d L (M i j)) :
    lie_functional_bound ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem compare_compatible_matrix_images (w : κ →₀ ℕ) : lie_functional_bound ζ (coefficient_bound_of_algebraic_independence w) 1 (monomial w 1) :=
  ⟨_, (PolynomialMatrix_4.finite_encoding_bound.PolynomialExpressionBound.graded_witt_substitution_bound (Finsupp.sumElim 0 w)).mono (by rw [← coefficient_bound_of_algebraic_independence, coefficient_bound_sum_elim]; simp) le_rfl, by rw [specialize_monomial_1]; simp⟩
theorem polynomial_expression_bound_map_of_monomials (h : lie_functional_bound ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + coefficient_bound_of_algebraic_independence w ≤ d → ∃ e, k + e ≤ d' ∧ lie_functional_bound ζ e L' (ψ (monomial w 1))) : lie_functional_bound ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (pol_100 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := exists_sum_elim_finsupp m
  obtain ⟨e, l, z⟩ := g w (coefficient_bound_of_algebraic_independence u) ((coefficient_bound_sum_elim u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : lie_functional_bound ζ (coefficient_bound_of_algebraic_independence u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (PolynomialMatrix_4.finite_encoding_bound.PolynomialExpressionBound.graded_witt_substitution_bound (u.sumElim 0)).mono (by rw [← coefficient_bound_of_algebraic_independence, coefficient_bound_sum_elim]; simp) le_rfl, by rw [specialize_monomial_1]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [specialize_monomial_1, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : lie_functional_bound ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, lie_functional_bound ζ d' L' (g i)) :
    lie_functional_bound ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.polynomial_expression_bound_map_of_monomials (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨coefficient_bound_of_algebraic_independence w * d', by nlinarith, by
  have := witt_filtration_finset_prod w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show lie_functional_bound ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : lie_functional_bound ζ d L Q) (e : κ → τ) : lie_functional_bound ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem bounded_of_pderiv_relations (h : lie_functional_bound ζ d L Q) (i : κ) : lie_functional_bound ζ d (L * d) (pderiv i Q) := h.polynomial_expression_bound_map_of_monomials (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨coefficient_bound_of_algebraic_independence w, l, by
  have := ((linear_differential_operator_identity (w i)).mul (compare_compatible_matrix_images (ζ := ζ) (w - .single i 1))).mono (d' := coefficient_bound_of_algebraic_independence w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show lie_functional_bound ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem eval_two_relation_of_algebraic_coefficients {Q : MvPolynomial (Option κ) ℂ} (h : lie_functional_bound ζ d L Q) (i : ℕ) : lie_functional_bound ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.polynomial_expression_bound_map_of_monomials (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨coefficient_bound_of_algebraic_independence w, l, by
    show lie_functional_bound ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(compare_compatible_matrix_images _).mono (by rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, exists_bounded_local_ideal_expansion]⟩
  rwa [mul_one] at this
theorem valuation_evaluation_bounded_by_coefficients (h : lie_functional_bound ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end lie_functional_bound

theorem complex_polynomial_condition_2.exists_nonzero_coeff_expansion (h : complex_polynomial_condition_2 ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → coefficient_bound_of_algebraic_independence w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, PolynomialExpressionBound R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @exists_sum_elim_finsupp κ (Fin s)
  have q : (specialize_integer_variables ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), specialize_monomial_1, coeff_monomial]
  have l : ∀ m ∈ P.support, coefficient_bound_of_algebraic_independence (u m) + coefficient_bound_of_algebraic_independence (v m) ≤ R := fun m q => by rw [← coefficient_bound_sum_elim, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (sum_elim_eq_iff_1.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem complex_polynomial_condition_2.finrank_adjoin_le_card_of_galois_labels (h : complex_polynomial_condition_2 ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.exists_nonzero_coeff_expansion w).1 c
theorem lie_functional_bound.finrank_adjoin_le_card_of_galois_labels (h : lie_functional_bound ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := exists_sum_elim_finsupp m
  rw [specialize_monomial_1]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((coefficient_bound_sum_elim u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem complex_polynomial_condition_2.lo (h : complex_polynomial_condition_2 ζ R Q) (o : GradedGeneratorBounds ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.exists_nonzero_coeff_expansion w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem complex_polynomial_condition_2.polynomial_bound_of_coefficients (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, PolynomialExpressionBound R P ∧ aeval ζ P = Q.coeff w) : complex_polynomial_condition_2 ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((coefficient_bound_sum_elim u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := exists_sum_elim_finsupp m
    simp only [coeff_sum, coeff_monomial, sum_elim_eq_iff_1, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (specialize_monomial_1 _ _ _).symm
theorem complex_polynomial_condition_2.polynomial_condition_of_coeff_subset (h : complex_polynomial_condition_2 ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    complex_polynomial_condition_2 ζ (R + d) Q' := .polynomial_bound_of_coefficients a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.exists_nonzero_coeff_expansion v).2
open NumberFieldPolynomials_5 in
theorem lie_102 {σ : Type} [Fintype σ] (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, PolynomialExpressionBound R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations b (a := 1) (by norm_num))
  exact NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (.trans (by omega) (ad b o (polynomial_sum_range_bound le_rfl))) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b o (polynomial_sum_range_bound n))
theorem exists_finset_bounded_polynomials_3 [Fintype κ] (b : ContainsSpecialLinear_1 R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ complex_polynomial_condition_2 ζ R Q := by
  obtain ⟨f, c⟩ := lie_102 b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | PolynomialExpressionBound R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | PolynomialExpressionBound R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | PolynomialExpressionBound R P} => specialize_integer_variables ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem matrix_group_data_comparison : exi_113 T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold exi_113
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem coeff_specialize_option (i : ℕ) : (exi_113 T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [matrix_group_data_comparison, Polynomial.coeff_map]
theorem nat_degree_specialize_le_total_degree : (exi_113 T p).natDegree ≤ T.totalDegree := by
  rw [matrix_group_data_comparison]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem eval_option_specialization_2 (y : ℂ) : (exi_113 T p).eval y = eval (fun o => o.elim y p) T := by
  unfold exi_113
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem derivative_specialization_eq_pderiv : (exi_113 T p).derivative = exi_113 (pderiv none T) p := by
  unfold exi_113
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue
