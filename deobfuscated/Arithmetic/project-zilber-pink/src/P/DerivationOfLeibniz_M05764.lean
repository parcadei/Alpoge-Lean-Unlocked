import P.WeightedIrreducibilityBounds_M56581
import P.PolynomialExpressionBoundMapOfMonomial_M62619
import P.ExistsBoundedIntegerScaledTrace_M12597

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.analytic_germ_over
open MvPolynomial NumberFieldPolynomials_5 K
variable {F : ℕ → ℕ} (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (id : minimal_prime_count_and_generator_bounds) (fl : power_series_valuation_hypothesis) (f : ∀ R, A 31 R ≤ F R)
theorem homogeneous_bound_prod_pow {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : PolynomialExpressionBound a P) (l : a ≤ b) : PolynomialExpressionBound b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem iteration_bound_ge_aux (g : GradedFractionGenerators F) (R) : A 31 R ≤ mem_succ_of_bounded_iteration F R := (up (j := 22 + 9) le_rfl).trans (iterate_bound_add.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (auxiliary_value_le_iteration_bound g (by norm_num))))
include mem_span_bounded_kernel_vectors id fl f
theorem aeval_zero_of_eval_zero : C.local_valuation_bound_17 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := lie_102 (exi_138 (j := 15) b) (polynomial_sum_range_bound n) (S := {P | PolynomialExpressionBound (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | PolynomialExpressionBound (A 15 R) P ∧ aeval ρ P = 0}
  rw [iterate_bound_add, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := bounded_polynomial_vanishing_consequence (R := A 19 R) mem_span_bounded_kernel_vectors (exi_138 b) (polynomial_sum_range_bound n) (Fintype.card_sum.trans_le (ad b (polynomial_sum_range_bound c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => homogeneous_bound_prod_pow (p i) (polynomial_sum_range_bound le_rfl), fun i => homogeneous_bound_prod_pow i.2.1 (up le_rfl)⟩) (homogeneous_bound_prod_pow q (polynomial_sum_range_bound le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up iterate_bound_add.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, homogeneous_bound_prod_pow (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem derivation_of_leibniz_1 : C.arithmetic_valuation_hypothesis_2 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine weight_pairing_of_twisted_conjugacy s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := lie_102 (exi_138 (j := 20) b) (up n') (S := {P | PolynomialExpressionBound (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | PolynomialExpressionBound (A 20 R) P ∧ aeval w P = 0}
  rw [iterate_bound_add, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, PolynomialExpressionBound (A 15 R) P → PolynomialExpressionBound (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ PolynomialExpressionBound (A 20 R) (double_variable_polynomial P) := fun P a =>
    (double_variable_polynomial_bound (exi_138 b) (polynomial_sum_range_bound n) a).imp (homogeneous_bound_prod_pow · iterate_bound_add.le) (homogeneous_bound_prod_pow · iterate_bound_add.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := bounded_polynomial_vanishing_consequence (R := A 23 R) mem_span_bounded_kernel_vectors (exi_138 b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => homogeneous_bound_prod_pow i.2.1 (up le_rfl))
    ((expression_bound_iff_zero_free (exi_138 b)).2 (AckermannBounds_1.zero_free_polydisc_variable (algebraic_relation_of_cofinite_specializations b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (sum_eval_partial_derivatives z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (homogeneous_bound_prod_pow (p c) (polynomial_sum_range_bound le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (iterate_bound_add.le.trans (f R)))))))

end PolynomialMethods.analytic_germ_over
