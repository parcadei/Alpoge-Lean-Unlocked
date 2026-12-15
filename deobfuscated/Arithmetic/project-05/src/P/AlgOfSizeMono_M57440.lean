module
public import P.ExplicitInequalities_M28577

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion.Algebraic_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights

section Size

theorem alg_111 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have e : ∀ (S : MvPolynomial σ ℤ), S.support ⊆ P.support ∪ Q.support →
      ∑ a ∈ S.support, (S.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (S.coeff a).natAbs := fun S hS =>
    Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e P Finset.subset_union_left, e Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [support_monomial, hc, coeff_monomial]

def universal_coefficient_polynomial (m : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ n ∈ Finset.range m, monomial (Finsupp.single none n + Finsupp.single (some n) 1) (n : ℤ)

theorem sum_nat_abs_coeff_le_sq (m : ℕ) : (universal_coefficient_polynomial m).totalDegree ≤ m ∧
    ∑ a ∈ (universal_coefficient_polynomial m).support, ((universal_coefficient_polynomial m).coeff a).natAbs ≤ m * m := by
  induction m with
  | zero => simp [universal_coefficient_polynomial]
  | succ m ih =>
    have e : universal_coefficient_polynomial (m + 1) = universal_coefficient_polynomial m +
        monomial (Finsupp.single none m + Finsupp.single (some m) 1) (m : ℤ) := Finset.sum_range_succ _ _
    rw [e]
    refine ⟨(totalDegree_add _ _).trans (max_le (ih.1.trans (Nat.le_succ m))
      ((totalDegree_monomial_le _ _).trans ?_)), (coe_107 _ _).trans ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    · rw [sum_nat_abs_coeff_monomial_2, Int.natAbs_natCast]
      nlinarith [ih.2]

theorem eval_eq_mul_derivative {K : Type} [Field K] (p : Polynomial K) (x : K) :
    aeval (fun o : Option ℕ => o.elim x p.coeff) (universal_coefficient_polynomial (p.natDegree + 1)) = x * p.derivative.eval x := by
  rw [universal_coefficient_polynomial, map_sum, Polynomial.derivative_eval, Polynomial.sum_over_range _ (fun n => by simp),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  rcases n with _ | n
  · simp
  · simp only [Option.elim, map_natCast, pow_one, Nat.add_sub_cancel]
    push_cast
    ring

end Size

end w_arith.log_derivative_unit_det_criterion.Algebraic_1
