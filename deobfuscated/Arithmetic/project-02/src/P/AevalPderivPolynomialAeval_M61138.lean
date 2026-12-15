import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace aeval_surjective_of_generators_1

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

def exists_bounded_coeffs_of_mem_span (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A :=
  (-1) ^ (j : ℕ) * ((Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
    Fin.succ j.succAbove).det

def aev_100 (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, exists_bounded_coeffs_of_mem_span f j • pderiv j

theorem eval_sum_base_change_derivations {ι : Type} (s : Finset ι)
    (D : ι → Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A))
    (p : MvPolynomial (Fin (n + 1)) A) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem deriv_eq_auxiliary_transform (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    aev_100 f p = auxiliary_polynomial_transform f p := by
  rw [auxiliary_polynomial_transform, Matrix.det_succ_row_zero]
  simp only [aev_100, eval_sum_base_change_derivations, Derivation.smul_apply, smul_eq_mul,
    exists_bounded_coeffs_of_mem_span, Matrix.of_apply, Fin.cons_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
      Fin.succ j.succAbove =
      (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove := by
    ext i k
    simp [Fin.cons_succ]
  rw [this]
  ring

end aeval_surjective_of_generators_1

theorem aeval_surjective_of_generators_1 : base_condition_13 := by
  intro _ A B _ _ _ n P
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) P.val) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hK : ∀ y ∈ Ideal.span (Set.range P.relation), MvPolynomial.aeval P.val y = 0 := by
    intro y hy
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val] at hy
    exact hy
  have hlo_136 : ∀ x ∈ Ideal.span (Set.range P.relation),
      MvPolynomial.aeval P.val (aeval_surjective_of_generators_1.aev_100 P.relation x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [aeval_surjective_of_generators_1.deriv_eq_auxiliary_transform, auxiliary_polynomial_transform,
        Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm]
      · simp
      · ext k
        simp
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, add_zero]
    | smul a y hy ihy =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ihy, hK y hy]
      simp
  have exists_det_difference_representation : ∀ x, MvPolynomial.aeval P.val x = 0 →
      MvPolynomial.aeval P.val (aeval_surjective_of_generators_1.aev_100 P.relation x) = 0 := by
    intro x hx
    refine hlo_136 x ?_
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hx
  exact ⟨Derivation.liftOfSurjective hsurj exists_det_difference_representation, fun p => by
    rw [Derivation.liftOfSurjective_apply, aeval_surjective_of_generators_1.deriv_eq_auxiliary_transform]⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
