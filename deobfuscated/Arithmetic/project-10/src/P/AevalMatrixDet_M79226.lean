module
public import P.ProjectiveImageCriterion_M11438
public import P.DerivationMvPolynomialAeval_M20996

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.LieSubalgebraReduction
open MvPolynomial w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Derivation

theorem sum_smul_derivation_apply {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def auxiliary_variable_polynomial_2 (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def combined_relation_ideal : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (auxiliary_variable_polynomial_2 S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def selected_jacobian_matrix : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((auxiliary_variable_polynomial_2 S) i)

def polynomial_variable_substitution (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (selected_jacobian_matrix S).det else 0)
    (-(Matrix.mulVec (selected_jacobian_matrix S).adjugate fun i => pderiv (.inl t) ((auxiliary_variable_polynomial_2 S) i)))

def left_variable_derivation (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (polynomial_variable_substitution S) t l • pderiv l

theorem derivation_eq_sum_pderiv (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (left_variable_derivation S) t q = ∑ l, (polynomial_variable_substitution S) t l * pderiv l q :=
  sum_smul_derivation_apply _ _ _ _

theorem derivation_apply_variable (t : S.σ) (l : S.σ ⊕ S.ν) : (left_variable_derivation S) t (X l) = (polynomial_variable_substitution S) t l := by
  rw [derivation_eq_sum_pderiv]
  simp [pderiv_X, Pi.single_apply]

theorem relation_eval_zero (t : S.σ) (i : S.ν) : (left_variable_derivation S) t ((auxiliary_variable_polynomial_2 S) i) = 0 := by
  have h : Matrix.mulVec (selected_jacobian_matrix S) (Matrix.mulVec (selected_jacobian_matrix S).adjugate fun i => pderiv (.inl t) ((auxiliary_variable_polynomial_2 S) i)) =
      (selected_jacobian_matrix S).det • fun i => pderiv (.inl t) ((auxiliary_variable_polynomial_2 S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (selected_jacobian_matrix S) w = (selected_jacobian_matrix S).det • (fun i => pderiv (.inl t) ((auxiliary_variable_polynomial_2 S) i)) →
      ∑ x, w x * pderiv (.inr x) ((auxiliary_variable_polynomial_2 S) i) = (selected_jacobian_matrix S).det * pderiv (.inl t) ((auxiliary_variable_polynomial_2 S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [derivation_eq_sum_pderiv, Fintype.sum_sum_type]
  simp only [polynomial_variable_substitution, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem lead_ne_independent (hl : S.valid_leading_assignment lead) (t : S.IndependentTriple lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem leading_assignment_membership (hl : S.valid_leading_assignment lead) (t : S.IndependentTriple lead) :
    ∀ a ∈ (combined_relation_ideal S) lead, (left_variable_derivation S) t.1 a ∈ (combined_relation_ideal S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [relation_eval_zero]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, derivation_apply_variable]
      simp only [polynomial_variable_substitution, Sum.elim_inl, if_neg ((lead_ne_independent S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem aeval_matrix_det {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (selected_jacobian_matrix S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [selected_jacobian_matrix, auxiliary_variable_polynomial_2, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem aeval_transformed_relation {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((auxiliary_variable_polynomial_2 S) i) = aeval x (S.ρ i) := by
  rw [auxiliary_variable_polynomial_2, aeval_map_algebraMap]

end w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.LieSubalgebraReduction
