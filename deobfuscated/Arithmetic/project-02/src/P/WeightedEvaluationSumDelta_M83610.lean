import P.VariableDegreeAndCoeffSumLe_M69772
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialRelations_1
open w_arith.EffectiveForm_1 MvPolynomial
open scoped Classical

variable (local_basis_condition : V.EffectiveForm_1.bombieri_lang_height_conjecture_1) (D : PredicateClosureAxioms) {Γ : AnalyticLocalSection}
include local_basis_condition D

theorem scalar_family_int_cast {m : Γ.P → ℤ} (hm : SublatticeShiftAndTailConditions m) : scalar_family_condition Γ fun π _ => (m π : ℂ) := scalar_family_int local_basis_condition D hm

theorem scalar_family_nat_cast {n : Γ.P → ℕ} (hn : SublatticeShiftAndTailConditions n) : scalar_family_condition Γ fun π _ => (n π : ℂ) :=
  (scalar_family_int local_basis_condition D (m := fun π => (n π : ℤ)) hn.bounded_sum_int_cast).congr fun _ _ => (Int.cast_natCast _).symm

theorem scalar_family_zero : scalar_family_condition Γ fun _ _ => (0 : ℂ) :=
  (scalar_family_int local_basis_condition D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem scalar_family_one : scalar_family_condition Γ fun _ _ => (1 : ℂ) :=
  (scalar_family_int local_basis_condition D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem scalar_family_aeval_1 {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    scalar_family_condition Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  scalar_family_aeval local_basis_condition D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (parameterized_family_sum (parameterized_of_scalar_family h) (parameterized_of_scalar_family h'))

theorem scalar_family_add {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : scalar_family_condition Γ fun π x => φ π x + ψ π x :=
  (scalar_family_aeval_1 local_basis_condition D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem scalar_family_sub {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : scalar_family_condition Γ fun π x => φ π x - ψ π x :=
  (scalar_family_aeval_1 local_basis_condition D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem scalar_family_mul {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : scalar_family_condition Γ fun π x => φ π x * ψ π x :=
  (scalar_family_aeval_1 local_basis_condition D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem scalar_family_neg {φ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) : scalar_family_condition Γ fun π x => -φ π x :=
  (scalar_family_aeval_1 local_basis_condition D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem scalar_family_pow {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : scalar_family_condition Γ φ) (hn : SublatticeShiftAndTailConditions n) : scalar_family_condition Γ fun π x => φ π x ^ n π :=
  (scalar_family_aeval local_basis_condition D (W := fun _ => Unit) (fun π => X () ^ n π)
    (bounded_homogeneous_vanishing (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => bounded_pow_5 local_basis_condition (variable_degree_and_coeff_sum_le local_basis_condition _) _) (parameterized_of_scalar_family h)).congr
    fun _ _ => by simp

omit local_basis_condition D in
theorem weighted_evaluation_sum_delta (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem scalar_family_inv {φ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) : scalar_family_condition Γ fun π x => (φ π x)⁻¹ :=
  scalar_family_of_reindex D fun _ ρ _ ha => (D.or (scalar_family_eq D (scalar_family_mul local_basis_condition D ha (h.pull ρ)) (scalar_family_one local_basis_condition D))
    (D.and (scalar_family_eq D (h.pull ρ) (scalar_family_zero local_basis_condition D)) (scalar_family_eq D ha (scalar_family_zero local_basis_condition D)))).congr fun _ _ => weighted_evaluation_sum_delta _ _

theorem scalar_family_div {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : scalar_family_condition Γ fun π x => φ π x / ψ π x :=
  (scalar_family_mul local_basis_condition D h (scalar_family_inv local_basis_condition D h')).congr fun _ _ => div_eq_mul_inv _ _

omit local_basis_condition in
theorem scalar_family_ite {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : matrix_abs_value Γ R)
    (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : scalar_family_condition Γ fun π x => if R π x then φ π x else ψ π x :=
  scalar_family_of_reindex D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (scalar_family_eq D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (scalar_family_eq D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end w_arith.EffectiveForm_1.PolynomialRelations_1
