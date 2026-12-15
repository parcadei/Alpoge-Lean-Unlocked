module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem matrix_field_criterion_1 : field_generation_condition_7 := by
  classical
  intro L _ d s g h
  choose c hc using h
  by_contra hA
  have h0 : ∀ A : Fin s → Fin d, Matrix.detRowAlternating (fun a => g (A a)) = (0 : L) := fun A =>
    not_not.1 (not_exists.1 hA A)
  have h1 : Matrix.detRowAlternating (fun j => ∑ i, c j i • g i) = (1 : L) := by
    have : (fun j => ∑ i, c j i • g i) = (1 : Matrix (Fin s) (Fin s) L) := by
      funext j k
      rw [hc, Pi.single_apply, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    rw [this]
    exact Matrix.det_one
  have h2 := (Matrix.detRowAlternating (n := Fin s) (R := L)).toMultilinearMap.map_sum (g := fun j i => c j i • g i)
  simp only [AlternatingMap.coe_multilinearMap, AlternatingMap.map_smul_univ, h0, h1, smul_zero, Finset.sum_const_zero] at h2
  exact one_ne_zero h2

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
