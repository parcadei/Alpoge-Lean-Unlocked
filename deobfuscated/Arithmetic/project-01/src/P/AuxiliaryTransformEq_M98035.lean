import P.PrimeBlockHypotheses_M94776
import P.TotalDegreeSumLe_M09758

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open MvPolynomial w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

namespace bounded_degree_certificate

theorem rename_eval_1 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem auxiliary_transform_eq (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.auxiliary_variable_polynomial_transform = SevenIndexConstraint.auxiliary_variable_polynomial_transform := rfl

theorem common_denominator_eq (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.exists_common_polynomial_denominator = SevenIndexConstraint.exists_common_polynomial_denominator := rfl

theorem left_index_constraint_preserved (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.left_index_constraint = SevenIndexConstraint.left_index_constraint := rfl

theorem right_index_constraint_preserved (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.right_index_constraint = SevenIndexConstraint.right_index_constraint := rfl

end bounded_degree_certificate

open bounded_degree_certificate in
theorem bounded_degree_certificate_1 : bounded_degree_certificate := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_factorization K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => seven_constraint_index r y.1) Q₁, rename (fun y => seven_constraint_index r y.1) Q₂,
    rename (fun y => seven_constraint_index r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : ridout_form_condition.SevenIndexConstraint r × Fin 1 => seven_constraint_index r y.1)) hQ
  simp only [w_arith.ridout_form_condition.NaturalScalarFamilyCondition.enlarged_index_coordinate_polynomial, w_arith.ridout_form_condition.NaturalScalarFamilyCondition.scalar_coordinate_polynomial, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, rename_eval_1, auxiliary_transform_eq, common_denominator_eq, left_index_constraint_preserved,
    right_index_constraint_preserved] at hR
  have wed_100 : (fun i => rename (fun y : ridout_form_condition.SevenIndexConstraint r × Fin 1 => seven_constraint_index r y.1)
      (![X (ridout_form_condition.SevenIndexConstraint.auxiliary_variable_polynomial_transform, 0), X (ridout_form_condition.SevenIndexConstraint.exists_common_polynomial_denominator, 0)] i)) =
      ![(X SevenIndexConstraint.auxiliary_variable_polynomial_transform : MvPolynomial (SevenIndexConstraint r) K), X SevenIndexConstraint.exists_common_polynomial_denominator] := by
    funext i
    fin_cases i <;> simp [auxiliary_transform_eq, common_denominator_eq]
  rw [wed_100] at hR
  exact hR

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
