import P.PadicComplexValuation_M12641
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open Projectivization (mk)
def polynomial_expression_bound_map_of_monomials (t : Fin 2 → base_field) : GeneratedDegreeBound base_field 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem linear_generator_homogeneous (t) : (polynomial_expression_bound_map_of_monomials t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem graded_frame_matrix_comparison {t u : Fin 2 → base_field} (h : t ≠ 0) (k : u ≠ 0) : eval u (polynomial_expression_bound_map_of_monomials t) = 0 ↔ mk base_field u k = mk base_field t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [polynomial_expression_bound_map_of_monomials, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem not_parameter_pair_of_ne_zero {t u : Fin 2 → base_field} (h : t ≠ 0) : ¬ parameter_pair_condition (polynomial_expression_bound_map_of_monomials t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [polynomial_expression_bound_map_of_monomials])
theorem parameter_pair_mul_iff {A B : GeneratedDegreeBound base_field 1} {t} : parameter_pair_condition (A * B) t ↔ parameter_pair_condition A t ∨ parameter_pair_condition B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [parameter_pair_condition, pderiv_mul, a, b]
theorem parameter_pair_smul_iff {G : GeneratedDegreeBound base_field 1} {d : ℕ} (h : G.IsHomogeneous d) {c : base_field} (c0 : c ≠ 0) {t} : parameter_pair_condition G (c • t) ↔ parameter_pair_condition G t := by
  simp only [parameter_pair_condition, eval_smul_of_homogeneous h, fun i => eval_smul_of_homogeneous (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : AlgebraicCoordinates_1.DifferentialLieComparison base_field N e) (e0 : 0 < e) : E291425.DifferentialLieComparison base_field N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.arithmetic_action_ne_zero n (funext h)⟩
theorem parameter_pair_condition_const_mul_iff {c : base_field} (h : c ≠ 0) {G : GeneratedDegreeBound base_field 1} {t} : parameter_pair_condition (C c * G) t ↔ parameter_pair_condition G t := by simp [parameter_pair_condition, pderiv_C_mul, h]

end AlgebraicCoordinates_1.admissible_local_sections.U
