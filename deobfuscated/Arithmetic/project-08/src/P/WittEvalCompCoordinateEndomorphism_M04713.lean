module
public import P.PolynomialCoordinateEndomorphism_M93498
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_eval_comp_coordinate_endomorphism : number_field_polynomial_condition_18 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := ev_variable (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold polynomial_coordinate_endomorphism
  have e2 := ev_variable (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) * exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : Pol_101 K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : Pol_101 K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact truncate_eval_universal_witt (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

end w_arith
