import P.PolynomialWittLift_M40554

noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace corrected_weight_identity

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_universal_eval_map {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : Pol_101 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : Pol_101 K (fun _ : Fin d => n) →+* K)
        (exists_universal_support_polynomial p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval_congr_1 {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end corrected_weight_identity

open corrected_weight_identity in
theorem multivariate_elimination : witt_lift_polynomial_family_condition := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_universal_eval_map]
    exact truncate_eval_congr_1 (fun i => truncate_eval_universal_witt (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff, WittCoordinateLift.map,
    WittVector.map_coeff, polynomial_witt_lift, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff, map_pow, hj]

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
