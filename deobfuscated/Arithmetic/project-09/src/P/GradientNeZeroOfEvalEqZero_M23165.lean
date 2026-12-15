import P.TopDifferentialForm_M12723

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open MvPolynomial

namespace tangent_cross_product_gradient_condition

theorem cross_product_eq_smul_normal {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (h_ne_zero_105 : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have h_loc_4251 : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, h_ne_zero_105, zero_smul, zero_smul, sub_zero]
  have h_linIndep_45 : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h_loc_4251
  rw [LinearIndependent.pair_iff' hg] at h_linIndep_45
  push Not at h_linIndep_45
  obtain ⟨c, hc⟩ := h_linIndep_45
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem gradient_ne_zero_of_eval_eq_zero {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : ternary_polynomial_condition_1 Λ G) (hz : z ≠ 0) (h_loc_9730 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr h_loc_9730
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem gradient_dot_eq_zero_of_homogeneous {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (h_loc_9730 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, h_loc_9730, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gradient_dot_opposite_eq_zero {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : HomogeneousOppositeMap (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end tangent_cross_product_gradient_condition

theorem number_field_polynomial_identity : tangent_cross_product_gradient_condition := by
  intro N F _ Λ G z y hG hsmooth h_loc_9730 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact tangent_cross_product_gradient_condition.cross_product_eq_smul_normal (tangent_cross_product_gradient_condition.gradient_ne_zero_of_eval_eq_zero hsmooth hz h_loc_9730)
    (tangent_cross_product_gradient_condition.gradient_dot_eq_zero_of_homogeneous hG h_loc_9730) (tangent_cross_product_gradient_condition.gradient_dot_opposite_eq_zero hy) hzy

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
