import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def point_value_alg_hom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem polynomial_eval_eq_metric_eval (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    point_value_alg_hom ξ t S = eval_section_at_point ξ t S := rfl

theorem eval_const_1 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    eval_section_at_point ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def eval_at_generic_point (p : Space_1 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem eval_eq_nested_eval_1 (p : Space_1 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_at_generic_point p S = eval_nested_mv_polynomial (complexify_polynomial S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [eval_nested_mv_polynomial, complexify_polynomial, Polynomial.eval₂_map, hcomp]
  rfl

theorem eval_at_generic_point_C (p : Space_1 n × ℂ) (h : MvPolynomial (Fin n) k) :
    eval_at_generic_point p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [eval_at_generic_point, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}

theorem invariant_specialization_condition.eval_generic_point_eq_zero (int_109 : invariant_specialization_condition ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : point_value_alg_hom ξ t S = 0) {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension) : eval_at_generic_point p S = 0 := by
  obtain ⟨P, hP, -, exists_det_difference_representation⟩ := int_109.2.1
  obtain ⟨Q, rfl⟩ := (exists_det_difference_representation S).1 hS
  have hPp : eval_at_generic_point p P = 0 := by
    rw [eval_eq_nested_eval_1, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem invariant_specialization_condition.generic_eval_eq_of_specialization (int_109 : invariant_specialization_condition ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : point_value_alg_hom ξ t S = point_value_alg_hom ξ t S') {p : Space_1 n × ℂ}
    (hp : p ∈ Z.homogeneous_system_of_integral_extension) : eval_at_generic_point p S = eval_at_generic_point p S' := by
  have hdiff := int_109.eval_generic_point_eq_zero (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem invariant_specialization_condition.eval_constant_at_point (int_109 : invariant_specialization_condition ξ t Δ Z) (p : Space_1 n × ℂ) :
    eval_at_generic_point p (Polynomial.C Δ) = eval p.1 Z.scaled_ball_mean_le_integral := by
  rw [int_109.1]
  exact eval_at_generic_point_C p Δ

end w_arith.Hyperbolic_1
