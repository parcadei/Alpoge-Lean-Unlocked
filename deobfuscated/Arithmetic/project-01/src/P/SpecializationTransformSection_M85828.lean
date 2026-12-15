import P.RadicalBoundPosOfUnit_M22764

noncomputable section

open Metric
open scoped ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.PolynomialUnivariateView

open w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials w_arith.Hyperbolic_1.Log_1.PolynomialVariables_4

variable {N n : ℕ}

theorem specialization_transform_section (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space_1 C.R) (y : Space_1 N)
    (z : ℂ) : C.specialization_at_marked_point y (transform_section_component U c z) =
      Fin.cons (C.specialization_at_marked_point y (c z) 0) fun j => ∑ a, U z j a • C.specialization_at_marked_point y (c z) a.succ := by
  unfold Pair.specialization_at_marked_point
  congr 1
  funext j
  simp only [transform_section_component, coordinate_representation_sum_smul, Fin.cons_succ]

theorem transformed_section_condition {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (dif_105 : (Matrix.of (U z)).det ≠ 0) : C.Dua_100 (X z) (transform_section_component U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [specialization_transform_section, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have eva_108 : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [eva_108, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero dif_105 hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem transform_section_pairing_eq_mul_vec {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space_1 C.R) (z : ℂ)
    (y : Space_1 N) (ξ : Space_1 C.P) : (fun j => ξ ⬝ᵥ coordinate_representation_binop C.value y (transform_section_component U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ coordinate_representation_binop C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ coordinate_representation_binop C.value y (c z a))
  simp only [transform_section_component, coordinate_representation_sum_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem polynomial_family_bound_of_derivative (hPL : analytic_derivative_condition_3) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ h) {T : ℝ}
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (dif_105 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_subset_144 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (transform_section_component U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ sum_100 (C.specialization_at_marked_point (X z) (transform_section_component U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (transform_section_component U c z) := fun z hz =>
    transformed_section_condition hX hz (dif_105 z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (transform_section_component U c z) (hbasis z hz') fun ξ hξ => ?_
  have h_loc_16015 : MultivariatePolynomialMeasure.eval_polynomial_matrix h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [MultivariatePolynomialMeasure.eval_polynomial_matrix, hn1, Complex.ofReal_one, div_one]
  rw [transform_section_pairing_eq_mul_vec, norm_sq_mul_vec_eq_gram, h_subset_144 z hz, ← h_loc_16015, dual_coordinate_estimate hPL hX hz' hξ]
  exact hermitian_potential_congruence _ _ _

end w_arith.Hyperbolic_1.Log_1.PolynomialUnivariateView
