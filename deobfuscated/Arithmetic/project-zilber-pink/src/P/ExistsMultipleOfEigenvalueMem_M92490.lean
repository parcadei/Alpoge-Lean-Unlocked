import P.ExistsCombinedThetaData_M85176
import P.LocalCongruenceOfIntertwining_M77392
import P.ContDiffAtSmulFderivApply_M33808
import P.ExistsResidueSpecialization_M95536

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial finite_scale_index.polynomial_differential_condition_15.K finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open polynomial_differentiation_condition_1 (FilteredRationalSection)

theorem ev_algebra_map_mul {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) h t x
theorem exists_multiple_of_eigenvalue_mem : polynomial_method_condition := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) d 0 := ⟨l⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : bounded_automorphy_condition (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : MonomialPhaseOperator κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (local_congruence_of_intertwining m) = j) →
      (∀ y, eval (x y) (valuation_bound_polynomial_eval c) = 0) → eval p (valuation_bound_polynomial_eval c) = 0 := bounded_relation_estimate b
  intro _ p _ p' e H j hj P hP v
  have q := reconstruct_from_coefficients (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (valuation_bound_polynomial_eval c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator κ d → _) := by_contra fun z => a (coeff_zero_of_not_mem_range c z)
      exact u m (coeff_bounded_polynomial_eval c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, ev_algebra_map_mul hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, ev_algebra_map_mul hP, v y y.2, mul_zero]

variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {k j : ℕ} {κ : Type} {s : complex_coordinate_condition D.n ℝ → κ → ℂ}
theorem homogeneous_eval_filtered_section_1 (h : ∀ i, FilteredRationalSection D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : FilteredRationalSection D Γ 1 (k * j) fun y => eval (s y) P := by
  refine filtered_section_one_iff.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.affine_pullback_mem from (analytic_on_complex_ball.P.intertwining_condition D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (analytic_on_complex_ball.P.intertwining_condition D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (analytic_on_complex_ball.P.intertwining_condition D).mul_mem hp (filtered_section_one_iff.1 (h o)).1
  · rw [show s (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • s y from funext fun i => (filtered_section_one_iff.1 (h i)).2 γ hγ y hy, ev_algebra_map_mul hP, pow_mul]
theorem det_pow_mul_prod_det_eq (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) {f g : complex_coordinate_condition D.n ℝ → ℂ} (h : D.DifferentiablePointGerm f) (h' : D.DifferentiablePointGerm g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  exact c.det_pow_mul_prod_det_eq h h' e
theorem polynomial_generation_condition_holds : polynomial_generation_condition_6 := fun exists_integral_commutator_expansion intermediate_valuation_condition_holds_2 D Γ k κ _ s Δ d R S variable_degree_and_coeff_le b n l hd fs differential_system_pairing ind ap torsion_vanishing_of_degree_bound => by
  have H := intermediate_valuation_condition_holds_2 (W.differential_anticommutes_with_action D) (Δ * (k + 1) ^ W.differential_anticommutes_with_action D) _ κ D.X s
    (fun j j' P P' a a' e => det_pow_mul_prod_det_eq exists_integral_commutator_expansion (homogeneous_eval_filtered_section_1 fs a).1.1 (homogeneous_eval_filtered_section_1 fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (differential_system_pairing (k * j) m (fun y i => eval (s y) (P i)) (fun i => homogeneous_eval_filtered_section_1 fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => exists_multiple_of_eigenvalue_mem _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (torsion_vanishing_of_degree_bound j hj _ (homogeneous_eval_filtered_section_1 fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (variable_degree_and_coeff_le hy)

end PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
