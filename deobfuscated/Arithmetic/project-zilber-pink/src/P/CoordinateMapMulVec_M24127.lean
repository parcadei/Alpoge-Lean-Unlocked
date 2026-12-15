import P.IsIntegralOfPrimeLocalTests_M79204
import P.ExistsFactorialUnitThresholdOfStd_M38972
import P.IsIntegralOfPrimeLocalTests_M78918
import P.PolynomialExpressionBoundMapOfMonomial_M39928
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.inverse_matrix_relations
open Matrix Complex Asymptotics finite_scale_index.Z.Ari_100 finite_scale_index.idempotent_component_hom finite_scale_index.idempotent_component_hom.Q
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le SiegelGeneratorStep)
open W (aeval_eq_zero_iff_of_prime_relation bounded_complex_family BoundedArithmeticTheta TaggedMatrixPreservation AnalyticLocalSection)
open E (Equ_100)
variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem bounded_arithmetic_theta_mono_congr_1 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : BoundedArithmeticTheta X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : BoundedArithmeticTheta X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem coordinate_bound_mono_1 {z : κ → ℂ} (h : bounded_complex_family B z) (l : B ≤ B') : bounded_complex_family B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.IntegralLinearIndependence.mono (a.2 i) l⟩)
theorem tagged_coordinates_ne_zero {r M w Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : TaggedMatrixPreservation D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.exists_nilpotent_stabilizer x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem analytic_local_section_mono {z : complex_coordinate_condition D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : AnalyticLocalSection D z Ξ B s 𝔇) (l : B ≤ B') : AnalyticLocalSection D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.IntegralLinearIndependence.mono a.2.1 l,
    fun i => bounded_arithmetic_theta_mono_congr_1 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.IntegralLinearIndependence.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem uniform_polynomial_relations {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : complex_coordinate_condition c ℝ) :
    aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_action_eq_arithmetic_action_1 (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ.1) y = arithmeticAction_1 γ y := eval_mul_arithmetic_action γ y
theorem coordinate_map_mul_vec {n : ℕ} (γ δ : matrix_transformation_group n) : pairing_condition_of_abs_det_le (γ * δ).1 = pairing_condition_of_abs_det_le γ.1 * pairing_condition_of_abs_det_le δ.1 := map_mul (finite_type_countable_fibre_relations n) _ _
theorem inverse_factor_mul_eq_one {n : ℕ} (γ : matrix_transformation_group n) : pairing_condition_of_abs_det_le γ⁻¹.1 * pairing_condition_of_abs_det_le γ.1 = 1 := mul_eq_one_comm.1 (factor_mul_inv γ)
theorem generator_step_exponent_pos {C : D.LevelIndexedCoordinateFamily} {v : Pad_200 p} {x y} (h : SiegelGeneratorStep C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(analytic_on_complex_ball.P.intertwining_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem bounded_family_of_arithmetic_point {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y η} (m : y ∈ D.X) (h : C.arithmetic_point_condition k y η) : bounded_complex_family η (C.θ 3 y) :=
  ⟨(def_100 C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem bounded_family_of_local_bound {r : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : AnalyticLocalSection D z Ξ B s 𝔇) : (∀ i, BoundedArithmeticTheta D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, bounded_complex_family η (z y) → bounded_complex_family (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, BoundedArithmeticTheta D.X (B + 2 * r) 1 (s · i) z := fun i => W.IntegralCoordinates_3.homogeneous_family_estimate _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.IntegralCoordinates_3.integral_constant_mem_small_parameter (isIntegral_intCast _)) (W.IntegralCoordinates_3.polynomial_condition_mul_var_1 j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using scaled_algebraic_integer_bound (theta_bound_apply (k i) m) q⟩⟩
  have := (theta_bound_apply (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (mollify_support_and_fderiv D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end finite_scale_index.IntegralFieldExtensions_4.inverse_matrix_relations
