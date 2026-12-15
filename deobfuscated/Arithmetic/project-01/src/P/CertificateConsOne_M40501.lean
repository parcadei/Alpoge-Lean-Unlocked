import P.NumberFieldHeightBoundCondition_M45419
import P.AevalMinorPolynomial_M66640
import P.ExistsLipschitzRemainder_M24838
import P.FderivPolynomialEval_M36676
import P.DerivationDeterminantSum_M35331

noncomputable section

open MvPolynomial Filter Topology

namespace w_arith.Hyperbolic_1

namespace PolynomialLinearIndependence

theorem certificate_cons_one {n : ℕ} (v : Space_1 n) : exists_bounded_radical_certificate (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + exists_bounded_radical_certificate v := by
  simp [exists_bounded_radical_certificate, Fin.sum_univ_succ]

theorem polynomial_property_of_auxiliary_bounds (h_loc_12706 : PrimeFamilyEstimates) (h_arg_2241 : BoxMeasureSpace) (h_loc_16887 : binary_growth_bound_condition)
    (h_loc_15349 : bombieri_lang_condition_6) (h_loc_17475 : bombieri_lang_condition_7) : exists_cone_specialization_preserving_nonzero := by
  intro k K _ _ _ _ n Y C ξ D l ζ h h_loc_18719 hN hh
  obtain ⟨hξ, hD, hζ, h_arg_2975, h_arg_3348⟩ := hN
  obtain ⟨t, Δ, Z, int_109, hS0⟩ := h_loc_16887 k K (PolynomialVariable n Y.M) n ξ (polynomial_variable_assignment Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ h_loc_5334 using hS0
  obtain ⟨S, hS, h_le_8644⟩ : ∃ S : PolynomialVariable n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, eval_section_at_point ξ t (S v) = aeval ξ Δ * polynomial_variable_assignment Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases wed_100 : v = .frame 0 0
    · subst wed_100
      simp [polynomial_variable_assignment, augmented_derivation_rows_1, Y.x_zero, eval_const_1]
    · simp only [wed_100, ↓reduceIte]
      exact h_loc_5334 v
  set s := polynomial_variable_assignment Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]
  set w := witt_operator_eval Δ S with hw
  have hΔ : ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval_at_generic_point p (Polynomial.C Δ) ≠ 0 := fun p hp => eval_generic_constant_ne_zero int_109 hp
  have hrel : ∀ G : MvPolynomial (PolynomialVariable n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.homogeneous_system_of_integral_extension, aeval (w p) G = 0 :=
    fun G hG p hp => aeval_witt_operator_eq_zero int_109 hS hG hp
  have h_loc_12721 : ∀ (a : Fin (n + 1)) (p : Space_1 n × ℂ),
      Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [SeparatingFormFamily.tangent_minor_cross_identity, hw, witt_operator_eval, pow_one]
    rw [int_109.eval_constant_at_point, eval_eq_nested_eval_1]
  have h_loc_19828 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, witt_operator_eval, h_le_8644, div_self (hΔ p hp)]
  have h_loc_18213 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := int_109.generic_eval_eq_of_specialization (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [polynomial_eval_eq_metric_eval, polynomial_eval_eq_metric_eval, hS, eval_const_1]; simp [hs, polynomial_variable_assignment, mul_comm]) hp
    have h2 := hΔ p hp
    rw [eval_at_generic_point_C] at h2
    simp only [hw, witt_operator_eval, h1, eval_at_generic_point_C, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p ∈ Z.homogeneous_system_of_integral_extension, (fun i => w p (.frame 0 i)) ∈ C.homogeneous_system_of_integral_extension := by
    intro p hp
    refine (h_loc_18719 _).2 ⟨fun h0 => by simpa [h_loc_19828 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (PolynomialVariable.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have h_mem_600 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (PolynomialVariable.frame 0) h * X PolynomialVariable.action_on_indexed_lifts - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ PolynomialVariable.frame 0 = Y.x from hsx]
      simp [hs, polynomial_variable_assignment, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ PolynomialVariable.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have h_ne_zero_31 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X PolynomialVariable.zeta * X PolynomialVariable.h_arg_10201 - 1) (by simp [hs, polynomial_variable_assignment, hζ]) p hp
    simp [h0] at h1
  have h_loc_7251 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ i, conjugate_dual_list_criterion (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (coordinate_relation_polynomial (l i) - one_cons_coordinate_variables k i * X PolynomialVariable.zeta) (by
      rw [map_sub, map_mul, frame_coordinate_relation, aeval_homogeneous_coordinate, aeval_X, sub_eq_zero, hsx]
      simpa [hs, polynomial_variable_assignment] using h_arg_2975 i) p hp
    rw [map_sub, map_mul, frame_coordinate_relation, aeval_homogeneous_coordinate, aeval_X, sub_eq_zero, h_loc_18213 p hp] at h1
    exact h1
  have noe_100 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      ‖w p (.frame 0 a) * row_100 (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * exists_bounded_radical_certificate fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := exists_lipschitz_remainder int_109 h_loc_17475 hS (X (PolynomialVariable.frame 0 a) * minor_polynomial k α)
      (fun i => one_cons_coordinate_variables k i * X PolynomialVariable.zeta) (by
        simp only [map_mul, aeval_X, aeval_minor_polynomial, aeval_homogeneous_coordinate]
        exact h_arg_3348 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_minor_polynomial, aeval_homogeneous_coordinate] at h1
    rwa [h_loc_18213 p hp] at h1
  choose B hB using noe_100
  obtain ⟨B', hB'⟩ := exists_uniform_frame_bound h_loc_12706 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, exi_115⟩ := h_arg_2241 n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := exi_115.exists
  have h_exists_69 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∃ (U : Set (Space_1 n)) (τ : Space_1 n → ℂ), Z.evaluation_chart_condition U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, h_loc_13876, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, h_loc_13876⟩
    have h0 : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.evaluation_chart_condition U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [SeparatingFormFamily.tangent_minor_cross_identity, pow_one] using differentiable_at_nested_eval_div Z (complexify_polynomial (S (.frame a i))) hU hy
  have h_loc_14253 : ∀ U τ, Z.evaluation_chart_condition U τ → ∀ y ∈ U,
      first_jet_vectors (fun z => Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [first_jet_vectors]
    · simp only [first_jet_vectors, Fin.cons_succ]
      funext i
      rw [fderiv_apply_coordinate_2 (hdiff U τ hU y hy 0)]
      simp only [SeparatingFormFamily.tangent_minor_cross_identity, pow_one]
      exact h_loc_15349 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) int_109 (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]) (by rw [hS]; simp [hs, polynomial_variable_assignment,
            augmented_derivation_rows_1]) U τ hU y hy
  have htan : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ a, C.HomogeneousOppositeMap (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [gradient_dot_eq_degree_mul_eval he, (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := h_exists_69 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have h_mem_816 : ∀ᶠ z in 𝓝 p.1,
          eval (Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [h_loc_12721]
        exact (exists_ad_nilpotent_eigenvector_of_row_pairings _ (hU.2.2 z hz)).2 m
      have h1 := gradient_dot_fderiv_eq_zero (C.eqn m) hχ h_mem_816 (drop_nonpos_of_zero_direction j)
      have h2 := congrFun (h_loc_14253 U τ hU p.1 hpU) j.succ
      simp only [first_jet_vectors, Fin.cons_succ] at h2
      rw [h2, hτ, h_loc_12721, h_loc_12721] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => complexify_polynomial (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨int_109, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]⟩⟩, ?_⟩
  · rw [h_le_8644, complexify_polynomial, Polynomial.map_C, ← int_109.1, pow_one]
  · intro p hp
    simp only [h_loc_12721]
    refine ⟨exists_ad_nilpotent_eigenvector_of_row_pairings p hp, htan p hp, linear_independent_of_minor_ne_zero_1 h_loc_12706
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_loc_7251 p hp 0]
    simpa using h_ne_zero_31 p hp
  · intro U τ hU y hy
    exact h_loc_14253 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [h_loc_12721]
    rw [← certificate_cons_one]
    exact hB' _ _ _ _ (by simp) (h_loc_7251 p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [ConePolynomialData.exi_109, h_loc_12721]
    exact h_mem_600 p hp

end PolynomialLinearIndependence

open PolynomialLinearIndependence in
theorem descent_condition_holds : descent_condition_2 :=
  fun h_loc_12706 h_arg_2241 h_loc_16887 h_loc_15349 h_loc_17475 => polynomial_property_of_auxiliary_bounds h_loc_12706 h_arg_2241 h_loc_16887 h_loc_15349 h_loc_17475

end w_arith.Hyperbolic_1
