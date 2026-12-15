import P.EvalMapAlgebraMapEqAeval_M20410
import P.DerivationDeterminantSum_M86425
import P.ExistsLipschitzRemainder_M24838
import P.FderivPolynomialEval_M36676
import P.Constants_M77905

noncomputable section

open MvPolynomial Filter Topology

namespace w_arith.Hyperbolic_1.Log_1

namespace PolynomialLinearIndependence

open w_arith.Hyperbolic_1.PolynomialLinearIndependence (witt_operator_eval aeval_witt_operator_eq_zero exists_lipschitz_remainder
  eval_generic_constant_ne_zero fderiv_apply_coordinate_2 differentiable_at_nested_eval_div)
open w_arith.Hyperbolic_1.FieldLinearIndependence (independent_evaluation_criterion linear_independent_augmented_derivation_rows)

theorem certificate_cons_one {n : ℕ} (v : Space_1 n) : exists_bounded_radical_certificate (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + exists_bounded_radical_certificate v := by
  simp [exists_bounded_radical_certificate, Fin.sum_univ_succ]

theorem polynomial_property_of_auxiliary_bounds (h_loc_12706 : PrimeFamilyEstimates) (h_arg_3043 : analytic_section_differentiability_condition) (h_loc_16887 : binary_growth_bound_condition)
    (h_loc_15349 : bombieri_lang_condition_6) (h_loc_17475 : bombieri_lang_condition_7) : exists_cone_specialization_preserving_nonzero := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, h_loc_1476⟩ := hP
  obtain ⟨hξ, hD, hζ, h_arg_2975, h_arg_3348⟩ := hN
  choose c hcx h_loc_20839 using fun j => h_loc_1476 (D j)
  obtain ⟨β, hβ⟩ := independent_evaluation_criterion (augmented_derivation_rows_1 Y.x D) (linear_independent_augmented_derivation_rows Y hD)
  set s := polynomial_variable_assignment (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (row_100 (augmented_derivation_rows_1 Y.x D) β) with hs
  obtain ⟨t, Δ, Z, int_109, hS0⟩ := h_loc_16887 k K (PolynomialVariable n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ h_loc_5334 using hS0
  obtain ⟨S, hS, h_le_8644⟩ : ∃ S : PolynomialVariable n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, eval_section_at_point ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases wed_100 : v = .frame 0 0
    · subst wed_100
      simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1, Y.x_zero, eval_const_1]
    · simp only [wed_100, ↓reduceIte]
      exact h_loc_5334 v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]
  set w := witt_operator_eval Δ S with hw
  have hΔ : ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval_at_generic_point p (Polynomial.C Δ) ≠ 0 := fun p hp => eval_generic_constant_ne_zero int_109 hp
  have hrel : ∀ G : MvPolynomial (PolynomialVariable n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      aeval (w p) G = 0 :=
    fun G hG p hp => aeval_witt_operator_eq_zero int_109 hS hG hp
  have h_loc_12721 : ∀ {ι : Type} (e : ι → PolynomialVariable n Y.M C.R) (p : Space_1 n × ℂ),
      Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [SeparatingFormFamily.tangent_minor_cross_identity, hw, witt_operator_eval, pow_one]
    rw [int_109.eval_constant_at_point, eval_eq_nested_eval_1]
  have h_loc_15207 : (fun b a => aeval s (polynomial_variable_family θ u b a)) = augmented_derivation_rows ω ε D := by
    rw [aeval_frame_cons, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [augmented_derivation_rows, (hu a).2]
    | succ j => simp [augmented_derivation_rows, hs, polynomial_variable_assignment, h_loc_20839 j a]
  have h_loc_14325 : ∀ p, C.specialization_at_marked_point (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (polynomial_variable_family θ u b a) := by
    intro p
    rw [aeval_frame_cons]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.specialization_at_marked_point, (hu a).1, aeval_def]
    | succ j => simp [Pair.specialization_at_marked_point, coordinate_representation_binop, hθ, aeval_def]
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
    refine (hC _).2 ⟨fun h0 => by simpa [h_loc_19828 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have h_loc_8800 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, row_100 (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (row_100 (fun a i => X (PolynomialVariable.frame a i)) β * X PolynomialVariable.h_arg_11845 - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [coordinate_minor_expansion]
      simp [hs, polynomial_variable_assignment, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [coordinate_minor_expansion] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ j i, w p (.frame j.succ i) =
      coordinate_representation_binop C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (PolynomialVariable.frame j.succ i) -
        ∑ r, X (PolynomialVariable.lift j r) * rename (PolynomialVariable.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ PolynomialVariable.frame 0 = Y.x from hsx]
      simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [coordinate_representation_binop, hσ, aeval_def, Function.comp_def]
  have h_loc_7251 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ i, conjugate_dual_list_criterion (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.specialization_at_marked_point (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (conjugate_dual_list_criterion (fun a α => MvPolynomial.C (l i a α)) (fun a => X (PolynomialVariable.frame 0 a))
        (polynomial_variable_family θ u) - one_cons_coordinate_variables k i * X PolynomialVariable.zeta) (by
      rw [map_sub, map_mul, aeval_X, aeval_homogeneous_coordinate, sub_eq_zero]
      rw [aeval_conjugate_dual_list]
      simp only [aeval_C, aeval_X]
      rw [hsx, h_loc_15207]
      simpa [hs, polynomial_variable_assignment] using h_arg_2975 i) p hp
    rw [map_sub, map_mul, aeval_X, aeval_homogeneous_coordinate, sub_eq_zero] at h1
    rw [aeval_conjugate_dual_list] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [h_loc_14325, ← h_loc_18213 p hp]
    exact h1
  have noe_100 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      ‖w p (.frame 0 a) * row_100 (C.specialization_at_marked_point (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * exists_bounded_radical_certificate fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := exists_lipschitz_remainder int_109 h_loc_17475 hS (X (PolynomialVariable.frame 0 a) * row_100 (polynomial_variable_family θ u) α)
      (fun i => one_cons_coordinate_variables k i * X PolynomialVariable.zeta) (by
        simp only [map_mul, aeval_X, aeval_homogeneous_coordinate]
        rw [coordinate_minor_expansion]
        rw [h_loc_15207]
        simpa [hs, polynomial_variable_assignment, augmented_derivation_rows_1] using h_arg_3348 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_homogeneous_coordinate] at h1
    rw [coordinate_minor_expansion] at h1
    rw [h_loc_14325, ← h_loc_18213 p hp]
    exact h1
  choose B hB using noe_100
  obtain ⟨B', hB'⟩ := exists_uniform_frame_bound h_loc_12706 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.homogeneous_system_of_integral_extension, (fun i => w p (.frame 0 i)) ∈ C.paired_bounds_of_parity_reduction := by
    intro p hp
    have hy := exists_ad_nilpotent_eigenvector_of_row_pairings p hp
    obtain ⟨h_arg_14303, -, -, ⟨block_matrix_complexity_bound, h_loc_15537, -⟩, h_loc_8609⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', coordinate_representation_binop C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨block_matrix_complexity_bound, h_loc_15537⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.IntegralDifferentialBasis (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, linear_independent_of_coefficient_det_ne_zero h_loc_12706 (h_loc_8800 p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.HomogeneousOppositeMap _ (fun i => w p (.frame a i))
      rw [← hc']
      exact h_arg_14303 c'
    refine ⟨hy, h_loc_8609.1 fun V hV => ?_⟩
    exact exists_coordinates_of_mem_span C.field _ _ hB
      ((((h_arg_3043 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => complexify_polynomial (S (.frame 0 i)), fun j r => complexify_polynomial (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨int_109, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]⟩⟩, ?_⟩
  · rw [h_le_8644, complexify_polynomial, Polynomial.map_C, ← int_109.1, pow_one]
  · intro p hp
    rw [h_loc_12721 (PolynomialVariable.frame 0) p]
    simp only [h_loc_12721]
    refine ⟨hinner p hp, exists_ad_nilpotent_eigenvector_of_row_pairings p hp, linear_independent_of_minor_ne_zero_1 h_loc_12706
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_loc_7251 p hp 0]
    simpa using h_ne_zero_31 p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.homogeneous_system_of_integral_extension := hU.2.2 y hy
    funext i
    have hd := h_loc_15349 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) int_109
      (fun i' => hD i' j) (by rw [hS]; simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1])
      (by rw [hS]; simp [hs, polynomial_variable_assignment, augmented_derivation_rows_1]) U τ hU y hy
    have e0 : (fun z => Z.tangent_minor_cross_identity (fun i => complexify_polynomial (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => eval_nested_mv_polynomial (complexify_polynomial (S (.frame 0 i))) (z, τ z) / eval z Z.scaled_ball_mean_le_integral := by
      funext z
      simp [SeparatingFormFamily.tangent_minor_cross_identity]
    have e1 : eval_nested_mv_polynomial (complexify_polynomial (S (.frame j.succ i))) (y, τ y) / eval y Z.scaled_ball_mean_le_integral =
        w (y, τ y) (.frame j.succ i) := by
      simpa [SeparatingFormFamily.tangent_minor_cross_identity] using congrFun (h_loc_12721 (PolynomialVariable.frame j.succ) (y, τ y)) i
    rw [fderiv_apply_coordinate_2 (fun i' => by
      simpa [SeparatingFormFamily.tangent_minor_cross_identity] using differentiable_at_nested_eval_div Z (complexify_polynomial (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, h_loc_12721 (PolynomialVariable.frame 0), h_loc_12721 (PolynomialVariable.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [h_loc_12721 (PolynomialVariable.frame 0) p]
    simp only [h_loc_12721]
    rw [← certificate_cons_one]
    exact hB' _ _ _ _ (by simp) (h_loc_7251 p hp) fun a α => hB a α p hp
  · intro p hp
    rw [h_loc_12721 (PolynomialVariable.frame 0) p]
    exact h_mem_600 p hp

end PolynomialLinearIndependence

theorem descent_condition_holds : descent_condition_2 :=
  fun h_loc_12706 h_arg_3043 _ h_loc_16887 h_loc_15349 h_loc_17475 =>
    PolynomialLinearIndependence.polynomial_property_of_auxiliary_bounds h_loc_12706 h_arg_3043 h_loc_16887 h_loc_15349 h_loc_17475

end w_arith.Hyperbolic_1.Log_1
