import P.ModelLiftingPrinciples_M91906
import P.AevalCompAlgHom_M85454

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1.SubfieldSpan

namespace w_arith.Hyperbolic_1.Log_1

namespace IntermediateFieldRelations

theorem eval_map_algebra_map_eq_aeval_1 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space_1 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem projective_image_of_polynomial_locus [Algebra k ℂ] (Y₀ Y : ProjectiveImageCriterion k K) (S : Set (Space_1 (Y.M + 1)))
    (hS : coordinate_locus_condition (k := k) Y.x S) :
    ∃ (dA h_le_1636 : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + h_le_1636)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, has_maximal_galois_displacement, hA, _, h_le_5239, h_loc_19459⟩ := exists_common_denominator_of_log_height (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.integral_comparison_eq]; exact IntermediateField.mem_top)
  obtain ⟨h_le_1636, b, h_loc_13085, hbt, analytic_polynomial_condition_of_special_linear⟩ :=
    normalized_point_specialization (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.integral_comparison_eq]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x has_maximal_galois_displacement * Y₀.x i :=
    funext fun i => by rw [h_loc_19459, mul_comm]
  have h_loc_11039 : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x has_maximal_galois_displacement ^ m * aeval Y₀.x p := fun p m hp => by
    rw [aeval_comp_alg_hom, hAx, aeval_scale_of_homogeneous hp]
  refine ⟨dA, h_le_1636, fun i => X 0 * A i, b, X 0 ^ h_le_1636 * aeval A (b 0), aeval Y.x has_maximal_galois_displacement, h_le_5239,
    fun i => (isHomogeneous_X _ _).mul (hA i), h_loc_13085, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, h_loc_19459, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, h_loc_11039 _ _ (h_loc_13085 0)]
    exact mul_ne_zero (pow_ne_zero _ h_le_5239) analytic_polynomial_condition_of_special_linear
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + h_le_1636)) :=
      ((isHomogeneous_X _ _).mul ((h_loc_13085 l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((h_loc_13085 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_loc_11039 _ _ (h_loc_13085 l), h_loc_11039 _ _ (h_loc_13085 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have wed_100 : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [wed_100, aeval_scale_of_homogeneous (h_loc_13085 l), ← aeval_comp_alg_hom y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ h_le_1636 * h0

end IntermediateFieldRelations

open IntermediateFieldRelations in
theorem nonvanishing_condition_holds : nonvanishing_condition := by
  intro h_loc_10724 hLog h_loc_6447 h_arg_13386 h_loc_3106 k K _ _ _ _ Y n s d e g G hn trace_bound_of_entry_bounds hg hgx hG h_ne_zero_1114 hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g trace_bound_of_entry_bounds hg hgx
  obtain ⟨C, ω, ε, h_arg_12168, hMin, hinner⟩ := h_loc_6447 k K Y Y' n s d g trace_bound_of_entry_bounds hg hY'
  obtain ⟨ξ, D, height_one_prime_weight, ζ, h_loc_4955, h_loc_2874⟩ := h_arg_13386 k K Y Y' n s d _ _ g ω ε trace_bound_of_entry_bounds hMin
  have hcone : coordinate_locus_condition (k := k) Y'.x C.homogeneous_system_of_integral_extension := h_arg_12168.1
  obtain ⟨dA, h_le_1636, a₀, b, h, q, hq, ha₀, hb, hax, hhx, local_valuation_transfer_of_variable_family⟩ :=
    projective_image_of_polynomial_locus Y Y' C.homogeneous_system_of_integral_extension hcone
  have h_mem_816 : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have h_loc_2160 : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.paired_bounds_of_parity_reduction, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.analytic_growth_at_point x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have h_loc_7876 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [aeval_comp_alg_hom] at this
    refine h_loc_10724 (Y'.M + 1) n (Y.M + 1) (1 + h_le_1636) (1 + dA) C
      {y : Space_1 (Y.M + 1) | dyadic_derivation_condition.point_character_compatible Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨h_loc_8439, h_loc_9730⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc h_loc_8439, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, aeval_scale_of_homogeneous hG', h_loc_9730 G' e' hG' h0, mul_zero]
      · rw [hcz, aeval_scale_of_homogeneous (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have h_loc_4354 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [eval_map_algebra_map_eq_aeval_1]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← aeval_comp_alg_hom]
        refine h_mem_816 z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [aeval_comp_alg_hom, h_loc_4354, aeval_scale_of_homogeneous hG', h0, mul_zero]
      · simp only [eval_mul, eval_map_algebra_map_eq_aeval_1]
        have h0 := h_mem_816 z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [eval_map_algebra_map_eq_aeval_1]
      exact local_valuation_transfer_of_variable_family z hz l
    · rwa [eval_map_algebra_map_eq_aeval_1]
    · intro hmem
      apply h_loc_7876
      simpa only [eval_map_algebra_map_eq_aeval_1, Set.mem_ofPred_eq] using hmem
  have eva_108 : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, aeval_comp_alg_hom, h_loc_2160, aeval_scale_of_homogeneous hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) h_ne_zero_1114)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := h_loc_3106 k K n Y' C ω ε ξ D height_one_prime_weight ζ (h * aeval a₀ G) hn h_arg_12168 h_loc_4955 eva_108
    (fun y hy hy0 => hbound y hy hy0)
  exact h_loc_2874 m j w hjm hw hW

end w_arith.Hyperbolic_1.Log_1
