import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.AlgebraicIndependentOfAdjoinEqTop_M10262
import P.AlgebraicRelationOfCofiniteSpecializat_M94056
import P.IsTranscendenceBasisSumElim_M53942
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.ExistsLatticeReprOfMem_M83603
set_option autoImplicit false

namespace CanonicalHeights_1.P.SchemeDifferential_2
open CategoryTheory AlgebraicGeometry Filter Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.plane_point_data NumberFieldEmbeddings_1.RelativeForm_1

theorem exists_admissible_scale_index {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : Adj_101 W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → FiniteRelationWitnesses (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, level_four_theta_coordinate W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ level_four_theta_coordinate W b = s • Y (π b)) ∧ ∀ a, ∃ b, exi_109 4 W a = level_four_theta_coordinate W b := by
  obtain ⟨Λ, -, integer_matrix_certificate_spec⟩ := DualLieFrames.T.projective_lattice_embedding_weierstrass sg
  obtain ⟨π, hπ⟩ := sg.exists_continuous_linear_equiv_uniformization
  have complex_coordinate_components : ∀ v, level_four_theta_coordinate W v = exi_110 4 W v := fun v => _root_.funext (generic_point_eq_orbit_eval sg _)
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ v, level_four_theta_coordinate W v ≠ 0 := fun v => normalized_point_ne_zero sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, weierstrass_root_parameters 4 W, integer_matrix_certificate_spec.diff, fun v => ⟨valuation_nat_cast_eq_one_of_ne_zero v, _, left_ne_zero_of_smul (((complex_coordinate_components v).trans (sg.four_tuple_congr 4 v)).symm.trans_ne (valuation_nat_cast_eq_one_of_ne_zero v)), ((complex_coordinate_components v).trans (sg.four_tuple_congr 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (exi_109 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem exists_linear_map_of_period_uniformization {K : Ground_1} {A : w_arith.AbelianHeights_1.AbelianVariety_1 K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ finite_place_sum.ControlledFiberMap.BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e} (t : finite_place_sum.ControlledFiberMap.PeriodUniformization (measure_estimate_of_continuous_graph A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).derivation_compatibility_of_realizations ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.exists_continuous_linear_equiv_uniformization
  have := cartier_operator_of_perfect_field
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (CanonicalHeights_1.P.SchemeDifferential.lie_bracket_intertwining dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).derivation_compatibility_of_realizations) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations r)
      (fun w U s => PairedCoreHypotheses.ev (u w).derivation_compatibility_of_realizations U s) (fun w U s h => ?_) (fun U s => x.integral_of_derivation_valuation_bounds U s), fun a h => ?_⟩
  · exact (show PairedCoreHypotheses.ev (u w).derivation_compatibility_of_realizations U s = CanonicalHeights_1.P.SeparatingLiftFamily.ev _ h s from dif_pos h).symm ▸ CanonicalHeights_1.P.SeparatingLiftFamily.eventually_ne_of_injective_fderiv _ h s
  · rw [hj, ← hπ]
    exact h
end CanonicalHeights_1.P.SchemeDifferential_2

open CanonicalHeights_1.P.SchemeDifferential_2 ComplexArithmetic.K NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.RelativeForm_1 w_arith.AbelianHeights_1.RelativeForm_1 in
theorem CanonicalHeights_1.P.local_orbit_comparison (snd : CanonicalHeights_1.lattice_pair_integral_polynomial_condition_1) (pl : w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.ResidueMetricCompatibility) : CanonicalHeights_1.matrix_growth_condition_1 := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := exists_admissible_scale_index s.dyadic_quadratic_valuation_bound.sg
  obtain ⟨L, q, witt_pullback, hq, hL⟩ := exists_linear_map_of_period_uniformization s.emb.tr
  have := cartier_operator_of_perfect_field
  obtain ⟨z, ⟨z0, sum_imaginary_smul_eq⟩, pairing_condition_of_abs_det_le⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (witt_pullback.comp (h2.comp π.symm.surjective))
    (algebraic_independent_of_adjoin_eq_top CanonicalHeights_1.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (exists_polynomial_of_unit_derivative h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, tendsto_inv_pow_at_top_zero, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (exists_valuation_adapted_coordinates K)).2.2.1 (s.j (χ (π.symm z))) (hL _ pairing_condition_of_abs_det_le)
  have e' : exists_embedding_transcendental_image (level_four_theta_coordinate s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ tendsto_inv_pow_at_top_zero)
  exact ⟨{
    p := level_four_theta_coordinate s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    prime_cast_ne_zero := fun b => (hY b).1
    down_up := h1
    geometric_compatibility := fun σ h => (h3 σ h).1
    geometric_map_condition := fun σ h => (h3 σ h).2.1
    differential_action_condition := fun σ h => (h3 σ h).2.2.1
    differential_map_condition_1 := fun σ h => (h3 σ h).2.2.2
    integral_matrix_property_3 := add
    dependent := dep
    equations := eqn
    tangent_finrank_eq_trdeg_of_adjoin_eq_top := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero tendsto_inv_pow_at_top_zero z0), e'.symm ▸ sum_imaginary_smul_eq, hξ⟩ }⟩
