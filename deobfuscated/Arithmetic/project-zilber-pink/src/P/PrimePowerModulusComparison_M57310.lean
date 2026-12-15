import P.FormalPointLift_M42851
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.HasDerivAtAnalyticCurve_M66295
import P.ExistsRightInverseMinorBound_M80079
import P.IsolateWeightComponent_M46480

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix Complex finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A

theorem exists_theta_wronskian_bound (number_field_property_of_siegel : indexed_polynomial_row.hypersurface_size_condition_1) (cm : fib_100.graded_fraction_analytic_extension_condition) : PadicLieComparison.exists_ad_polynomial_with_fixed_space_eq_ker := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := number_field_property_of_siegel D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := has_deriv_at_analytic_curve hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 eventually_eq_of_equal_invariants derivation_coordinate_eq_sum
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]; simp] at scaled_product_le_scaled_sq
  refine ⟨_, N, n1, K.weighted_pullback_self_iff.2 ⟨n0, shifted_commutator_sandwich_eq_zero, a1.2.2, ⟨SurjectiveParabolicLieEndomorphism.exi_104 a1.2.2.1 shifted_commutator_sandwich_eq_zero, fun x b => ?_⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, a2, scaled_product_le_scaled_sq a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show exists_positive_trace_ratio _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← matrix_transform_mul_1, mul_eq_one_comm.1 shifted_commutator_sandwich_eq_zero, trace_ratio_one, one_mulVec]

theorem prime_power_modulus_comparison {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.PairedAnticommutationRelations A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.complex_parameter_condition_1 A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem associated_valuation (affine_lie_morphism_of_torsion_fixed : polynomial_differentiation_condition_1.matrix_extension_hypothesis) : PadicLieComparison.prime_power_valuation_comparison := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, is_term_sum⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (is_term_sum _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mem_rat_span_iff_forall_linear.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (complexify_ad_mul_vec_2 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_matrix_centralizer_iff.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_mul_vec_eq_neg_swap x y))).resolve_left u
  replace al := al j
  obtain ⟨F, auxiliary_polynomial_substitution_1, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := exi_200 P
  refine affine_lie_morphism_of_torsion_fixed D ⟨fun e => z (funext fun i => weight_space_eq_iinf ((con_105 P σ i).symm.trans ?_) (stabilizer_map_ne_zero (t.e0 i))), is_term_sum⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, auxiliary_polynomial_substitution_1, r2⟩
  · rw [show block_mem_lie_algebra_iff D.y₀ = 0 from funext fun k => by simp [block_mem_lie_algebra_iff, e]]; simp
  obtain ⟨μ', w, tez_100, twm_100⟩ := prime_power_modulus_comparison P.operator_relations_of_anticommutation.1 auxiliary_polynomial_substitution_1 r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have valuation_eq_uniformizer_pow_2 : ¬ PadicComplexValuation E σ ρ := fun h => (h.exists_rescaled_parameter_bounds cm).elim (fun h => tez_100 (theta_ratio_product_eq P h)) fun h => twm_100 (mu_conjugate_eq_neg P h)
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := proj_comp_smul_add D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (rational_to_complex_linear _ z) = ad D.L ℂ (rational_to_complex_linear _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (transpose_mul_form_eq_form_mul _ v).trans (projection_eq_of_bracket_eq_zero _ v)
    ext i j
    simpa [ad_complexification_1, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : transform_compatible D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.operator_relations_of_anticommutation.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (basis_vector_mem i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.lie_residual_commutes i (by simpa only [action_symm_cancel] using t.adjoint_commutator_estimate F valuation_eq_uniformizer_pow_2 (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
