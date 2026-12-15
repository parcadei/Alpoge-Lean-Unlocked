import P.AbelianEmbeddingCondition_M15994
import P.MatrixBoundOfAbelianHeights_M06809
import P.FrobeniusLiftBound_M01129
import P.TorsionUniformization_M92130
import P.ExistsComputableThetaLevel_M91928
import P.BoundedDegreeRamificationEstimate_M05481

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap NumberField Module Height IdealMatrices NumberFieldEmbeddings_1

namespace dedekind_bounds_of_embedding_data

theorem normalized_height_le_linear_bound {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem matrix_height_bound_mono_1 {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : theta_coordinate_height_bound W R H) (le : H ≤ H') :
    theta_coordinate_height_bound W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end dedekind_bounds_of_embedding_data

open dedekind_bounds_of_embedding_data in
theorem number_field_matrix_criterion_4 : dedekind_bounds_of_embedding_data := by
  intro h_loc_6248 h_arg_3926 hAlg h_loc_14801 h_arg_6218 h_arg_10329 M₁ R C hC hθ hR n K _ A
  let B : Eff_100.Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨M, _, X, π, definable_vector_combination⟩ := torsion_uniformization (g := A.dim) (commuting_span_involution_bound B) hε rfl
  obtain ⟨W, φ, l, z, lift, finite_polynomial_system_estimate⟩ := h_arg_3926 K M (commuting_span_involution_bound B) e ε A.dim X π definable_vector_combination
  obtain ⟨m, u, m0, exists_universal_support_polynomial, ker⟩ := h_loc_14801 K M A ε A.dim X π definable_vector_combination
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, -⟩ := z.exists_computable_theta_level
  obtain ⟨T, hT⟩ := h_arg_6218 A.dim l X.Ω W π.ker φ u.ker X.dyadic_quadratic_valuation_bound.sg z.sg z.iso z.exists_theta_mem_mul_with_smul_identity finite_polynomial_system_estimate
    (fun w hw => exists_universal_support_polynomial.low w hw) ker
  have h_loc_13635 : NonvanishingHolomorphicLift W := hAlg _ W c ε θ dyadic_quadratic_valuation_bound
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.dyadic_quadratic_valuation_bound, h_loc_13635, exists_universal_support_polynomial, hT, fun S good => ?_⟩
  obtain ⟨local_pair_relation, h_loc_9582, height_ratio_le⟩ := hR A.dim n
  have h_loc_20555 : Eff_100.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, derivation_of_leibniz_1⟩ := frobenius_family_bound (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) local_pair_relation.ne' (by omega) h_loc_9582
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, wed_100, -⟩ := y.exists_theta_coordinates_same_height local_pair_relation.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) local_pair_relation height_ratio_le y.Ω y.exi_130 _ y.i v wed_100
  have h₂ := log_discriminant_bound_of_inertia K L _ S le deg derivation_of_leibniz_1
  have eva_108 : theta_value_at_level (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (h_loc_6248 (8 * A.dim) (R A.dim n) local_pair_relation y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) h_loc_9582)) h_loc_13635).1 0 h0
  refine matrix_height_bound_mono_1 (h_arg_10329 _ _ y.Ω _ y.i v eva_108 wed_100) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have mem_of_coeff_mem := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + number_field_degree_bound (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := normalized_height_le_linear_bound hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 mem_of_coeff_mem) h₁ h₂
  exact key.trans_eq (by simp only [abelian_embedding_factorial_bound]; push_cast; ring)

end w_arith.AbelianHeights_1.Dual
