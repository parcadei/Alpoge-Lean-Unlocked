import P.SmoothHomogeneousPresentation_M33250
import P.LocalRingMulMem_M85116
import P.ExistsChartEvalHom_M24410
import P.HomogeneousChartComparison_M60933
import P.EvalMapComplexEqAeval_M40807

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1
open scoped Matrix

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem equations_base_change (intermediate_field_matrix_2 : analytic_section_differentiability_condition) (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (D : PrimitiveElementDerivationData Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (h_ne_zero_1114 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : coordinate_locus_condition (k := k) Y.x C₀.homogeneous_system_of_integral_extension) (y : Space_1 (Y.M + 1)) (hy : y ∈ C₀.homogeneous_system_of_integral_extension) :
    (∀ c, C₀.HomogeneousOppositeMap y (coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, coordinate_representation_binop (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      coordinate_representation_binop (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.HomogeneousOppositeMap y V → ∃ c, coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, h_ne_zero_699, hind⟩ := homogeneous_relation_specialization hS D hcone hb
  have htan : ∀ c, C₀.HomogeneousOppositeMap y (coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    cone_tangent_condition C₀ G hG h_ne_zero_1114 hcone D.indexed_polynomial_eq D.coefficient_eq
  have h_loc_2558 : ∀ c, coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [coordinate_representation_binop, eval_map_complex_eq_aeval, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_loc_1755 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eval_map_complex_eq_aeval, hθ]
  have h_loc_16153 : ∀ c, coordinate_representation_binop (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← h_loc_1755]
    funext a
    simp [coordinate_representation_binop, Matrix.vecMul, dotProduct]
  have height_bihomogeneous_le : ∀ i : Fin (n + 1),
      ∃ c, coordinate_representation_binop (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [h_loc_2558, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_1755]
    exact scaled_matrix_product_left_inverse A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [h_loc_16153] at hc
    have h0 := vec_mul_zero_of_scaled_product_zero hQ (pow_ne_zero _ hb) hc
    rw [h_loc_2558, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [h_loc_2558, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.one_le_exponent]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        h_ne_zero_699, he]
      field_simp
    · rw [h_loc_16153, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.one_le_exponent
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        eval_map_complex_eq_aeval, hu, he]
      field_simp
  · obtain ⟨-, -, nonvanishing_on_closed_ball_of_frequently⟩ := intermediate_field_matrix_2 _ _ C₀
    obtain ⟨-, ⟨V₀, h_ne_zero_1096⟩, hlo_136, -⟩ := nonvanishing_on_closed_ball_of_frequently y hy
    have h_loc_11380 : ∀ i, C₀.HomogeneousOppositeMap y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := height_bihomogeneous_le i
      rw [← hc]
      exact htan c
    have key := mem_span_of_independent_family (T := C₀.HomogeneousOppositeMap y)
      ⟨_, h_ne_zero_1096.2.1, h_ne_zero_1096.2.2⟩ (fun B h_le_5528 hBi V hV => hlo_136 B ⟨hy, h_le_5528, hBi⟩ V hV) h_loc_11380
    simp only [eval_map_complex_eq_aeval]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [h_loc_2558, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [h_loc_2558, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
