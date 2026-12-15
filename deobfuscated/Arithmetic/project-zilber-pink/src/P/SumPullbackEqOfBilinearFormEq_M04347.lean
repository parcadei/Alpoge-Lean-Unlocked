import P.BoundedAlgebraicIntegerOfMatrixBounds_M70892
import P.NormSqMulPowLeSumOfSquares_M17573
import P.WeightedIrreducibilityBounds_M56581

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.LinearRelationBounds_1
open Matrix Finset finite_scale_index finite_scale_index.L finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)

theorem sum_100 {F : Type} [Field F] {n N : ℕ} {L : IntegralLieBracket n} (u : IsUnit (scaled_mul_mem_filtration L F).det) {s : Fin N → transform_compatible N F}
    {E : Matrix (Fin N) (Fin n) F} {Y : Matrix (Fin n) (Fin N) F} (e : E * Y = 1) (h : ∀ x, E * ad L F x = matrix_relation_combine s (E *ᵥ x) * E) :
    E * (scaled_mul_mem_filtration L F)⁻¹ * Eᵀ * (of fun i j => (s i * s j).trace) = 1 := by
  have exists_unimodular_congr_lower_bound_of_diag : ∀ v w, w ⬝ᵥ scaled_mul_mem_filtration L F *ᵥ ((scaled_mul_mem_filtration L F)⁻¹ * Eᵀ) *ᵥ v = (E *ᵥ w) ⬝ᵥ v := fun v w => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ u, dotProduct_mulVec, vecMul_transpose]
  have az : ∀ v, ad L F (((scaled_mul_mem_filtration L F)⁻¹ * Eᵀ) *ᵥ v) * (Y * E) = ad L F (((scaled_mul_mem_filtration L F)⁻¹ * Eᵀ) *ᵥ v) := fun v => by
    have k : ∀ x, E *ᵥ x = 0 → ad L F (((scaled_mul_mem_filtration L F)⁻¹ * Eᵀ) *ᵥ v) *ᵥ x = 0 := fun x hx =>
      eq_zero_of_mulVec_eq_zero u.ne_zero (funext fun i => by
        have := ad_skew_adjoint (L := L) x (Pi.single i 1) (((scaled_mul_mem_filtration L F)⁻¹ * Eᵀ) *ᵥ v)
        rw [exists_unimodular_congr_lower_bound_of_diag, mulVec_mulVec, h, hx, matrix_relation_combine_eq, map_zero, Matrix.zero_mul, zero_mulVec, zero_dotProduct, ad_mul_vec_eq_neg_swap, mulVec_neg,
          dotProduct_neg, neg_neg, single_one_dotProduct] at this
        exact this.symm)
    refine ext_iff_mulVec.2 fun x => ?_
    have := k (x - (Y * E) *ᵥ x) (by rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, sub_self])
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm
  have tr : ∀ a b, a ⬝ᵥ (of fun i j => (s i * s j).trace) *ᵥ b = (matrix_relation_combine s a * matrix_relation_combine s b).trace := fun a b => by
    simp only [matrix_relation_combine, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      dotProduct, mulVec, of_apply, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  refine mul_eq_one_comm.1 (exists_endomorphism_of_transcendence_basis fun a v => ?_)
  have complex_linear_part_basis : E *ᵥ Y *ᵥ a = a := by rw [mulVec_mulVec, e, one_mulVec]
  have m : ∀ x z, matrix_relation_combine s (E *ᵥ x) * matrix_relation_combine s (E *ᵥ z) = E * (ad L F x * ad L F z * Y) := fun x z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ E, h, Matrix.mul_assoc, Matrix.mul_assoc, e, mul_one]
  rw [← mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec v E, tr, one_mulVec, ← complex_linear_part_basis, m, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, az, ← dot_killing_mul_vec_eq_trace_2, exists_unimodular_congr_lower_bound_of_diag]

theorem real_ring_condition : trace_determinant_and_coordinate_identities := fun D K μ n c N A _ P φ 𝓔 re => by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  obtain ⟨Y, e⟩ := exists_right_inverse_of_full_rank re.lie.1
  refine ⟨?_, fun b j k => ?_⟩
  · rw [show (of fun i j => φ (P.c i * P.c j).trace) = of fun i j => ((P.c i).map φ * (P.c j).map φ).trace from
      Matrix.ext fun i j => by simp [Matrix.trace, mul_apply]]
    exact sum_100 (killing_det_ne_zero D.mem).isUnit e re.lie.2
  have a1 : (of fun i => P.exists_glued_residue_data [i] b).map φ * 𝓔 = of fun i => c.row [i] b := Matrix.ext fun i => congrFun (residue_vector_mul_eq_row re [i] b)
  have a0 : P.l.map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (residue_vector_mul_eq_row re [] i)
  have h1 : 𝓔ᵀ * ((of fun j => P.l b ᵥ* P.c j).map φ * 𝓔) =
      of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1)) := Matrix.ext fun p q => by
    have := congrFun (congrArg ((φ ∘ P.l b) ᵥ* ·) (re.lie.2 (Pi.single p 1))) q
    simp only [← vecMul_vecMul, (re.co b).2.2.1] at this
    refine Eq.trans ?_ (this.symm.trans ?_)
    · rw [← Matrix.mul_assoc]
      refine congrArg (fun r => (r ᵥ* 𝓔) q) (funext fun k => ?_)
      simp only [mul_apply, BoundedMatrixComparison.ad, matrix_relation_combine, vecMul, dotProduct, Matrix.sum_apply, mul_sum, mulVec_single_one, map_sum, map_mul,
        map_apply, of_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, col_apply]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    · change ∑ k, c.row [] b k * _ = ∑ k, c.row [] b k * _
      simp [ad, Pi.single_apply]
  have h2 : (of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (((of fun i => P.exists_glued_residue_data [i] b)ᵀ * P.l - P.lᵀ * of fun i => P.exists_glued_residue_data [i] b).map φ * 𝓔) := by
    simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
    ext p q
    have := μ.exists_integral_commutator_expansion (Pi.single p 1) (Pi.single q 1) (c.t b)
    rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
    simp only [of_apply, coefficient_linear_combination, Matrix.sub_apply, mul_apply, transpose_apply, WeightedAutomorphyFactor.row, List.foldr, mul_comm (c.δ _ _)]
    linear_combination this
  have can : ∀ t : transform_compatible N μ.M, Yᵀ * (𝓔ᵀ * (t * 𝓔)) * Y = t := fun t => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul, Matrix.mul_assoc, e, mul_one]
  refine (congrFun (congrFun ((can _).symm.trans ((congrArg (Yᵀ * · * Y) (h1.trans h2)).trans (can _))) j) k).trans (congrArg φ ?_)
  simp only [Matrix.sub_apply, mul_apply, transpose_apply, of_apply, sum_sub_distrib, mul_comm (P.exists_glued_residue_data _ b j)]

theorem submodule_condition_of_normalizer_reduction (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (sp : fib_100.tagged_matrix_inverse_separation_condition) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : ad_invariance_of_arithmetic_invariance := fun D W hk hγ z x hx => by
  obtain ⟨U, u, s, hs⟩ := norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  obtain ⟨⟨U', is_integrally_closed_mv_polynomial_fin, hc, ht⟩, -⟩ := sp D
  have le := ((lie_normalizer_reduction_1 D U' _).2 (ht _ u.1.1).1).2.2 U _ u.1 fun y hy => s.ge hy.1
  obtain ⟨e, he⟩ := exists_projection_commuting_ad D
  have q : ∀ a : complex_coordinate_condition D.n ℚ, ad D.L ℂ (Rat.castHom ℂ ∘ a) *ᵥ x ∈ W := fun a => by
    obtain ⟨a, ha, k, hk', rfl⟩ := Submodule.mem_sup.1 (is_integrally_closed_mv_polynomial_fin.sup_eq_top.ge (Submodule.mem_top (x := a)))
    rw [show Rat.castHom ℂ ∘ (a + k) = Rat.castHom ℂ ∘ a + block_mem_lie_algebra_iff (cartier_operator_of_perfect_field k) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field], ad_add_3, add_mulVec]
    refine W.add_mem ?_ (hk _ ((he _).1.2 ?_))
    · rw [← map_matrix_ad]
      refine Submodule.span_induction (p := fun A _ => A.map (Rat.castHom ℂ) *ᵥ x ∈ W) ?_ (by simp) (fun A B _ _ h1 h2 => ?_)
        (fun r A _ h => ?_) (hs a (le ha))
      · rintro _ ⟨γ, g, rfl⟩
        rw [← RingHom.mapMatrix_apply, map_sub, map_one, sub_mulVec, one_mulVec]
        exact W.sub_mem (hγ γ g x hx) hx
      · rw [Matrix.map_add _ (map_add _), add_mulVec]; exact W.add_mem h1 h2
      · rw [show (r • A).map (Rat.castHom ℂ) = (r : ℂ) • A.map (Rat.castHom ℂ) from Matrix.ext fun _ _ => by simp, smul_mulVec]
        exact W.smul_mem _ h
    · have : is_admissible_complex_vector D (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field k)) := fun y hy => by
        rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, show ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field k = 0 from (hc k).1 hk' y hy]
        exact funext fun _ => Complex.ofReal_zero
      rw [mulVec_mulVec, (he _).2.1, (he _).1.1 this, ad_zero_2, zero_mulVec]
  rw [pi_eq_sum_univ' z, ad_sum_1, Matrix.sum_mulVec]
  refine W.sum_mem fun i _ => ?_
  rw [ad_smul_of_comm_ring, smul_mulVec, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = Rat.castHom ℂ ∘ (Pi.single i 1 : complex_coordinate_condition D.n ℚ) from
    funext fun j => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]]
  exact W.smul_mem _ (q _)

end PolynomialMethods.C.LinearRelationBounds_1
