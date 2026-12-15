import P.GradedFractionGenerators_M58596
import P.ExistsGeometricBoundOfGenerators_M57893
import P.HomogeneousSumEqModIffAevalEq_M31669

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.ProjectivePolynomials
open Matrix Polynomial finite_scale_index.L
variable {n : ℕ} {L : IntegralLieBracket n}

theorem ev {R : Type} [Field R] [CharZero R] {A : transform_compatible n ℚ} {v : complex_coordinate_condition n R} {μ : R}
    (h : A.map (Rat.cast : ℚ → R) *ᵥ v = μ • v) (P : ℚ[X]) :
    (aeval A P).map (Rat.cast : ℚ → R) *ᵥ v = aeval μ P • v := by
  change (Rat.castHom R).mapMatrix A *ᵥ v = _ at h
  change (Rat.castHom R).mapMatrix _ *ᵥ v = _
  induction P using Polynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one,
      smul_mulVec, one_mulVec, smul_assoc, one_smul]
  | add p q a b => rw [map_add, map_add, map_add, add_mulVec, a, b, add_smul]
  | monomial k c a => rw [pow_succ, ← mul_assoc, map_mul (aeval A), map_mul (aeval μ), map_mul, aeval_X, aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, a, smul_smul, mul_comm]
theorem map_ad_intertwining {R S : Type} [Field R] [Field S] (φ : R →+* S) {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L (g.map φ)) : SurjectiveParabolicLieEndomorphism L g := fun x => by
  have e : ∀ x, (ad L R x).map φ = ad L S (φ ∘ x) := fun x => Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
      Function.comp_apply]
  refine map_injective φ.injective ?_
  simp only [Matrix.map_mul, e]
  rw [h, show φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) from funext fun i => φ.map_mulVec g x i]
theorem ad_kernel_stable {Q A : transform_compatible n ℝ} (h : Q.PosDef) (s : Aᵀ * Q = -(Q * A)) {M M' : transform_compatible n ℂ}
    (e : ∀ (μ : ℂ) v, A.map Complex.ofReal *ᵥ v = μ • v → M *ᵥ v = M' *ᵥ v) : M = M' := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (T := A * A) h (by
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * s - s * A)
  have k : ∀ (d : ℝ) v, (A * A) *ᵥ v = d • v → M *ᵥ block_mem_lie_algebra_iff v = M' *ᵥ block_mem_lie_algebra_iff v := fun d v a => by
    rw [← mulVec_mulVec] at a
    obtain rfl | d0 := eq_or_ne d 0
    · refine e 0 _ ?_
      rw [← complexify_mul_vec_1, zero_smul, show A *ᵥ v = 0 from by_contra fun z => (h.dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, ← vecMul_transpose A v, ← dotProduct_mulVec, mulVec_mulVec, s, neg_mulVec, ← mulVec_mulVec,
          vecMul_transpose, a, zero_smul, mulVec_zero, neg_zero, dotProduct_zero])]
      exact funext fun _ => rfl
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (d : ℂ)
    have b : A.map Complex.ofReal *ᵥ A.map Complex.ofReal *ᵥ block_mem_lie_algebra_iff v = (t * t) • block_mem_lie_algebra_iff v := by
      rw [← complexify_mul_vec_1, ← complexify_mul_vec_1, a, ← ht]
      exact funext fun _ => Complex.ofReal_mul _ _
    have f : ∀ r : ℂ, r * r = t * t → _ := fun r hr => e r (A.map Complex.ofReal *ᵥ block_mem_lie_algebra_iff v + r • block_mem_lie_algebra_iff v) (by
      rw [mulVec_add, b, mulVec_smul, smul_add, smul_smul, hr, add_comm])
    have f1 := f t rfl
    have f2 := f (-t) (neg_mul_neg t t)
    simp only [mulVec_add, mulVec_smul] at f1 f2
    refine smul_right_injective _ (mul_ne_zero (two_ne_zero' ℂ) (left_ne_zero_of_mul
      (ht ▸ Complex.ofReal_ne_zero.2 d0))) ?_
    linear_combination (norm := module) f1 - f2
  refine Matrix.ext fun i j => ?_
  have : ∀ N : transform_compatible n ℂ, N *ᵥ block_mem_lie_algebra_iff (Pi.single j 1) = ∑ a ∈ c.s, N *ᵥ block_mem_lie_algebra_iff (c.E a *ᵥ Pi.single j 1) := fun N => by
    rw [← mulVec_sum]
    exact congrArg _ ((congrArg block_mem_lie_algebra_iff (c.sum_mul_vec_eq_self _).symm).trans (funext fun k => by simp only [block_mem_lie_algebra_iff, Finset.sum_apply,
      Complex.ofReal_sum]))
  have z := congrFun (((this M).trans (Finset.sum_congr rfl fun a _ => k a _ (c.mul_vec_projection_eq_smul a _))).trans (this M').symm) i
  simpa [show block_mem_lie_algebra_iff (Pi.single j 1) = Pi.single j 1 from funext fun k => by
    simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite Complex.ofReal]] using z

theorem exists_monic_annihilator_of_commute (exists_bounded_eliminant_of_invariant_family : analytic_specialization_hypothesis) : number_field_elimination_condition := by
  intro D y h a (H : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0)
  have p : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
  obtain ⟨A, hA⟩ : ∃ A, ad D.L ℚ a = A := ⟨_, rfl⟩
  have hr : ad D.L ℝ (cartier_operator_of_perfect_field a) = exists_positive_trace_ratio A := hA ▸ ad_rat_cast_2 a
  have algebraic_relation_of_cofinite_specializations : ∀ B : transform_compatible D.n ℚ, (exists_positive_trace_ratio B).map Complex.ofReal = B.map (Rat.cast : ℚ → ℂ) := fun B =>
    Matrix.ext fun i j => Complex.ofReal_ratCast _
  have hc : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) = A.map (Rat.cast : ℚ → ℂ) := by rw [ad_complexification, hr, algebraic_relation_of_cofinite_specializations]
  have pair_eq_code_of_equality : X * A.charpoly ≠ 0 := mul_ne_zero X_ne_zero A.charpoly_monic.ne_zero
  obtain ⟨P, p1, p2⟩ := exists_bounded_eliminant_of_invariant_family _ pair_eq_code_of_equality
  have tendsto_inv_pow_at_top_zero : (0 : ℂ) ∈ (X * A.charpoly).rootSet ℂ := (mem_rootSet_of_ne pair_eq_code_of_equality).2 (by rw [map_mul, aeval_X, zero_mul])
  have definable_coordinate_bounds : ∀ (μ : ℂ) v, A.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v → v ≠ 0 → μ ∈ (X * A.charpoly).rootSet ℂ :=
    fun μ v e z => (mem_rootSet_of_ne pair_eq_code_of_equality).2 ((smul_eq_zero.1 ((ev e _).symm.trans (by
      rw [map_mul, aeval_self_charpoly, mul_zero, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]))).resolve_right z)
  generalize (X * A.charpoly) = f at p1 p2 tendsto_inv_pow_at_top_zero definable_coordinate_bounds
  have P0 : aeval (0 : ℂ) P = 1 := mul_left_cancel₀ (p2 0 tendsto_inv_pow_at_top_zero).1 (by
    rw [← (p2 0 tendsto_inv_pow_at_top_zero).2 0 tendsto_inv_pow_at_top_zero ((add_zero (0 : ℂ)).symm ▸ tendsto_inv_pow_at_top_zero), add_zero, mul_one])
  have ex : ∀ M M' : transform_compatible D.n ℂ, (∀ μ ∈ f.rootSet ℂ, ∀ v, A.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v → M *ᵥ v = M' *ᵥ v) →
      M = M' := fun M M' e => ad_kernel_stable (A := exists_positive_trace_ratio A) (fiber_matrix_pos_def p) (by
    have c := ad_mul_vec_eq_commutator (L := D.L) y (cartier_operator_of_perfect_field a)
    have k := transpose_ad_mul_eq_neg_mul_ad (L := D.L) (cartier_operator_of_perfect_field a)
    rw [H, ad_zero_2] at c
    rw [hr] at c k
    simp only [finite_type_of_open_fiber_point, affine_map_intertwines, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (scaled_mul_mem_filtration D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c)) -
      k * (1 + 2 * ad D.L ℝ y ^ 2)) fun μ v k => by
    obtain rfl | z := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact e μ (definable_coordinate_bounds μ v (algebraic_relation_of_cofinite_specializations A ▸ k) z) v (algebraic_relation_of_cofinite_specializations A ▸ k)
  have hm : SurjectiveParabolicLieEndomorphism D.L ((aeval A P).map (Rat.cast : ℚ → ℂ)) := fun z => ex _ _ fun μ m x e => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, ad_mul_vec_eq_neg_swap (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (ex _ _ fun ν m' w e' => ?_)
    have k : A.map (Rat.cast : ℚ → ℂ) *ᵥ ad D.L ℂ x *ᵥ w = (μ + ν) • ad D.L ℂ x *ᵥ w := by
      rw [← hc, exists_section_derivative_matrix, hc, e, e', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ev e, ev e', ev k, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    · rw [(p2 μ m).2 ν m' (definable_coordinate_bounds _ _ k z0)]
  obtain ⟨q, hq⟩ := (exists_eval_eq_iff (fun μ : f.rootSet ℂ => aeval (μ : ℂ) P) fun μ => (μ : ℂ)).2
    fun μ ν e => p1 μ.2 ν.2 e
  obtain ⟨ψ, h1⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' ℂ)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ[X], Q = ∑ k ∈ Finset.range (q.natDegree + 1), C (ψ (q.coeff k)) * X ^ k := ⟨_, rfl⟩
  have bracket_quadratic_form_le : Q.eval 1 = 0 := by
    have := congrArg ψ (hq ⟨0, tendsto_inv_pow_at_top_zero⟩)
    simp only [P0, eval_eq_sum_range (p := q), one_pow, mul_one, map_sum, map_zero] at this
    simpa [hQ, eval_finsetSum] using this
  have definable_formula_exists_arrays : A = aeval (aeval A P) Q := Matrix.ext fun i j => by
    have := congrArg (fun M => ψ (M i j)) (ex (A.map Rat.cast) (∑ k ∈ Finset.range (q.natDegree + 1),
      q.coeff k • (aeval A (P ^ k)).map Rat.cast) fun μ m v e => by
        simp only [sum_mulVec, smul_mulVec, ev e, smul_smul, ← Finset.sum_smul]
        simp only [map_pow, ← eval_eq_sum_range, hq ⟨μ, m⟩, e])
    have k : ∀ (c : ℂ) (r : ℚ), ψ (c * r) = ψ c * r := fun c r => by
      rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, k, map_pow] at this
    rw [← one_mul (A i j : ℂ), k, h1, one_mul] at this
    simp only [hQ, map_sum, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact this
  have u : IsUnit ((aeval A P).map (Rat.cast : ℚ → ℂ)) := mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (mulVecLin _)).2 fun w (e : _ *ᵥ w = 0) => by_contra fun z => by
      have k := ev (e.trans (zero_smul ℂ w).symm) Q
      rw [← definable_formula_exists_arrays] at k
      exact smul_ne_zero (p2 _ (definable_coordinate_bounds _ _ k z)).1 z ((ev k P).symm.trans e))
  replace u : IsUnit (aeval A P) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  have fx : exists_positive_trace_ratio (aeval A P) *ᵥ y = y := by
    have k : exists_positive_trace_ratio A *ᵥ y = (0 : ℝ) • y := by rw [← hr, ad_mul_vec_eq_neg_swap, H, neg_zero, zero_smul]
    rw [exists_positive_trace_ratio, ev k, show aeval (0 : ℝ) P = 1 from Complex.ofReal_injective
      ((aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℚ) 0 P).symm.trans P0), one_smul]
  obtain ⟨g, hg⟩ := u.exists_right_inv
  refine ⟨aeval A P, Q, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, map_ad_intertwining (Rat.castHom ℂ) hm, fun x m => ?_⟩,
    fx, bracket_quadratic_form_le, hA.trans definable_formula_exists_arrays⟩
  exact (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (exists_positive_trace_ratio (aeval A P) *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension D.L) ⟨y, h, fx⟩
    (Set.image_subset_iff.2 fun z b => SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (map_ad_intertwining Complex.ofRealHom ((algebraic_relation_of_cofinite_specializations _).symm ▸ hm :)) (g' := exists_positive_trace_ratio g)
      (by rw [← matrix_transform_mul_1, hg, trace_ratio_one]) (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)

end finite_scale_index.fib_100.ProjectivePolynomials
