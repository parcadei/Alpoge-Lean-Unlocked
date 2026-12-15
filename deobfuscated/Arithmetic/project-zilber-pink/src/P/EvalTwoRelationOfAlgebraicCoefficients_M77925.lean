import P.ExistsUniformValuationBoundOfIsAlgebra_M86423
import P.AnalyticLocalSection_M91625

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.E.ArithmeticCoordinates_2
open Matrix Module finite_scale_index.L finite_scale_index.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem trace_restrict_scalars_mul_vec (A : transform_compatible n F) : LinearMap.trace ℚ (complex_coordinate_condition n F) (A.mulVecLin.restrictScalars ℚ) = Algebra.trace ℚ F A.trace := by
  have e : A.mulVecLin.restrictScalars ℚ = ∑ i, LinearMap.single ℚ (fun _ => F) i ∘ₗ
      (LinearMap.proj i ∘ₗ A.mulVecLin.restrictScalars ℚ) := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
    exact (Finset.univ_sum_single _).symm
  rw [e, map_sum, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', Algebra.trace_apply]
  exact congrArg _ (LinearMap.ext fun t => by simp [mulVec, dotProduct, Pi.single_apply])
theorem exists_spanning_families_of_power_bound {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Matrix ι ι ℤ) (x : ι → R) :
    (T.det : R) • x = T.adjugate.map (Int.cast : ℤ → R) *ᵥ (T.map (Int.cast : ℤ → R) *ᵥ x) := by
  have : T.adjugate.map (Int.cast : ℤ → R) * T.map (Int.cast : ℤ → R) = (T.det : R) • 1 :=
    (Matrix.map_mul (f := Int.castRingHom R)).symm.trans (by
      rw [adjugate_mul]; ext i j
      simp only [map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (Int.castRingHom R),
        map_zero, eq_intCast])
  rw [mulVec_mulVec, this, smul_mulVec, one_mulVec]
open scoped Classical in
theorem integral_finrank_mul_of_trace {t : F} (h : ∀ b : 𝓞 F, ∃ z : ℤ, Algebra.trace ℚ F (t * b) = z) : ∃ b : 𝓞 F, (discr F : F) * t = b := by
  choose z hz using fun i => h (RingOfIntegers.basis F i)
  have hT : Algebra.traceMatrix ℚ (integralBasis F) = (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).map (Int.cast : ℤ → ℚ) :=
    Algebra.traceMatrix_localizationLocalization ℤ _ F (RingOfIntegers.basis F)
  have e := exists_spanning_families_of_power_bound (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)) ((integralBasis F).equivFun t)
  rw [← hT, Algebra.traceMatrix_of_basis_mulVec] at e
  have m : (discr F : F) * t ∈ Submodule.span ℤ (Set.range (integralBasis F)) := by
    rw [← (integralBasis F).sum_equivFun t, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have k : (discr F : ℚ) * (integralBasis F).equivFun t i =
        (((Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).adjugate *ᵥ z) i : ℤ) := (congrFun e i).trans (by
      simp only [integralBasis_apply, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hz k))
    rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, k, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := (mem_span_integralBasis F).1 m
  exact ⟨b, hb.symm⟩
theorem linear_map_comp_mul_vec (φ : F →ₗ[ℚ] ℚ) (x : F) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_mul_rational_matrix_1 (φ : F →ₗ[ℚ] ℚ) (X : transform_compatible n F) (A : transform_compatible n ℚ) : (X * minpoly_eq_of_monic_irreducible F A).map φ = X.map φ * A := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, minpoly_eq_of_monic_irreducible, map_sum, mul_comm (X i _), linear_map_comp_mul_vec, mul_comm (φ _)]
theorem map_rational_matrix_mul (φ : F →ₗ[ℚ] ℚ) (X : transform_compatible n F) (A : transform_compatible n ℚ) : (minpoly_eq_of_monic_irreducible F A * X).map φ = A * X.map φ := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, minpoly_eq_of_monic_irreducible, map_sum, linear_map_comp_mul_vec]
theorem exists_approx_of_decomposition_invariant (X : transform_compatible n F) : X = ∑ k, finBasis ℚ F k • minpoly_eq_of_monic_irreducible F (X.map ((finBasis ℚ F).coord k)) := Matrix.ext fun i j => by
  simp only [Matrix.sum_apply, Matrix.smul_apply, minpoly_eq_of_monic_irreducible, map_apply, smul_eq_mul, mul_comm (finBasis ℚ F _), ← Rat.smul_def]
  exact ((finBasis ℚ F).sum_repr _).symm

section
variable (L : IntegralLieBracket n) (R : Type) [Field R]
def eval_two_relation_of_algebraic_coefficients : Subalgebra R (transform_compatible n R) := Subalgebra.centralizer R (Set.range (ad L R))
variable {L R} {X Y : transform_compatible n R}
theorem chain_matrix_conditions_iff_descends : X ∈ eval_two_relation_of_algebraic_coefficients L R ↔ ∀ x, X * ad L R x = ad L R x * X :=
  (Subalgebra.mem_centralizer_iff R).trans (Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm))
theorem ad_rat_cast (h : X ∈ eval_two_relation_of_algebraic_coefficients L R) (x : complex_coordinate_condition n R) : ad L R (X *ᵥ x) = X * ad L R x := ext_iff_mulVec.2 fun y => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← chain_matrix_conditions_iff_descends.1 h, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap y, mulVec_neg, neg_neg, mulVec_mulVec]
theorem mul_vec_pairing_self_adjoint (h : X ∈ eval_two_relation_of_algebraic_coefficients L R) (u v : complex_coordinate_condition n R) : (X *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ X *ᵥ v := by
  rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ad_rat_cast h, ad_rat_cast h, chain_matrix_conditions_iff_descends.1 h u, mul_assoc]
variable [CharZero R]
theorem mul_comm_of_special_dimension {J : complex_coordinate_condition n ℝ} (p : J ∈ homogeneous_system_of_integral_extension L) (h : X ∈ eval_two_relation_of_algebraic_coefficients L R) (h' : Y ∈ eval_two_relation_of_algebraic_coefficients L R) : X * Y = Y * X :=
  ext_iff_mulVec.2 fun x => ad_injective_1 p (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_rat_cast h, ad_rat_cast h' x, chain_matrix_conditions_iff_descends.1 h' x, ad_rat_cast h', chain_matrix_conditions_iff_descends.1 h' (X *ᵥ x), ad_rat_cast h, mul_assoc])
theorem substitution_single_one (i : Fin n) : exists_homogeneous_polynomial_over_algebra R (Pi.single i 1) = Pi.single i 1 := funext fun k => by
  by_cases h : k = i <;> simp [exists_homogeneous_polynomial_over_algebra, Pi.single_apply, h]
theorem mem_of_commute_ad (h : ∀ x, X * minpoly_eq_of_monic_irreducible R (ad L ℚ x) = minpoly_eq_of_monic_irreducible R (ad L ℚ x) * X) : X ∈ eval_two_relation_of_algebraic_coefficients L R := chain_matrix_conditions_iff_descends.2 fun y => by
  have e : ∀ i, X * matrix_to_derivation_polynomial L R (Pi.single i 1) = matrix_to_derivation_polynomial L R (Pi.single i 1) * X := fun i => by
    rw [← ad_eq_structure_matrix, ← substitution_single_one, ad_base_change_1, h]
  rw [ad_eq_structure_matrix, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem special_dimension_map_mem {a : transform_compatible n ℚ} (h : a ∈ eval_two_relation_of_algebraic_coefficients L ℚ) : minpoly_eq_of_monic_irreducible R a ∈ eval_two_relation_of_algebraic_coefficients L R := mem_of_commute_ad fun x => by rw [← map_rational_matrix_mul_1, chain_matrix_conditions_iff_descends.1 h, map_rational_matrix_mul_1]
end
theorem rational_projection_preserves_space {L : IntegralLieBracket n} {X : transform_compatible n F} (h : X ∈ eval_two_relation_of_algebraic_coefficients L F) (φ : F →ₗ[ℚ] ℚ) : X.map φ ∈ eval_two_relation_of_algebraic_coefficients L ℚ := chain_matrix_conditions_iff_descends.2 fun x => by
  rw [← map_mul_rational_matrix_1, ← map_rational_matrix_mul, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 h]

variable {D : IsHypersurfacePresentation}
theorem det_eq_schur_complement_of_one (s : W.valuative_differential_condition D) {a : transform_compatible D.n ℚ} (h : a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) (z : a ≠ 0) : ∃ b ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, a * b = 1 := by
  have k := (s.2 (LinearMap.ker a.mulVecLin) fun x y (e : a *ᵥ y = 0) => show a *ᵥ _ = 0 by
    rw [mulVec_mulVec, chain_matrix_conditions_iff_descends.1 h, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t =>
      z (ext_iff_mulVec.2 fun v => (show a *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm)
  have u := (isUnit_iff_isUnit_det a).1 (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k))
  refine ⟨a⁻¹, chain_matrix_conditions_iff_descends.2 fun x => ?_, mul_nonsing_inv a u⟩
  rw [← mul_nonsing_inv_cancel_right a (a⁻¹ * _) u, mul_assoc a⁻¹, ← chain_matrix_conditions_iff_descends.1 h, nonsing_inv_mul_cancel_left a _ u]
theorem faithful_killing_representation (s : W.valuative_differential_condition D) {a : transform_compatible D.n ℚ} (h : a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) (t : ∀ b ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, (a * b).trace = 0) : a = 0 := by_contra fun z => by
  obtain ⟨b, c, e⟩ := det_eq_schur_complement_of_one s h z
  have := t b c
  rw [e, trace_one, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at this
  exact s.1 (Subsingleton.elim _ _)
theorem exists_idempotent_of_prime_components (s : W.valuative_differential_condition D) (j : transform_compatible D.n ℚ → F) (derivation_coordinate_eq_sum : j 1 = 1)
    (aeval_homogeneous_map_mul : ∀ a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ b ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ ε ∈ eval_two_relation_of_algebraic_coefficients D.L F, ε * ε = ε ∧ ε ≠ 0 ∧ (∀ a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, minpoly_eq_of_monic_irreducible F a * ε = j a • ε) ∧ ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L F, ∃ t : F, X * ε = t • ε := by
  let Z := Subalgebra.toSubmodule (eval_two_relation_of_algebraic_coefficients D.L ℚ)
  let J : Z →ₗ[ℚ] F := (AddMonoidHom.mk' (fun a : Z => j a.1) fun a b => (aeval_homogeneous_map_mul _ a.2 _ b.2).1).toRatLinearMap
  let B : Z →ₗ[ℚ] Module.Dual ℚ Z := LinearMap.mk₂ ℚ (fun a b : Z => (a.1 * b.1).trace)
    (fun a a' b => by rw [Submodule.coe_add, add_mul, trace_add]) (fun c a b => by rw [Submodule.coe_smul, smul_mul_assoc, trace_smul])
    (fun a b b' => by rw [Submodule.coe_add, mul_add, trace_add]) fun c a b => by rw [Submodule.coe_smul, mul_smul_comm, trace_smul]
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero B).2 fun a e => Subtype.ext (faithful_killing_representation s a.2 fun b c => LinearMap.congr_fun e ⟨b, c⟩))
  choose η hη using fun k => sj ((finBasis ℚ F).coord k ∘ₗ J)
  obtain ⟨H, m, t⟩ : ∃ H ∈ eval_two_relation_of_algebraic_coefficients D.L F, ∀ a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, (H * minpoly_eq_of_monic_irreducible F a).trace = j a := by
    refine ⟨∑ k, finBasis ℚ F k • minpoly_eq_of_monic_irreducible F (η k).1, sum_mem fun k _ => Subalgebra.smul_mem _ (special_dimension_map_mem (η k).2) _, fun a c => ?_⟩
    rw [← (finBasis ℚ F).sum_repr (j a), Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((η k).1 * a).trace = (finBasis ℚ F).repr (j a) k := LinearMap.congr_fun (hη k) ⟨a, c⟩
    rw [smul_mul_assoc, ← map_rational_matrix_mul_1, trace_smul, ← this, Rat.smul_def, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (by simp [minpoly_eq_of_monic_irreducible, trace])
  have z : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L F, (∀ b ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, (X * minpoly_eq_of_monic_irreducible F b).trace = 0) → X = 0 := fun X c e => by
    rw [exists_approx_of_decomposition_invariant X]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [faithful_killing_representation s (rational_projection_preserves_space c _) fun b d => ?_, matrix_lift_zero, smul_zero]
    rw [← map_mul_rational_matrix_1, ← map_zero ((finBasis ℚ F).coord k), ← e b d, trace, trace, map_sum]
    rfl
  have e1 : ∀ a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, minpoly_eq_of_monic_irreducible F a * H = j a • H := fun a c => sub_eq_zero.1 (z _
    (sub_mem (mul_mem (special_dimension_map_mem c) m) (Subalgebra.smul_mem _ m _)) fun b d => by
      rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, t b d, mul_comm_of_special_dimension D.mem (special_dimension_map_mem c) m, mul_assoc, ← map_rational_matrix_mul_1,
        t _ (mul_mem c d), (aeval_homogeneous_map_mul a c b d).2, smul_eq_mul, sub_self])
  have e2 : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L F, ∃ t : F, X * H = t • H := fun X c =>
    ⟨∑ k, finBasis ℚ F k * j (X.map ((finBasis ℚ F).coord k)), by
      conv_lhs => rw [exists_approx_of_decomposition_invariant X]
      rw [Matrix.sum_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, e1 _ (rational_projection_preserves_space c _), smul_smul]⟩
  have t1 : H.trace = 1 := by rw [← derivation_coordinate_eq_sum, ← t 1 (one_mem _), matrix_invariant_one, mul_one]
  obtain ⟨r, hr⟩ := e2 H m
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := fun e => not_isNilpotent_one (R := F) (t1 ▸ isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hr, e, zero_smul]⟩)
  refine ⟨r⁻¹ • H, Subalgebra.smul_mem _ m _, ?_, fun e => ?_, fun a c => by rw [mul_smul_comm, e1 a c, smul_comm], fun X c => ?_⟩
  · rw [smul_mul_smul_comm, hr, smul_smul, inv_mul_cancel_right₀ tendsto_inv_pow_at_top_zero]
  · have := congrArg trace e
    rw [trace_smul, t1, trace_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero tendsto_inv_pow_at_top_zero this
  · obtain ⟨u, hu⟩ := e2 X c
    exact ⟨u, by rw [mul_smul_comm, hu, smul_comm]⟩

end finite_scale_index.E.ArithmeticCoordinates_2
