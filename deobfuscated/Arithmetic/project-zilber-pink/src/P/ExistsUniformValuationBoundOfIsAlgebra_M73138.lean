import P.FermionicVacuumRelations_M45729
import P.SumSqNormInnerMatrixMulVecEq_M67266
import P.LiftUniqueOfJacobian_M76406

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z MvPolynomial Filter Topology
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem specializes_of_normalized_monomials (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.con_101 b).trans (N.exi_138 b)
theorem iterate_bound_succ (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem scale_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem monotone_bound (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem stage_bound_mono_1 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem le_expanded_bound_of_level_le (j R : ℕ) : R ≤ A j R := stage_bound_mono_1 j.zero_le R
theorem eventually_cubic_difference_relation (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (specializes_of_normalized_monomials b))
theorem exists_uniform_valuation_bound_of_is_algebraic (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (specializes_of_normalized_monomials b))
theorem graded_bound_le_iterate (g : GradedFractionGenerators F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (stage_bound_mono_1 h R).trans (g.le R)
theorem map_mul_eq_trace_mul (g : GradedFractionGenerators F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (graded_bound_le_iterate g (Nat.zero_le 9)) h R
theorem le_iterate_succ_of_growth (g : GradedFractionGenerators F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem scale_estimate_of_bounds (h : ContainsSpecialLinear_1 R) (l : R ≤ R') : ContainsSpecialLinear_1 R' := le_trans h l
theorem is_dependent_over_set_mono {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem zero_free_polydisc_mono {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : ZeroFreePolydisc R P) (l : R ≤ R') : ZeroFreePolydisc R' P := ⟨h.1.trans l, fun m => is_dependent_over_set_mono (h.2 m) l⟩
theorem expression_bound_mono {K α : Type} [Field K] [WeightedAutomorphyFactor K α] {T : EvenAutomorphicFunctionConditions K} {S : T.W → α → Prop} (h : expression_bound_condition T R S) (l : R ≤ R') : expression_bound_condition T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (zero_free_polydisc_mono p l) (zero_free_polydisc_mono q l)
theorem projector_data_mono {α β : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] {x : α} {y : β} (h : ArithmeticProjectorData ℂ R x y) (l : R ≤ R') : ArithmeticProjectorData ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨zero_free_polydisc_mono h.1 l, h.2⟩
theorem closed_projective_embedding_scalar_extension {f : MvPolynomial κ ℤ} (h : SiegelGeometry.scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R)) (l : R ≤ R') : SiegelGeometry.scalar_extension_condition_1.ClosedProjectiveEmbedding f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem MonicPlaneModel.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : MonicPlaneModel R w z) (l : R ≤ R') : MonicPlaneModel R' w z :=
  h.imp fun _ h => ⟨closed_projective_embedding_scalar_extension h.1 l, h.2⟩
theorem indep_of_le_1 {K : Type} [Field K] {x : κ → K} (h : SiegelGeometry.scalar_extension_condition_1.Indep x R') (l : R ≤ R') : SiegelGeometry.scalar_extension_condition_1.Indep x R := fun f p => h f (closed_projective_embedding_scalar_extension p l)
theorem BoundedSignedLevelModel.mono {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {M : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} (h : BoundedSignedLevelModel C R M 𝒜) (l : R ≤ R') : BoundedSignedLevelModel C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, is_dependent_over_set_mono h.sz.2.1 l, is_dependent_over_set_mono h.sz.2.2 l⟩, fun i => expression_bound_mono (h.transfer_definable_iff_from_distinguished_model.1 i) l, fun γ g => expression_bound_mono (h.transfer_definable_iff_from_distinguished_model.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem FermionicVacuumRelations.mono (h : FermionicVacuumRelations R η I) (l : R ≤ R') : FermionicVacuumRelations R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem subspace_comparison_of_norm_scaling (h : y ∈ upper_half_plane_quadruple η) (h' : η ∈ upper_half_plane_quadruple y) : polynomial_relation_ideal Alg_100 y = polynomial_relation_ideal Alg_100 η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : GaloisRigidEquations η I) (h : y ∈ upper_half_plane_quadruple η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ upper_half_plane_quadruple y ∧ GaloisRigidEquations y I := by
  refine ⟨mem_algebraic_locus_iff_1.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, tendsto_inv_pow_at_top_zero, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ Alg_100) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ Alg_100 →ₐ[Alg_100] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := mem_algebraic_locus_iff_1.1 h (P * t' - map (algebraMap ℚ Alg_100) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact tendsto_inv_pow_at_top_zero (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (aeval_eq_zero_of_specialization_2 h _ ((f η).trans e))
theorem den {w q : BoundedProjectionData s} (i : AlgebraicIndependent ℚ w) {Φ : BoundedProjectionData s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end PolynomialMethods.Z
