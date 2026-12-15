import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ArithmeticAction_M17987
import P.ExistsLocalUniformCrt_M81176
import P.TorsionNcardLe_M68068
import P.ExistsAlgebraicLiftEx_M23316
import P.ExistsFiniteFixingSetOfFinite_M96191
import P.EncardGeOfShortVector_M94952
import P.ScaledBallMeanLeIntegral_M52004
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.hypersurface_transform_condition
open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Module
variable {K M : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g l h : ℕ}

theorem exists_bounded_conjugate_fields [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : PairedCoreHypotheses.dim A = g) : ∃ (k : Equ_100) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : compatible_group_actions k, finite_place_sum.ControlledFiberMap.ThetaLevelHypotheses A ε (int_106.exists_residue_specialization le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ := IdealMatrices.exi_133 (K := K) (by norm_num) one
  have h_loc_9582 : 8 ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A h_loc_9582
  obtain ⟨K₂, i, le₂, logarithmic_constant_1, h_loc_16716⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le₁)) fin (d ▸ (is_dependent_over_set.encard_ge_of_short_vector _ A _ h_loc_9582).2.le)
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, logarithmic_constant_1.trans (Nat.mul_le_mul_left _ log_106), fun γ =>
    ⟨(h_loc_16716 (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem norm_kronecker_eq_mul {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)} (z : PeriodIsogenyData X π W φ l) {k : Equ_100} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : compatible_group_actions k) a, ∃ a', (∀ i, int_106.exists_residue_specialization le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → a' ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _)) :
    ∃ (k' : Equ_100) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : compatible_group_actions k') a a', 32 • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → (∀ i, int_106.exists_residue_specialization (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := by
  obtain ⟨w, hw⟩ := GroupPower.arithmeticAction_1 ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (Fin 8 → PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (is_dependent_over_set.NondegenerateAdjointRepresentation _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := indexed_polynomial_row.exists_finite_fixing_set_of_finite (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := IdealMatrices.torsion_action_of_finite_stabilizer w (torsion_ncard_le h32).1 (torsion_ncard_le h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (int_106.exists_residue_specialization le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (int_106.exists_residue_specialization le' γ) a a' (funext q)).symm.trans
    ((fx (int_106.exists_residue_specialization le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end CanonicalHeights_1.P.hypersurface_transform_condition

open int_106 Module in
theorem CanonicalHeights_1.P.exists_period_isogeny_data_1 (t : CanonicalHeights_1.uniform_height_difference_bound) (ideal_condition_of_matrix_condition : CanonicalHeights_1.dedekind_arithmetic_condition_23) (definable_vector_combination : CanonicalHeights_1.differential_height_condition_3) (sh : w_arith.AbelianHeights_1.Dual.abelian_embedding_condition) : CanonicalHeights_1.ideal_factorization_condition_1 := by
  intro K _ A m c
  have e : CanonicalHeights_1.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights_1.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := ideal_condition_of_matrix_condition K A m c e
  obtain ⟨M, i, X, π, rfl, b, ana_103⟩ := definable_vector_combination K (CanonicalHeights_1.measure_estimate_of_continuous_graph A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, affine_lie_morphism_of_torsion_fixed, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, dyadic_quadratic_valuation_bound, lw⟩ := z.exists_computable_theta_level
  obtain ⟨k, _, le, deg, fx⟩ := hypersurface_transform_condition.exists_bounded_conjugate_fields hε em.tr.dim
  obtain ⟨k', _, le', total_degree_le_twice, fx'⟩ := hypersurface_transform_condition.norm_kronecker_eq_mul z le fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := is_dependent_over_set.IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, ac, hU⟩ := lw _ (affine_lie_morphism_of_torsion_fixed _ (fx γ)) N is_compatible_lie_extension
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, exists_extension_matrix_data := i, emb := em, ana_103 := ana_103, un := z, finite_polynomial_system_estimate := s, dyadic_quadratic_valuation_bound := dyadic_quadratic_valuation_bound, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights_1.exists_independent_descent le' σ)).1 P o, law := fun σ N is_compatible_lie_extension => ?_ }⟩
  · have q := (GroupPower.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine total_degree_le_twice.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (affine_lie_morphism_of_torsion_fixed _ (fx (CanonicalHeights_1.exists_independent_descent le' σ))) (32 * N) (mul_ne_zero (by norm_num) is_compatible_lie_extension)
    refine ⟨U, ac, fun a o => fx' (CanonicalHeights_1.exists_independent_descent le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
