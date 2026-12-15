import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.NormKroneckerEqMul_M30560
import P.ArithmeticAction_M96786
import P.ExistsRightInverseMinorBound_M11113
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.GaloisNumberFields_1
open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Module Matrix
variable {K M : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g l h : ℕ}

theorem exists_uniform_valuation_bound_of_is_algebraic (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem exists_bounded_conjugate_fields [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : PairedCoreHypotheses.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : Equ_100) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : compatible_group_actions k, finite_place_sum.ControlledFiberMap.ThetaLevelHypotheses A ε (int_106.exists_residue_specialization le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : compatible_group_actions K, (∀ P : PairedCoreHypotheses.TranslatedThresholdFamily A, 8 • P = 0 → γ • P = P) → (∀ ζ : Alg_100, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← exists_uniform_valuation_bound_of_is_algebraic hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, log_106, h_loc_20612⟩ := IdealMatrices.exi_133 (K := K) (mul_ne_zero (by norm_num) n0) one
  have h_loc_9582 : 8 ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A h_loc_9582
  obtain ⟨K₂, i, le₂, logarithmic_constant_1, h_loc_16716⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le₁)) fin (d ▸ (is_dependent_over_set.encard_ge_of_short_vector _ A _ h_loc_9582).2.le)
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  have number_field_eq : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, exists_uniform_valuation_bound_of_is_algebraic hε]
    exact pow_mem (le₂ hζ) n
  have exi_136 : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, exists_uniform_valuation_bound_of_is_algebraic hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, logarithmic_constant_1.trans (Nat.mul_le_mul_left _ log_106), fun γ => ⟨(h_loc_16716 (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ number_field_eq⟩, exi_136,
    fun γ a b => (h_loc_16716 ⟨γ.1, h_loc_20612 γ (b _ one)⟩).2 a⟩

theorem norm_kronecker_eq_mul {X : _root_.finite_place_sum.Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)} (z : PeriodIsogenyData X π W φ l) {k : Equ_100} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : compatible_group_actions k) a, ∃ a', (∀ i, int_106.exists_residue_specialization le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → a' ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _)) {N : ℕ} (is_compatible_lie_extension : N ≠ 0) :
    ∃ (k' : Equ_100) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : compatible_group_actions k') a a', N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → (∀ i, int_106.exists_residue_specialization (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) ∧
      ∀ (γ : compatible_group_actions k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily A), ¬ p ∣ n → n • P = 0 → int_106.exists_residue_specialization le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := GroupPower.arithmeticAction_1 ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (Fin 8 → PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (is_dependent_over_set.NondegenerateAdjointRepresentation _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A (mul_ne_zero z.iso.ne is_compatible_lie_extension)
  have kill : ∀ a, N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := indexed_polynomial_row.exists_finite_fixing_set_of_finite (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := IdealMatrices.torsion_action_of_finite_stabilizer w (torsion_ncard_le is_compatible_lie_extension).1 (torsion_ncard_le is_compatible_lie_extension).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (int_106.exists_residue_specialization le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (int_106.exists_residue_specialization le' γ) a a' (funext q)).symm.trans ((fx (int_106.exists_residue_specialization le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := NaturalPrime.eventually_distance_bound_of_rationality hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : auxiliary_index_type (Fin h) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin h))) = p ^ r • (a : auxiliary_index_type (Fin h) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem number_field_evaluation_estimate {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : auxiliary_index_type n → k} (T : EvenThetaCharacter r E θ) (m0 : m ≠ 0) {U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → U a - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) (b : FiniteRelationWitnesses n m) : θ (U (exists_coordinate_slice_degree_lt_three b)) = θ (exists_coordinate_slice_degree_lt_three b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : auxiliary_index_type n, 2 • m • a = exists_coordinate_slice_degree_lt_three b := ⟨(2 * m : ℚ)⁻¹ • exists_coordinate_slice_degree_lt_three b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := PolynomialSystems.smul_coordinate_mem m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := PolynomialSystems.exists_int_dot_product (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 (nsmul_mem lm m)).1 (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := PolynomialSystems.auxiliary_substitution_mem pm lm
  have q : U (exists_coordinate_slice_degree_lt_three b) = exists_coordinate_slice_degree_lt_three b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_nsmul, LinearMap.smul_apply]
  rw [q, T.eve_101 _ _ (nsmul_mem (nsmul_mem lm m) 2), FiniteIndexBounds.ev T (t := 0) (2 * z + y) ?_, MonomialExpansion.aeval_sum_eq_zero_iff_coeff T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end CanonicalHeights_1.P.GaloisNumberFields_1

open int_106 Module is_dependent_over_set in
theorem CanonicalHeights_1.P.canonical_height_of_dual_embedding (t : CanonicalHeights_1.uniform_height_difference_bound) (ideal_condition_of_matrix_condition : CanonicalHeights_1.dedekind_arithmetic_condition_23) (definable_vector_combination : CanonicalHeights_1.differential_height_condition_3) (sh : w_arith.AbelianHeights_1.Dual.abelian_embedding_condition) : CanonicalHeights_1.fixes_field_of_fixes_torsion_and_roots := by
  intro K _ A m c
  have e : CanonicalHeights_1.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights_1.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := ideal_condition_of_matrix_condition K A m c e
  obtain ⟨M, i, X, π, rfl, b, ana_103⟩ := definable_vector_combination K (CanonicalHeights_1.measure_estimate_of_continuous_graph A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, affine_lie_morphism_of_torsion_fixed, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, dyadic_quadratic_valuation_bound, lw⟩ := z.exists_computable_theta_level
  have q := (NaturalPrime.exi_138 A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) ^ b := fun p hp h => NaturalPrime.mem_of_ramification_not_dvd hp h
  replace q : ((32 * CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) ^ 2)) ≤ CanonicalHeights_1.exists_ring_maps_with_nilpotent_images 1 A.dim := q
  generalize CanonicalHeights_1.arithmetic_function_family_of_intertwining (8 * A.dim) = v at q v0 nd ⊢
  have is_compatible_lie_extension : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, definable_coordinate_bounds, bilinear_operation_bound⟩ := GaloisNumberFields_1.exists_bounded_conjugate_fields hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', total_degree_le_twice, fx', h_loc_7268⟩ := GaloisNumberFields_1.norm_kronecker_eq_mul z le (fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := is_dependent_over_set.IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, ac, hU⟩ := lw _ (affine_lie_morphism_of_torsion_fixed _ (fx γ)) N is_compatible_lie_extension
    exact ⟨U a, hU a hN, ac.1 a⟩) is_compatible_lie_extension
  have c0 : κ ≠ 0 := fun z => dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (m := 4) (by decide) (by norm_num) (chain_of_injective_reindexing 0) (funext fun b => by rw [finite_place_sum.MatrixParameterBounds.reduction_eq_scaled_substitution dyadic_quadratic_valuation_bound, z, zero_mul]; rfl)
  have T : EvenThetaCharacter 2 ε θ := EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) c0 (by simpa only [dyadic_quadratic_valuation_bound.ex, ← dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing] using automorphic_norm_of_orbit_approximation dyadic_quadratic_valuation_bound.sg two_ne_zero)
  have mem : ∀ b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' CanonicalHeights_1.Q x = θ (exists_coordinate_slice_degree_lt_three b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (exists_coordinate_slice_degree_lt_three b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (affine_lie_morphism_of_torsion_fixed _ (fx (CanonicalHeights_1.exists_independent_descent le' σ))) _ is_compatible_lie_extension
      exact (ac.2 _ (PolynomialSystems.up ((dvd_pow_self v two_ne_zero).mul_left 32) (PolynomialSystems.smul_coordinate_mem v0 b))).1.trans
        (GaloisNumberFields_1.number_field_evaluation_estimate T v0 (fun a o => fx' (CanonicalHeights_1.exists_independent_descent le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, exists_extension_matrix_data := i, emb := em, ana_103 := ana_103, un := z, finite_polynomial_system_estimate := s, dyadic_quadratic_valuation_bound := dyadic_quadratic_valuation_bound, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights_1.exists_independent_descent le' σ)).1 P o, law := fun σ N is_compatible_lie_extension => ?_ },
    ⟨W, e.comp (algebraMap k' CanonicalHeights_1.Q), x, dyadic_quadratic_valuation_bound.sg, ⟨⟨_, le' definable_coordinate_bounds⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => h_loc_7268 ⟨γ.1, bilinear_operation_bound γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine total_degree_le_twice.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (affine_lie_morphism_of_torsion_fixed _ (fx (CanonicalHeights_1.exists_independent_descent le' σ))) (32 * N) (mul_ne_zero (by norm_num) is_compatible_lie_extension)
    exact ⟨U, ac, fun a o => fx' (CanonicalHeights_1.exists_independent_descent le_rfl σ) a _ (PolynomialSystems.up (dvd_mul_right 32 _) o) (hU a (PolynomialSystems.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (PolynomialSystems.up (dvd_mul_left N 32) o)⟩
  · have r : ComplexArithmetic.K.field_range_le_of_ratios_generate b = chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) := by ext <;> simp [ComplexArithmetic.K.field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three]
    show ComplexArithmetic.K.EvenAutomorphicFunctionConditions W (ComplexArithmetic.K.field_range_le_of_ratios_generate b) = κ * e (algebraMap k' CanonicalHeights_1.Q (x b))
    rw [r, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, hx]
