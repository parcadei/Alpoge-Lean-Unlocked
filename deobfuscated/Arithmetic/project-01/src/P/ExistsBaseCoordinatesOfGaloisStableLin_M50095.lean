import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.UniformBoundOfProjectiveGenerators_M63322
import P.ArithmeticAction_M59095
import P.ExistsNonzeroSmulEqZero_M81506
import P.MatrixCompatibilityComp_M30299
import P.MemLatticeIffExistsEmbedding_M39338
import P.ScaledBallMeanLeIntegral_M52004
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.MarkedFrame
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap

theorem exists_base_coordinates_of_galois_stable_line {K M : Equ_100} {A : Abe_100 K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} (h : TorsionUniformization_1 A X π)
    (σ : compatible_group_actions K) (f : ∀ P : PairedCoreHypotheses.TranslatedThresholdFamily A, 4 • P = 0 → σ • P = P) (u : finite_place_sum.ControlledFiberMap.period_endomorphism_algebra X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : auxiliary_index_type (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.arithmeticAction_1
  let O : AddSubgroup (finite_place_sum.ControlledFiberMap.period_endomorphism_algebra X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine invariant_subspace_isometry (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : auxiliary_index_type (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := is_dependent_over_set.IntegralPolynomials_4.mem_lattice_iff_int_pair.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => rational_function_valuation_criterion fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => rational_function_valuation_criterion fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := exists_nonzero_smul_eq_zero h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have finite_prime_condition_of_max_valuation_diff : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, finite_prime_condition_of_max_valuation_diff, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, finite_prime_condition_of_max_valuation_diff, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem eve_101 (homogeneous_system_of_integral_extension : etale_solution_specialization_lift) (canonical_height_condition : homogeneous_elimination_and_addition_laws) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : auxiliary_index_type (Fin h) → Q} (dyadic_quadratic_valuation_bound : PadicComplexRealization e W c ε θ)
    {a b : auxiliary_index_type (Fin h)} (l : a - b ∈ NondegenerateAdjointRepresentation _) : HomogeneousEliminationData (exists_homogeneous_polynomial_over_algebra 4 ε θ a) (exists_homogeneous_polynomial_over_algebra 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := homogeneous_system_of_integral_extension h e W c ε θ dyadic_quadratic_valuation_bound
  obtain ⟨-, q, -⟩ := canonical_height_condition h e W c ε θ dyadic_quadratic_valuation_bound T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (mem_branched_fiber_iff_1.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end CanonicalHeights_1.P.MarkedFrame

open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap CanonicalHeights_1.P.MarkedFrame in
theorem CanonicalHeights_1.P.germ_rigidity_of_local_constancy (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (canonical_height_condition : CanonicalHeights_1.homogeneous_elimination_and_addition_laws) (canonical_height_condition_of_polynomial : CanonicalHeights_1.automorphism_lift_equivariance) : CanonicalHeights_1.polynomial_descent_of_iterate := by
  intro K _ A m c s ψ hψ γ a a' r
  have analytic_at_of_local_condition : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ analytic_at_of_local_condition]⟩
  obtain ⟨b', r'⟩ := s.un.definable_vector_combination.action_mem_uniformization_range (CanonicalHeights_1.exists_independent_descent s.le γ) b
  have shifted_commutator_sandwich_eq_zero : ψ (a' - s.l • b') ∈ NondegenerateAdjointRepresentation _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, is_compatible_lie_extension, z⟩ := exists_nonzero_smul_eq_zero s.un.definable_vector_combination (s.l • b)
  have mul_106 : N • ψ (s.l • b) ∈ NondegenerateAdjointRepresentation _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := s.law γ N is_compatible_lie_extension
  rw [(canonical_height_condition_of_polynomial _ _ _ _ _ _ s.dyadic_quadratic_valuation_bound s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ is_compatible_lie_extension u1 mem_subfield_of_algebraic_sequence mul_106]
  refine eve_101 homogeneous_system_of_integral_extension canonical_height_condition s.dyadic_quadratic_valuation_bound ?_
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ψ (s.l • b') - U (ψ (s.l • b)) ∈ NondegenerateAdjointRepresentation _ := s.un.low _ fun i => by
    have q := exists_base_coordinates_of_galois_stable_line s.un.definable_vector_combination (CanonicalHeights_1.exists_independent_descent s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((mem_period_endomorphism_algebra_iff s.X.dyadic_quadratic_valuation_bound.sg).2 (matrix_compatibility_comp hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← triple_sub_one_mul_eq_zero _ mul_106 i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rwa [map_sub, sub_add_sub_cancel] at this
