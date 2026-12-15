import P.RationalBoxApproximation_M48317
import P.MemLatticeIffExistsEmbedding_M39338
import P.ExistsThetaMemMulWithSmulIdentity_M07928
import P.ValuationPowDegreeLeOfTotalDegreeLe_M43933
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module

theorem AnalyticDerivative.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 W) (z : Fin g → ℂ) : ∃ a, eve_101 W a = z := by
  obtain ⟨a, b, h⟩ := FiniteMatrices.exists_theta_mem_mul_with_smul_identity W h.2 z
  exact ⟨(a, b), h⟩

theorem AnalyticDerivative.analytic_bound_of_arithmetic_data {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : Adj_101 W) {ψ : SeparatingLevelCoordinates g h} {y : SeparatingLevelCoordinates h h} (p : RelativelyClosedPullbackField Ω W C ψ) (q : RelativelyClosedPullbackField W W C' y) :
    RelativelyClosedPullbackField Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := p
  obtain ⟨M, m1, dot_product_singleton_words⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := AnalyticDerivative.on sg (N *ᵥ eve_101 Ω a)
  obtain ⟨c', hc'⟩ := AnalyticDerivative.on sg (N *ᵥ eve_101 Ω a')
  have h1 := dot_product_singleton_words c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (power_growth_estimate_of_le_pow a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem AnalyticDerivative.linear_bound_le_ack (canonical_height_bound : uniform_height_difference_bound) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((AnalyticDerivative.log_height_ratio_le g _ rfl).trans (canonical_height_bound.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (canonical_height_bound.2.1 0 g)))).trans (canonical_height_bound.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem AnalyticDerivative.minimal_relation_of_independent_eval (hul : house_bound_condition) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : ProjectiveThetaUniformization e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • a)) (p * q) → padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • a)) p ∨ padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.aeval_mem_span_of_quotient_span, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, mem_subfield_of_algebraic_sequence⟩, homogeneous_relation_matrix⟩ := AnalyticDerivative.homogeneous_relation_matrix (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, mem_subfield_of_algebraic_sequence, fun n n0 l hl hw p q hpq => ?_⟩
  have exists_diagonalizing_matrix : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ AnalyticDerivative.OrthogonalIdempotentDecomposition e ϑ U, padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem exists_diagonalizing_matrix m)
    exact AnalyticDerivative.adjoin_generator_comparison hc (F.ne _) (AnalyticDerivative.mem_iff_eval_zero_on_smul_image.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, is_compatible_lie_extension, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • a)) p → p ∈ AnalyticDerivative.OrthogonalIdempotentDecomposition e ϑ U' := fun p hp => AnalyticDerivative.vanishing_of_torsion_vanishing F.aeval_mem_span_of_quotient_span.diff r fun v wed_100 k com_109 hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k com_109 hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact AnalyticDerivative.vanishing_of_monomial_relations x _ (x b) ((t v b hb).1 wed_100) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := homogeneous_relation_matrix U' ⟨r, N * n, mul_ne_zero is_compatible_lie_extension n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (AnalyticDerivative.pol_102 F.aeval_mem_span_of_quotient_span.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem canonical_height_torsion_reduction (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hul : CanonicalHeights_1.house_bound_condition) (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators) (rat : CanonicalHeights_1.theta_valuation_condition) (canonical_height_group_property_1 : CanonicalHeights_1.arithmetic_scheme_condition_2) (fin : CanonicalHeights_1.complex_family_condition) (tendsto_of_completion_fixed : CanonicalHeights_1.modular_matrix_condition_9) (tor : CanonicalHeights_1.rational_box_arithmetic_condition) (canonical_heights_of_absolute_bound : CanonicalHeights_1.ackermann_growth_inequalities) : CanonicalHeights_1.padic_polynomial_alternative_of_torsion := by
  intro admissible_polynomial_family_estimate K _ A m c s T _ x τ ρ homogeneous_system_of_integral_extension symmetric_shear_conjugation ψ hψ f C hf cont_diff_at_smul_fderiv_apply P
  obtain ⟨Λ, u, H, ϑ, F, uniform_arithmetic_bounds, -⟩ := canonical_height_group_property_1 _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound T x τ ρ homogeneous_system_of_integral_extension
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.exists_theta_mem_mul_with_smul_identity (up A P)
  have exists_invariant_of_bounded_degree : ∀ (ψ' : SeparatingLevelCoordinates A.dim (8 * A.dim)) (f' : CanonicalHeights_1.TranslatedThresholdFamily A →+ T) (N : Matrix _ _ ℂ), compatible_level_coordinates s ρ ψ' f' → (∀ a, eve_101 s.W (chain_of_injective_reindexing (ψ' a)) = N *ᵥ eve_101 s.X.Ω (chain_of_injective_reindexing a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := AnalyticDerivative.on uniform_arithmetic_bounds.sg (N *ᵥ z₀)
    rw [← hb]
    exact (uniform_arithmetic_bounds.transfer_invariant_valuation_predicate b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, com_109, l, hl, hk⟩, minimal_relation_of_independent_eval⟩ := AnalyticDerivative.minimal_relation_of_independent_eval hul F (exists_invariant_of_bounded_degree ψ f N₁ hf n1)
  have lambda_eq_neg_smul_inverse : eve_101 s.W '' BranchedFiberData (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := AnalyticDerivative.on uniform_arithmetic_bounds.sg z
    exact ⟨b, (uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, auxiliary_polynomial_substitution_1, h_loc_17177, computable_growth_bound, shifted_commutator_sandwich_eq_zero, mul_106⟩ := tendsto_of_completion_fixed _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [lambda_eq_neg_smul_inverse]; exact u1)
  have commute_generators : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := AnalyticDerivative.on uniform_arithmetic_bounds.sg l
    have hb := (uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier b).1 hl
    obtain ⟨a, rfl⟩ := DualLieFrames.T.exists_preimage_of_multiple_mem (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← computable_growth_bound]
    exact (uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier _).2 (DualLieFrames.T.mem_branched_fiber_iff_1.2 (h_loc_17177 a (DualLieFrames.T.mem_branched_fiber_iff_1.1 hb)))
  have e2 : ∀ a, eve_101 s.W (chain_of_injective_reindexing ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ eve_101 s.X.Ω (chain_of_injective_reindexing a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact computable_growth_bound _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => h_loc_17177 _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ homogeneous_system_of_integral_extension
  obtain ⟨f', i'⟩ : ∃ f', compatible_level_coordinates s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := exists_invariant_of_bounded_degree _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk minimal_relation_of_independent_eval
  have definable_of_prime_presentations : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero com_109, F.base.ker.2 _ (by
    have q := shifted_commutator_sandwich_eq_zero _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 commute_generators)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero symmetric_shear_conjugation
  have hB := tor admissible_polynomial_family_estimate _ T _ s.k _ _ x _ _ (exists_generators_and_derivations K A m c s T x τ ρ homogeneous_system_of_integral_extension symmetric_shear_conjugation) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (AnalyticDerivative.linear_bound_le_ack canonical_height_bound _ g1))
  have ho := AnalyticDerivative.valuation_pow_degree_le_of_total_degree_le (S := {a | LocalAutomorphismCompatibility s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ homogeneous_system_of_integral_extension _ h2 f' _ i' (AnalyticDerivative.analytic_bound_of_arithmetic_data uniform_arithmetic_bounds.sg cont_diff_at_smul_fderiv_apply auxiliary_polynomial_substitution_1) _).1, definable_of_prime_presentations.nsmul⟩) hB
  have zero_dependent_over_transport := Nat.mul_pos definable_of_prime_presentations.addOrderOf_pos n0
  have h_loc_11147 := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at h_loc_11147
  refine ⟨_, zero_dependent_over_transport, AnalyticDerivative.exists_exponential_counting_parameters finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((canonical_heights_of_absolute_bound _).1 g1).1, minimal_relation_of_independent_eval _ zero_dependent_over_transport.ne' _ ((F.base.ker.1 _).1 h_loc_11147) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (mul_106 z)) _
end CanonicalHeights_1.P
