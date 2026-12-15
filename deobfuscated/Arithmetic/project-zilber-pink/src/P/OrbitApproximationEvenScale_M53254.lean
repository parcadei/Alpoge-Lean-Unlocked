import P.AdjointOrbitApproximation_M38193
import P.DifferentialHeightData_M88368

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.scaled_measure_family
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le)

def valuation_restricts_to_field {p : ℕ} (v : PadicComplexValuation p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure FilteredNilpotentSystem {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds m V p
  exists_unique_adic_variable_lift : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 → g ∈ A) → m.SplitInvariantFrame V A
  iso : ∀ (d : ℕ) g, d.Coprime p → WeightedPullbackData D D d (o.mat g) → m.OrderedFamilyIso V m g
  norm_sq_mul_pow_le_sum_of_squares : ∀ (g : T.G) y, m.WittCoordinateLift V y → ∃ s : ℂˣ, m.WittCoordinateLift V (s • g • y)
  exists_integral_commutator_expansion : ∃ s Φ I τ, monodromy_comparison_condition m V p s δ Φ x I τ
  exi_145 : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ WeightedPullbackData D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ polynomial_ideal_point_set_condition m V Δ x
def derivation_tower_condition_1 (S : DerivationEmbeddingInvariance) (P : ∀ (D : IsHypersurfacePresentation) (_ : RootCorootAxioms D.n) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, ContainsSpecialLinear_1 D (ProjectiveRealization.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.cartier_image_condition Alg_100 x → P D 𝔱 T o m x
def even_theta_condition (S : DerivationEmbeddingInvariance) : Prop := derivation_tower_condition_1 S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : PadicComplexValuation p, (∀ M ∈ integral_matrix_polynomial_bound.filtered_action_condition D.n p, integral_matrix_polynomial_bound.mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    (valuation_restricts_to_field v K → ∃ δ, integral_matrix_polynomial_bound.AdjointReductionConditions v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ FilteredNilpotentSystem o m v.V p δ x)
def theta_level_compatibility (S : DerivationEmbeddingInvariance) : Prop := derivation_tower_condition_1 S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : integral_matrix_polynomial_bound.ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (integral_matrix_polynomial_bound.IntegerRingDomain (S.C D) s K N₀)), s.L = H.L ∧ growth_subalgebra.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    integral_matrix_polynomial_bound.IsFiniteOrbitCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, valuation_restricts_to_field v K → ∀ r m₀ δ,
      integral_matrix_polynomial_bound.AdjointReductionConditions v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → FilteredNilpotentSystem o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, integral_matrix_polynomial_bound.CoprimePullbackConditions v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def exists_cartier_lift_of_even_theta_relations (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱 T (o : ProjectiveRealization T D) m, ContainsSpecialLinear_1 D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.cartier_image_condition Alg_100 x

theorem orbit_approximation_even_scale (D : IsHypersurfacePresentation) : WeightedPullbackData D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem ideal_condition_of_intermediate_field (S : DerivationEmbeddingInvariance) (coordinate_extensionality : simultaneous_projective_realization) (rat : exists_cartier_lift_of_even_theta_relations S) (sp : even_theta_condition S) (cr : theta_level_compatibility S) : integral_matrix_polynomial_bound.even_theta_ideal_condition S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := coordinate_extensionality D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, orbit_approximation_even_scale D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, le_one_sub_inv_mul, (dvd_mul_right _ N).trans iterate_two_pow_le_ack, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans iterate_two_pow_le_ack)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, exists_ring_maps_with_nilpotent_images⟩ := h1.2 fun a ha => k a (iterate_ack_le_higher_ack ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 exists_ring_maps_with_nilpotent_images⟩

end finite_scale_index.scaled_measure_family
