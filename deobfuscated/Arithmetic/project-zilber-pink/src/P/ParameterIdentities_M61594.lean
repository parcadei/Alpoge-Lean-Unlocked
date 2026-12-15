import P.ThetaLevelHypotheses_M96345
import P.OrthogonalTripotentDecomposition_M23159
import P.OrbitApproximationEvenScale_M53254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.scaled_measure_family
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.integral_matrix_polynomial_bound finite_scale_index.ValuationLinearAlgebra

def ParameterIdentities {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def weighted_lie_basis_condition (s : ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ growth_subalgebra.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure CartierFiltrationConditions {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (𝔱 : RootCorootAxioms D.n) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (x : T.X) {p : ℕ} (v : PadicComplexValuation p) (K : BoundedLieFiltration) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : valuation_restricts_to_field v K
  cartier_operator_of_perfect_field : CartierOperator v
  eventually_distance_bound_of_rationality : r.Coprime p ∧ m₀.Coprime p
  weighted_monomial_mem : AdjointReductionConditions v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  bounded_separating_coordinates : FilteredNilpotentSystem o m v.V p δ x
  paired_splitting_comparison : matrix_coordinate_polynomial.HomogeneousIsogenyWitness v C o m δ
def even_theta_parameter_criterion (S : DerivationEmbeddingInvariance) : Prop := derivation_tower_condition_1 S fun D 𝔱 _ o m x => ∀ ε, ParameterIdentities (S.C D) o m ε → ∀ (N : ℕ) (K₁ : BoundedLieFiltration), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : BoundedLieFiltration) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), weighted_lie_basis_condition s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : PadicComplexValuation p) r m₀ δ, CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, Inv_100 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def even_theta_relations_compatibility (S : DerivationEmbeddingInvariance) : Prop := derivation_tower_condition_1 S fun D 𝔱 _ o m x => ∀ ε, ParameterIdentities (S.C D) o m ε → ∀ (s : ValuativeRankOneBounds) l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) μ N₀ K
  (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), weighted_lie_basis_condition s H μ → 0 < N₀ → IsFiniteOrbitCover (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : PadicComplexValuation p) r m₀ δ, CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, Inv_100 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, QuadraticValuationEstimates v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem core_condition_of_finite_extension (S : DerivationEmbeddingInvariance) (all : even_theta_integrality S) (coordinate_extensionality : integer_exponent_data.analytic_integrality_condition) (rat : exists_cartier_lift_of_even_theta_relations S) (sp : even_theta_condition S) (paired_splitting_comparison : matrix_coordinate_polynomial.theta_transform_condition) (pro_100 : even_theta_parameter_criterion S) (phi : even_theta_relations_compatibility S) :
    even_theta_ideal_condition_1 S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := coordinate_extensionality D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, h_arg_3545, N₂, power_growth_estimate_of_le_pow, h3⟩ := paired_splitting_comparison S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, h2⟩ := pro_100 D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh le_one_sub_inv_mul a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, le_one_sub_inv_mul, iterate_two_pow_le_ack, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, exists_ring_maps_with_nilpotent_images⟩ := h1.2 fun a ha => k a (iterate_ack_le_higher_ack (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun cartier_operator_of_perfect_field => ?_⟩
  obtain ⟨j, A, e⟩ := s2.prime_power_move_estimate.2.2.1
  have g : CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, cartier_operator_of_perfect_field, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans iterate_two_pow_le_ack)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans iterate_two_pow_le_ack)).symm⟩, s2, exists_ring_maps_with_nilpotent_images,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (iterate_ack_le_higher_ack (le_sup_right (a := K₁) ha))) δ ⟨s2.prime_power_move_estimate.1, s2.prime_power_move_estimate.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.prime_power_move_estimate.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, cover_estimates_of_valuation F G⟩

end finite_scale_index.scaled_measure_family
