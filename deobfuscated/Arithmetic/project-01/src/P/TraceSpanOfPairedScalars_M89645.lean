import P.ExistsExponentialCountingParameters_M92621
import P.SiegelLatticeIntegrality_M54537
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights_1.P.ComplexMatrix_2
open Matrix is_dependent_over_set ComplexArithmetic.K TorsionPoints_1.P.FiniteMatrixFamily_1 CanonicalHeights_1.P.TorsionMatrices
open TorsionPoints_1 (local_parameter)

theorem weighted_power_estimate_1 (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (eval_product_coeff_relation : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using GroupPowers.scaled_power_bound 0 d w k a a c e' hd hk le_rfl hb (he.trans eval_product_coeff_relation) t (by simpa using h)

theorem ack_lower_bounds (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem trace_span_of_paired_scalars {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 shifted_commutator_sandwich_eq_zero, add_mem h2 mul_106, by rw [map_add]; exact add_mem h3 ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem exists_scale_matrix_representation {h : ℕ} {W N : SiegelGeometry.WittCoordinateLift h} (hN : ∀ a ∈ DualLieFrames.T.BranchedFiberData h, ∃ a' ∈ DualLieFrames.T.BranchedFiberData h, eve_101 W a' = N *ᵥ eve_101 W a) :
    ∃ y : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h), (∀ a, eve_101 W (chain_of_injective_reindexing (y a)) = N *ᵥ eve_101 W (chain_of_injective_reindexing a)) ∧ ∀ l ∈ NondegenerateAdjointRepresentation (Fin h), y l ∈ NondegenerateAdjointRepresentation (Fin h) := by
  have key : ∀ k : SiegelGeometry.power_series_order_ideal h, ∃ m : SiegelGeometry.power_series_order_ideal h → ℤ, (SiegelGeometry.derivation_to_triples W *ᵥ fun i => (m i : ℂ)) = (N * SiegelGeometry.derivation_to_triples W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem.2 (IntegralPolynomials_4.mem_adjoint_representation_iff.1 (integral_representation_iff_exists_int_coeff.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem.1 m
    have e1 : exists_kernel_vector_or_bounded_multiplier l = siegel_lattice_integrality fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [siegel_lattice_integrality, exists_kernel_vector_or_bounded_multiplier]
    rw [e1, lattice_map_eq_mul_vec, complex_coordinates_eq_matrix_mul, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : SiegelGeometry.derivation_to_triples W * local_parameter ℂ (of m)ᵀ = N * SiegelGeometry.derivation_to_triples W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨period_embedding_of_projective_criterion (of m)ᵀ, fun a => ?_, projective_embedding_mem _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [period_embedding_coordinates, complex_coordinates_eq_matrix_mul, complex_coordinates_eq_matrix_mul, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end CanonicalHeights_1.P.ComplexMatrix_2
