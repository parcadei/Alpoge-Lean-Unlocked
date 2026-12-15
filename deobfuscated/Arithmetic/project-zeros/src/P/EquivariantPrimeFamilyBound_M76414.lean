module

public import P.ProjectionZeroImp_M08508
public import P.ExistsWeightedFiberApproximation_M11466
public import P.DistLeOfObservableFamilyClose_M80661
public import P.EquivariantFamilyResidueBound_M18526

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable (w : FlatUltrafilterModel)

theorem equivariant_prime_family_bound (hI : masked_coefficient_condition_1 w.A) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (four_to_nine_index : (characteristic_locus → Γ) → w.A.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → (four_to_nine_index X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε') (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : Nat.Primes → (characteristic_locus → Γ × h_arg_513) → w.A.M.F) (ht : ∀ P, EquivariantFiltrationAssignment (t P))
    (htp : ∀ P E, siegel_uniformization_1 E → satisfies_masked_bounds w.A (t P E))
    (r : (P : Nat.Primes) → (characteristic_locus → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, siegel_uniformization_1 G → (r P G).mul_volume_ball_le_lintegral_of_circle_average = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ P ≤ (w.A.pl P).b (four_to_nine_index X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t P (exi_114 X Rx) ⊞₂ r P G)))
    (h_loc_1054 : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t P (exi_114 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ isi_100 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) (ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A) (hν : ν.supp = Ps)
    (h_loc_21403 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    let S : ℝ := N * (R + 2)
    let height_margin_inequality : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + height_margin_inequality) ∧
      dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.local_divisor_weight ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + height_margin_inequality := by
  intro S height_margin_inequality
  obtain ⟨h_loc_24473, h_finite_46⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_finite_46.exists_reindex_disjoint_dependencies
  have hU' : siegel_uniformization_1 fun ω i => (prime_power_lift_condition_reindex g (sequence_index_bound i) ω, prime_power_lift_condition_reindex g (h_loc_7291 i) ω) := hU.prime_power_lift_condition_reindex g
  have h_mem_2412 : ∀ P ∈ Ps, (coprime_power_twist_height_bound.move ν g).n P =
      (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (prime_power_lift_condition_reindex g (sequence_index_bound i)) (prime_power_lift_condition_reindex g (h_loc_7291 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [h_loc_21403 P hP, ← ((w.A.action_equivariant_and_weight_invariant P g _ 0 (ν.n P)).1), ← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_finset_sum_character_1]
    congr 2
    funext i
    exact (ht P).eqv g _ (h_loc_24473 i)
  obtain ⟨y', h_arg_13517, h_arg_9143, h_arg_10959⟩ := equivariant_family_residue_bound w hI Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ h_loc_1054 hN (fun i => prime_power_lift_condition_reindex g (sequence_index_bound i)) (fun i => prime_power_lift_condition_reindex g (h_loc_7291 i)) hU' I hIn hId (coprime_power_twist_height_bound.move ν g) hν h_mem_2412
  refine ⟨g⁻¹ • y', IsRat.g w.exists_bihomogeneous_coordinates h_arg_13517 g⁻¹, ?_, ?_⟩
  · have hB : g • prime_power_fiber_scaling_finset_sum Finset.univ (fun i => four_to_nine_index (sequence_index_bound i)) = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (prime_power_lift_condition_reindex g (sequence_index_bound i)) := by
      rw [smul_finset_sum_character_1]
      congr 1
      funext i
      exact h_loc_23063 g (sequence_index_bound i) (uniform_pair_iff.mp (h_loc_24473 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_arg_9143
  · have hfin : w.A.type_a_weight_parity_condition (g⁻¹ • y') := (IsRat.g w.exists_bihomogeneous_coordinates h_arg_13517 g⁻¹).fin
    rw [← coprime_power_twist_height_bound.local_divisor_weight_invariant w.d ν g hfin, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_inv_smul]
    exact h_arg_10959

end com_125
