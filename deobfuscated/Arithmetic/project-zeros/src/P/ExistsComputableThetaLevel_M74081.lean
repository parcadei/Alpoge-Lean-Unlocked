module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.PairingActionInvariant_M21962

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisFamily_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_computable_theta_level (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a Θ : galois_weight_type L} (ha : E.EncodingSizeBounds m a q) (hΘ : E.EncodingSizeBounds m Θ q)
    (ξ : ℝ≥0) {X X' : characteristic_locus → mem_of_coordinate_extension E.w.D q} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    E.S.b (E.ℛ.pow_100 a q X') (E.S.exists_fixed_tripotent_of_idempotent (ξ • E.ℛ.pow_100 Θ q X')) =
      E.S.b (E.ℛ.pow_100 a q X) (E.S.exists_fixed_tripotent_of_idempotent (ξ • E.ℛ.pow_100 Θ q X)) := by
  obtain ⟨g, hg⟩ := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.conj hX hX'
  subst hg
  have inertia_action_of_finite_order : ∀ {b : galois_weight_type L}, E.EncodingSizeBounds m b q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have h1 : E.ℛ.pow_100 a q (Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g X) = g • E.ℛ.pow_100 a q X :=
    ((E.ℛ.eqv (inertia_action_of_finite_order ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.pow_100 Θ q (Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g X) = g • E.ℛ.pow_100 Θ q X :=
    ((E.ℛ.eqv (inertia_action_of_finite_order hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← Ari_102.PrimeLocalAnalysis.residue_smul_comm, ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation E.S, ExtendedRiemannHypothesis_1.EquivariantResidueModel.pairing_action_invariant E.S]

end ExtendedRiemannHypothesis_1.GaloisFamily_1

end
