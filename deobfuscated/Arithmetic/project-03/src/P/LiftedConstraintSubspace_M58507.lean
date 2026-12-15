import P.GroupConditionOfCoprime_M57589
import P.AevalEqZeroIffOfPrimeRelation_M22079
import P.PrimeDegreeBoundsMapCastIntMatrix_M83463
import P.ExistsFinitePointwiseStabilizerWitness_M16361
import P.ExistsComputableThetaLevel_M91928

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

theorem PeriodIsogenyData.lifted_constraint_subspace (z : PeriodIsogenyData X π W φ l) (le : K ≤ L) (f : ∀ γ : compatible_group_actions L, AffineLieMorphism ε π φ (int_106.exists_residue_specialization le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : auxiliary_index_type n),
      (∀ i, int_106.exists_residue_specialization le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, action_order_condition (fun (γ : compatible_group_actions K) (P : PairedCoreHypotheses.TranslatedThresholdFamily A) => γ • P) m → action_order_condition (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := z.exists_computable_theta_level
  let w : compatible_group_actions L →* AddMonoid.End (PairedCoreHypotheses.TranslatedThresholdFamily A) :=
    (DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)).comp (int_106.exists_residue_specialization le)
  let ρ : ι → auxiliary_index_type n →+ PairedCoreHypotheses.TranslatedThresholdFamily A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, -, u⟩ := law _ (f γ) N is_compatible_lie_extension
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n := z.low
  have up : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lift_preserving_subgroup w ρ (is_dependent_over_set.NondegenerateAdjointRepresentation n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, exists_monic_division_degree_bound⟩ := DualLieFrames.T.UnivariateReduction.weighted_sum_on_count_fibre (r := 2) l z.iso.ne
  have fx : ∀ γ : compatible_group_actions L, (∀ (j : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily A), 2 ^ j • P = 0 → int_106.exists_residue_specialization le γ • P = P) →
      ∀ j, group_condition_of_coprime Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_two_pow_torsion (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := exists_monic_division_degree_bound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have measure_estimate_of_continuous_graph : TorsionActionCompatibility ε θ Φ := by
    refine action_trivial_on_two_power_torsion dyadic_quadratic_valuation_bound ⟨fun γ N is_compatible_lie_extension => ?_, fun N is_compatible_lie_extension => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N is_compatible_lie_extension
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : FiniteRelationWitnesses n N × ι => finite_place_sum.ThetaLevelHypotheses.exists_finite_pointwise_stabilizer_witness (ρ x.2 (exists_coordinate_slice_degree_lt_three x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := is_dependent_over_set.PolynomialSystems.exists_relation_mod_adjoint is_compatible_lie_extension hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (int_106.exists_residue_specialization le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.definable_vector_combination.derivation_of_leibniz_1.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, measure_estimate_of_continuous_graph, dyadic_quadratic_valuation_bound⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n) = x • (p ^ s • a : auxiliary_index_type n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (int_106.exists_residue_specialization le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end finite_place_sum.ControlledFiberMap

end
