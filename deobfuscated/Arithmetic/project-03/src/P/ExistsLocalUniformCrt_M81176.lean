import P.Core_M13217

namespace IdealMatrices

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap IntermediateField

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L]

open Int_102 in
theorem torsion_action_of_finite_stabilizer {C : Type} [AddCommGroup C] (w : compatible_group_actions K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset Alg_100, ∀ γ : compatible_group_actions K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : Equ_100) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : compatible_group_actions K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  obtain ⟨G, -, h2, h3, h4⟩ := exists_normal_subgroup_index_le_factorial w hf hc
  have h1 : subgroup_action_condition G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (algebraic_number_action_1 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_subgroup_eq_map h1,
      Subgroup.index_map_of_injective _ (coordinate_algebra_map_injective K), restriction_range_eq_fixing_subgroup, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (algebraic_number_action_1 K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (algebraic_number_action_1 K γ)).symm.trans ?_
  rw [fixing_subgroup_eq_map h1, Subgroup.mem_map_iff_mem (coordinate_algebra_map_injective K)]

theorem exi_133 {ζ : Alg_100} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : Equ_100) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : compatible_group_actions K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : Alg_100 →+* Alg_100).eqLocusField (RingHom.id Alg_100)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

theorem exists_local_uniform_crt (z : PeriodIsogenyData X π W φ l) (le : K ≤ L) (f : ∀ γ : compatible_group_actions L, AffineLieMorphism ε π φ (int_106.exists_residue_specialization le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : compatible_group_actions L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → int_106.exists_residue_specialization le γ • P = P) → ∀ N, ¬ p ∣ N → group_condition_of_coprime Y.Φ γ N := by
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
  refine ⟨⟨θ, Φ, W, c, measure_estimate_of_continuous_graph, dyadic_quadratic_valuation_bound⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n) = x • (p ^ s • a : auxiliary_index_type n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end IdealMatrices
