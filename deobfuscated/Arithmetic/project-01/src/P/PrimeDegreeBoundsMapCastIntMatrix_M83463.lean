import P.PrimeRingPropertyOfLe_M07061
import P.ExistsFactorialMultipleMemSpan_M05971
import P.WeightedSumOnCountFibre_M19919
import P.ExistsSmulEqOfNeZero_M17088
import P.FinitePlacesGeTwo_M74023
import P.ExistsNonzeroSmulEqZero_M81506
import P.ExistsEquivariantLiftPreservingSubgrou_M62600

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}

theorem exists_level_fixing_finite_set [NumberField K] (Y : Finset Alg_100) :
    ∃ m, ∀ g : compatible_group_actions K, automorphism_level_condition m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_places_ge_two (N := (int_106.bou_100 (Y : Set Alg_100)).comap (compatible_group_actions K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : Pad_200 K => (nonempty_tagged_preservation w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : TaggedMatrixPreservation (Int_102.pol_102 (e.comp (algebraMap K Alg_100))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).sub_is_relative_derivation_iff _).1 ((E.sub_is_relative_derivation_iff p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem TorsionUniformization_1.prime_degree_bounds_map_cast_int_matrix (h : TorsionUniformization_1 A X π) (σ : compatible_group_actions K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := exists_nonzero_smul_eq_zero h a
  obtain ⟨a', e⟩ := h.exists_theta_mem_mul_with_smul_identity (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem TorsionUniformization_1.exists_rescaled_parameter_bounds (h : TorsionUniformization_1 A X π) {j : ℕ} {P : PairedCoreHypotheses.TranslatedThresholdFamily A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem TorsionUniformization_1.derivation_of_leibniz_1 [NumberField K] [NumberField M] (h : TorsionUniformization_1 A X π) : ∃ m, ∀ σ : compatible_group_actions K, automorphism_level_condition m σ.1 →
    ∀ (j : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := int_106.TranslatedThresholdFamily.exists_factorial_multiple_mem_span M
  obtain ⟨m₁, h₁⟩ := exists_level_fixing_finite_set (K := K) S
  obtain ⟨m₂, h₂⟩ := X.measure_estimate_of_continuous_graph.derivation_of_leibniz_1
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := DualLieFrames.T.UnivariateReduction.weighted_sum_on_count_fibre (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.exists_rescaled_parameter_bounds p
  let D : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine vanish_of_two_pow_torsion π D hc d (exists_smul_eq_of_ne_zero (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.prime_degree_bounds_map_cast_int_matrix σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : compatible_group_actions M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (prime_ring_property_of_le i (le_max_left ..)))⟩, rfl⟩
  have u := h.exists_independent_descent γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ prime_ring_property_of_le i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end finite_place_sum.ControlledFiberMap

end
