module

public import P.ExistsEquivariantFamilyExtension_M94964
public import P.ThetaComparisonOfScale_M60011
public import P.NonemptyFundamentalIntervalMeasure_M02777
public import P.BaseChangeCompatibility_M25091
import P.BoundOfPrescribedLocalFactors_M98224

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
theorem exists_compatible_theta_family (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (X' : EquivariantVectorCovectorFamily O'.a) (𝒟 : Set (EquivariantVectorCovectorFamily O'.a)),
      d.PrescribedLocalFactors X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, theta_transformation_law Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        ScalarRetractionFamily ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatibleThetaPair Y P := by
  obtain ⟨τ, hτ⟩ := PrimeDistribution_3.exists_frequently_repeated_presentation
  obtain ⟨Ω, d, Y, hX, hY, h_le_990⟩ := PrimeDistribution_3.exists_theta_sequence_with_steps O X τ
  have eventually_ge_hyperfilter : ∀ t m, ∃ n ≥ m, PrimeDistribution_3.family_step_condition Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, h_le_990 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := eventually_ge_hyperfilter (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := eventually_ge_hyperfilter (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (hM : M.paired_integrals_eq_diagonal = 1) {X Y P P' : EquivariantVectorCovectorFamily a}
include hM
private theorem compatible_theta_pair_of_equiv (h : CompatibleThetaPair X P) (e : Eqv X Y) : CompatibleThetaPair Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.place_outside, by rw [← e.S hM, h.eq, field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity, e.change_box_modulus]⟩
private theorem le_smul_of_theta_transformation {l l' c c' : ℝ≥0} (h : CompatibleThetaPair (l • X) P) (h' : CompatibleThetaPair (l' • X) P')
    (hc : theta_transformation_law P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [EquivariantVectorCovectorFamily.smul_smul_1, EquivariantVectorCovectorFamily.smul_smul_1, mul_assoc c, e, ← EquivariantVectorCovectorFamily.smul_smul_1] at up
  exact up.trans down (hc.smul c c')
private theorem exists_common_theta_transform {l l' : ℝ≥0} (h : CompatibleThetaPair (l • X) P) (h' : CompatibleThetaPair (l' • X) P')
    (hc : theta_transformation_law P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantVectorCovectorFamily a, ScalarRetractionFamily ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      CompatibleThetaPair Y Q ∧ theta_transformation_law P Q ∧ theta_transformation_law P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have mat_106 : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : EquivariantVectorCovectorFamily a}, theta_transformation_law P Q → theta_transformation_law ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [EquivariantVectorCovectorFamily.one_smul_family] using hQ.smul p 1
  refine ⟨theta_comparison_of_scale hM h'.place_outside h.place_outside hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [EquivariantVectorCovectorFamily.one_smul_family] using le_smul_of_theta_transformation hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ mat_106])
  refine theta_comparison_of_scale hM ((equivariant_pair_smul_iff hM).2 h.place_outside) h'.place_outside (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [EquivariantVectorCovectorFamily.smul_smul_1]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact le_smul_of_theta_transformation hM h' h hc.symm (by field_simp)
end Mono
theorem scalar_retraction_family_closure {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a}
    {𝒟 : Set (EquivariantVectorCovectorFamily a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, theta_transformation_law Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      ScalarRetractionFamily ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatibleThetaPair Y P) : Nonempty (DenseEquivariantApproximation X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → CompatibleThetaPair (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, h_loc_22298, h_inj_58⟩ := hP W hW
      have e := scalar_retraction_add X q 0; rw [add_zero] at e
      refine ⟨P, h_loc_22298, fun _ _ => compatible_theta_pair_of_equiv hM h_inj_58 ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P h_loc_22298 h_loc_19477 using pick
  have smul_polynomial_condition : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), CompatibleThetaPair (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact h_loc_19477 _ q rfl
  refine ⟨⟨_, dense_range_nnrat_cast, P, smul_polynomial_condition, fun l _ => hc X hX _ (h_loc_22298 l),
    fun l _ l' _ => hc _ (h_loc_22298 l) _ (h_loc_22298 l'),
    fun l hl l' hl' => exists_common_theta_transform hM (smul_polynomial_condition l hl) (smul_polynomial_condition l' hl') (hc _ (h_loc_22298 l) _ (h_loc_22298 l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (h_loc_22298 l) _ (h_loc_22298 l') s t
  obtain ⟨Q, hQ, h_le_3994⟩ := hP W hW
  exact ⟨W, Q, hsum, h_le_3994, hc _ (h_loc_22298 l) _ hQ, hc _ (h_loc_22298 l') _ hQ⟩
theorem exists_local_factors_with_interval_measure (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (X' : EquivariantVectorCovectorFamily O'.a),
      d.PrescribedLocalFactors X X' ∧ Nonempty (FundamentalIntervalMeasure X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := exists_compatible_theta_family O X
  exact ⟨O', d, X', hd, (scalar_retraction_family_closure O'.one hX hc hs hP).elim fun P => P.nonempty_fundamental_interval_measure O'.one⟩
end Ari_102.PrimeLocalAnalysis
