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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantVectorCovectorFamily
theorem exists_compatible_theta_family (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (X' : EquivariantVectorCovectorFamily O'.a) (𝒟 : Set (EquivariantVectorCovectorFamily O'.a)), d.PrescribedLocalFactors X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, theta_transformation_law Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, ScalarRetractionFamily ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatibleThetaPair Y P := by
  obtain ⟨τ, hτ⟩ := PrimeDistribution_3.exists_frequently_repeated_presentation
  obtain ⟨Ω, d, Y, operator_relations_of_anticommutation, compat, done⟩ := PrimeDistribution_3.exists_theta_sequence_with_steps O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, operator_relations_of_anticommutation, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : PrimeDistribution_3.family_step_condition Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : PrimeDistribution_3.family_step_condition Y n (.adj i)) hn⟩
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (hM : M.paired_integrals_eq_diagonal = 1) {X Y P P' : EquivariantVectorCovectorFamily a}
include hM
private theorem compatible_theta_pair_of_equiv (h : CompatibleThetaPair X P) (e : Eqv X Y) : CompatibleThetaPair Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.place_outside, by rw [← e.S hM, h.eq, field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity, e.change_box_modulus]⟩
private theorem le_smul_of_theta_transformation {l l' c c' : ℝ≥0} (h : CompatibleThetaPair (l • X) P) (h' : CompatibleThetaPair (l' • X) P') (hc : theta_transformation_law P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [EquivariantVectorCovectorFamily.smul_smul_1, EquivariantVectorCovectorFamily.smul_smul_1, mul_assoc, e] at h₁
  rw [EquivariantVectorCovectorFamily.smul_smul_1] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem exists_common_theta_transform {l l' : ℝ≥0} (h : CompatibleThetaPair (l • X) P) (h' : CompatibleThetaPair (l' • X) P') (hc : theta_transformation_law P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantVectorCovectorFamily a, ScalarRetractionFamily ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ CompatibleThetaPair Y Q ∧
      theta_transformation_law P Q ∧ theta_transformation_law P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_loc_23187 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, theta_transformation_law P W → theta_transformation_law ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [EquivariantVectorCovectorFamily.one_smul_family] using hW.smul p 1
  constructor
  · refine theta_comparison_of_scale hM h'.place_outside h.place_outside hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [EquivariantVectorCovectorFamily.one_smul_family] using le_smul_of_theta_transformation hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine theta_comparison_of_scale hM ((equivariant_pair_smul_iff hM).2 h.place_outside) h'.place_outside (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [EquivariantVectorCovectorFamily.smul_smul_1]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h_loc_23187]
    · exact le_smul_of_theta_transformation hM h' h hc.symm (by field_simp)
end Mono
theorem scalar_retraction_family_closure {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {𝒟 : Set (EquivariantVectorCovectorFamily a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, theta_transformation_law Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, ScalarRetractionFamily ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, CompatibleThetaPair Y P) : Nonempty (DenseEquivariantApproximation X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → CompatibleThetaPair (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, smul_polynomial_condition⟩ := hP W hW
      have e := scalar_retraction_add X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => compatible_theta_pair_of_equiv hM smul_polynomial_condition ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem smul_polynomial_condition using ex
  refine ⟨⟨Set.range NNRat.cast, dense_range_nnrat_cast, P, smul_polynomial_condition, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine exists_common_theta_transform hM (smul_polynomial_condition l hl) (smul_polynomial_condition l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, h_arg_8408⟩ := hP W hW
  exact ⟨W, Q, sum, h_arg_8408, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem exists_local_factors_with_interval_measure (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (X' : EquivariantVectorCovectorFamily O'.a), d.PrescribedLocalFactors X X' ∧ Nonempty (FundamentalIntervalMeasure X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := exists_compatible_theta_family O X
  obtain ⟨P⟩ := scalar_retraction_family_closure O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.nonempty_fundamental_interval_measure O'.one⟩

end Ari_102.PrimeLocalAnalysis
