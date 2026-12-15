module

public import P.UniformizationDigit_M32292
public import P.SquareCornerFamilyBound_M25964
import P.DistLeOfRareResidueError_M22460
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.TendstoOfFlatValuationTransfer_M08107
import P.ExistsBoundedIntegralRealization_M33384
import P.FinsetSumCharacterCongr_M90102

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (Is power_series_evaluation_condition top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is (top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition (parameter_condition_of_loc)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (observable_relation_comp_1 coordinate_pair_relation)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (on)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
export _root_.Ari_102.PrimeLocalAnalysis.PrimeAverages (exists_filtered_generators)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
export _root_.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval (smul fg_adjoin_and_is_transcendence_basis)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
export _root_.Ari_102.PrimeLocalAnalysis.Loc (comp)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_common_orthogonal_point admissible_ray_prime_power square_corner_family_bound real_place_factor_congr_1 real_place_factor_update real_place_factor_matrix_condition)
export _root_.Ari_102.PrimeLocalAnalysis (bilinear_real_place_factor_eq_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (sum_character_eq_single)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l : ℝ}

theorem window_indicator_eq_zero_or_one (η l μ : ℝ) : window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := by
  unfold window_indicator
  by_cases h : μ ∈ exists_group_factorization η l <;> simp [h]

theorem window_complement_measurable_bounded (η l : ℝ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) :=
  measurable_bounded_on_fundamental_interval.fg_adjoin_and_is_transcendence_basis (p := p) (measurable_bounded_on_fundamental_interval.const (p := p) 1) (window_indicator_measurable_bounded_1 (p := p) η l).1

omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.computable_ite {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : measurable_bounded_on_fundamental_interval p γ) (c : Prop) [Decidable c] :
    measurable_bounded_on_fundamental_interval p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact measurable_bounded_on_fundamental_interval.const 0

variable [W.IsDense]

theorem residue_profile_single {n k : ℕ} (hk : k < n) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 L) (γ : ℝ → ℝ≥0) :
    residue_profile_mem D n (fun i => if i = k then γ else 0) L = D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p k ∘ L) := by
  unfold residue_profile_mem
  have hz : ∀ i ∈ Finset.range n, D.indicator_transform_at_six (if i = k then γ else 0) (admissible_ray_of_local_bounds p i ∘ L) =
      if i = k then D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))
  rw [finset_sum_character_congr_1 hz]
  exact PrimeMeasureTheory_1.sum_character_eq_single (Finset.mem_range.2 hk) _

namespace PrimeDistribution_12
open Ari_102.MetricCone
private noncomputable def projective_residue_value_2 (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  residue_profile_mem D (j + 1) (localized_weight_1 η l j ϱ γ) (projective_residue_combination E₁ E₂ v) ⊞₂ residue_profile_mem D (j + 1) (localized_weight_1 η l j ϱ 0)
      (projective_cases E₁ E₂ v)

private noncomputable def projective_line_component (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.indicator_transform_at_six (γ * (1 - window_indicator η l)) (projective_linear_combination (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂) v) ⊞₂
    D.indicator_transform_at_six (γ * window_indicator η l) (projective_linear_combination (admissible_ray_of_local_bounds p j ∘ E₁) (admissible_ray_of_local_bounds p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}

private theorem bounded_mul_window_compl (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (γ * (1 - window_indicator η l)) :=
  hγ.mul (window_complement_measurable_bounded η l)

private theorem bounded_mul_window (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (γ * window_indicator η l) :=
  hγ.mul (window_indicator_measurable_bounded_1 η l)

private theorem window_component_decomposition (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) (hγ : measurable_bounded_on_fundamental_interval p γ)
    (v : OnePoint (ZMod p)) :
    projective_line_component D η l j γ E₁ E₂ v = residue_profile_mem D (j + 1)
      ((fun i => if i = 0 then γ * (1 - window_indicator η l) else 0) + fun i => if i = j then γ *
          window_indicator η l else 0)
      (projective_residue_combination E₁ E₂ v) := by
  have h_loc_15202 : siegel_uniformization_1 (projective_residue_combination E₁ E₂ v) := (uniform_pair_iff.1 (trace_bound_of_residue_combination v hU)).1
  rw [(residue_profile_add_smul (fun i => (bounded_mul_window_compl hγ).computable_ite (i = 0))
      (fun i => (bounded_mul_window hγ).computable_ite (i = j)) 1 h_loc_15202).1, residue_profile_single (Nat.succ_pos j) h_loc_15202,
      residue_profile_single (Nat.lt_succ_self j) h_loc_15202,
    admissible_ray_composition E₁ E₂ v (Nat.succ_pos j), admissible_ray_composition E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem residue_observable_eq_smul (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) (hγ : measurable_bounded_on_fundamental_interval p γ) (v : OnePoint (ZMod p)) :
    projective_residue_value_2 D η l j ϱ γ E₁ E₂ v = ϱ • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_line_component D η l j γ E₁ E₂ v := by
  classical
  have h_loc_18499 := trace_bound_of_residue_combination v hU
  obtain ⟨h_arg_334, h_arg_309, -⟩ := uniform_pair_iff.1 h_loc_18499
  obtain ⟨h_arg_830, h_arg_6920, -⟩ := uniform_pair_iff.1 hU
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family (E := ![projective_residue_combination E₁ E₂ v, projective_cases E₁ E₂ v]) D (uniformization_pair_of_ne.2 h_loc_18499)
  have hA1 : measurable_bounded_on_fundamental_interval p (window_indicator η l) := window_indicator_measurable_bounded_1 η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0 with h_arg_14139
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - window_indicator η l) else 0 with h_arg_4920
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * window_indicator η l else 0 with h_arg_2380
  have h_loc_15843 : ∀ i, measurable_bounded_on_fundamental_interval p (A i) := fun i => hA1.computable_ite _
  have h_loc_19980 : ∀ i, measurable_bounded_on_fundamental_interval p (B i) := fun i => (bounded_mul_window_compl hγ).computable_ite _
  have h_loc_1035 : ∀ i, measurable_bounded_on_fundamental_interval p (B' i) := fun i => (bounded_mul_window hγ).computable_ite _
  have hBB' : ∀ i, measurable_bounded_on_fundamental_interval p ((B + B') i) := fun i => measurable_bounded_on_fundamental_interval.add (h_loc_19980 i) (h_loc_1035 i)
  have hP : localized_weight_1 η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [localized_weight_1, h_arg_14139, h_arg_4920, h_arg_2380, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : localized_weight_1 η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [localized_weight_1, h_arg_14139, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have h_loc_5234 : ∀ i, measurable_bounded_on_fundamental_interval p ((ϱ • A) i) := fun i => measurable_bounded_on_fundamental_interval.smul (h_loc_15843 i) ϱ
  have hsum := residue_profile_add_smul (D := D) h_loc_5234 hBB' 0 h_arg_334
  have aeval_smul_of_homogeneous_2 : ∀ {E : characteristic_locus → ZMod (p ^ (j + 1))}, siegel_uniformization_1 E → residue_profile_mem D (j + 1) (ϱ • A) E = ϱ • residue_profile_mem D
      (j + 1) A E :=
    fun hE => (residue_profile_add_smul (D := D) h_loc_15843 h_loc_15843 ϱ hE).2.1
  have height_linear_forms_le : ∀ {E : characteristic_locus → ZMod (p ^ (j + 1))}, siegel_uniformization_1 E → residue_profile_mem D (j + 1) A E =
      (witt_lift_comparison D η l j).up (j + 1) E :=
    fun hE => (residue_profile_up (D := D) (Nat.le_succ j) (γ := fun _ => window_indicator η l) (fun _ => hA1) hE).symm
  have h_loc_1352 : residue_profile_mem D (j + 1) (B + B') (projective_residue_combination E₁ E₂ v) = projective_line_component D η l j γ E₁ E₂ v :=
    (window_component_decomposition hU hγ v).symm
  have mul_pair_indexed_matrix_apply : residue_profile_mem D (j + 1) (B + B') (projective_residue_combination E₁ E₂ v) ∈ 𝒦 :=
      by simpa using InvariantIndicatorCone.residue_profile_mem h_loc_5357 hBB' 0
  have h_loc_4313 := h_loc_5357.flat
  have h_loc_15754 := h_loc_4313.smul ϱ (residue_profile_mem D (j + 1) A (projective_residue_combination E₁ E₂ v))
      (by simpa using InvariantIndicatorCone.residue_profile_mem h_loc_5357 h_loc_15843 0)
  have h_loc_17430 := h_loc_4313.smul ϱ (residue_profile_mem D (j + 1) A (projective_cases E₁ E₂ v))
      (by simpa using InvariantIndicatorCone.residue_profile_mem h_loc_5357 h_loc_15843 1)
  unfold projective_residue_value_2 residue_pair_measure
  rw [hP, hP0, hsum.1, aeval_smul_of_homogeneous_2 h_arg_334, aeval_smul_of_homogeneous_2 h_arg_309, h_loc_4313.indep_pair_reassoc h_loc_15754 mul_pair_indexed_matrix_apply h_loc_17430, binary_sum_comm _ (ϱ • _),
    ← h_loc_4313.indep_pair_reassoc h_loc_15754 h_loc_17430 mul_pair_indexed_matrix_apply, ← smul_metric_cone_box, residue_profile_additive v hU h_loc_15843 (D := D), height_linear_forms_le h_arg_830, height_linear_forms_le h_arg_6920,
    h_loc_1352]


private theorem exists_compatible_residue_pair (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) (hγ : measurable_bounded_on_fundamental_interval p γ) :
    ∃ n', Mri_100.compatible_ring_filtrations (residue_pair_measure D η l j E₁ E₂) n' ∧ mem_polar_cone_1 (residue_pair_measure D η l j E₁ E₂) ∧
      (∀ x, admissible_point x → Mri_100.weighted_witt_matrix_condition (residue_pair_measure D η l j E₁ E₂) n' x ∧ matrix_family_bilinear_form (residue_pair_measure D η l j E₁ E₂) x = 0) ∧
      ∀ v, Mri_100.weighted_witt_matrix_condition (residue_pair_measure D η l j E₁ E₂) n' (projective_line_component D η l j γ E₁ E₂ v) ∧
        matrix_family_bilinear_form (projective_line_component D η l j γ E₁ E₂ v) (residue_pair_measure D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hU
  have hA : measurable_bounded_on_fundamental_interval p (window_indicator η l) := window_indicator_measurable_bounded_1 η l
  have h_mem_2233 : ∀ μ, window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := window_indicator_eq_zero_or_one η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0 with h_arg_1638
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - window_indicator η l else 1 with h_arg_3144
  have ha : ∀ i, measurable_bounded_on_fundamental_interval p (a i) := fun i => hA.computable_ite _
  have hc : ∀ i, measurable_bounded_on_fundamental_interval p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [window_complement_measurable_bounded η l, measurable_bounded_on_fundamental_interval.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases h_mem_2233 μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : residue_pair_measure D η l j E₁ E₂ = residue_profile_mem D (j + 1) a E₁ ⊞₂ residue_profile_mem D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (residue_profile_up (Nat.le_succ j) (fun _ => hA) h₁)
        (residue_profile_up (Nat.le_succ j) (fun _ => hA) h₂)
  set definable_exists_of_reindexing := residue_profile_mem D (j + 1) c E₁ ⊞₂ residue_profile_mem D (j + 1) c E₂ with h_arg_13974
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hU
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family (n := j + 1) D (uniformization_pair_of_ne.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) →
      residue_profile_mem D (j + 1) δ E₁ ⊞₂ residue_profile_mem D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    h_loc_5357.flat.box _ (h_loc_5357.residue_profile_mem hδ 0) _ (h_loc_5357.residue_profile_mem hδ 1)
  have h_loc_8305 : B.filtered_generator_condition_1 (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x := fun x hx =>
    ⟨h_loc_5357.preserved_under_nonneg_shift x hx, bou_100.on (h_loc_5357.fix x hx) h_loc_8305⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → residue_profile_mem D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => h_loc_5357.residue_profile_mem hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → residue_profile_mem D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => h_loc_5357.residue_profile_mem hδ 1
  have hsum : residue_pair_measure D η l j E₁ E₂ ⊞₂ definable_exists_of_reindexing = FilteredNilpotentGenerators.top W B := by
    rw [hV, h_arg_13974, h_loc_5357.flat.partial_add_interchange (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (residue_profile_add_smul ha hc 1 h₁).1, ← (residue_profile_add_smul ha hc 1 h₂).1, hac,
      residue_profile_one h₁, residue_profile_one h₂, ← (independent_sum_and_orthogonality h₁₂).1,
      FilteredNilpotentGenerators.Is.top hB]
  have h_loc_14041 : residue_pair_measure D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨h_loc_8599, h_loc_22400, h_arg_6258, automorphy_function_size⟩ := power_series_map_of_derivations (hon _ h_loc_14041) (hon _ (hmem hc)) hsum
  refine ⟨_, h_loc_8599, (hon _ h_loc_14041).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := exists_common_orthogonal_point h_loc_8599 ⟨(hon _ h_loc_14041).1, FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc (hon _ h_loc_14041).2⟩
      ⟨h_loc_22400, FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc h_arg_6258⟩ hx
    exact ⟨k, e⟩
  have hFG := trace_bound_of_residue_combination v hU
  obtain ⟨hF, hG, h_arg_3076⟩ := uniform_pair_iff.1 hFG
  obtain ⟨h_arg_943, h_arg_3461⟩ := exists_common_uniform_family (n := j + 1) D (uniformization_pair_of_ne.2 hFG)
  have h_loc_914 : residue_pair_measure D η l j E₁ E₂ = residue_profile_mem D (j + 1) a (projective_residue_combination E₁ E₂ v) ⊞₂ residue_profile_mem D (j + 1) a
      (projective_cases E₁ E₂ v) :=
    hV.trans (residue_profile_additive v hU ha).symm
  have h_mem_291 : residue_pair_measure D η l j E₁ E₂ ∈ h_arg_943 := h_loc_914 ▸ h_arg_3461.flat.box _ (h_arg_3461.residue_profile_mem ha 0) _ (h_arg_3461.residue_profile_mem ha 1)
  have h_mem_1834 : definable_exists_of_reindexing ∈ h_arg_943 := by
    rw [h_arg_13974, ← residue_profile_additive v hU hc]; exact h_arg_3461.flat.box _ (h_arg_3461.residue_profile_mem hc 0) _ (h_arg_3461.residue_profile_mem hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - window_indicator η l) else 0) + fun i => if i = j then γ * window_indicator η l
        else 0 with h_arg_11181
  have hb : ∀ i, measurable_bounded_on_fundamental_interval p (b i) := fun i => ((bounded_mul_window_compl hγ).computable_ite _).add
      ((bounded_mul_window hγ).computable_ite _)
  have hu : projective_line_component D η l j γ E₁ E₂ v = residue_profile_mem D (j + 1) b (projective_residue_combination E₁ E₂ v) :=
    window_component_decomposition hU hγ v
  have hum : projective_line_component D η l j γ E₁ E₂ v ∈ h_arg_943 := hu ▸ h_arg_3461.residue_profile_mem hb 0
  have h_loc_15817 : B.filtered_generator_condition_1 (fun ω α => ![projective_residue_combination E₁ E₂ v, projective_cases E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (residue_family_compatible_2.local_bound_matrix_image (projective_pair_compatible E₁ E₂ v) ω ω').1 (h_loc_8305 h)
  refine ⟨(automorphy_function_size _ (bou_100.on (h_arg_3461.fix _ hum) h_loc_15817)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact h_arg_3461.flat.add _ h_mem_291 _ h_mem_1834 _ hum
  have h_mem_1244 : residue_profile_mem D (j + 1) a (projective_residue_combination E₁ E₂ v) ∈ h_arg_943 := h_arg_3461.residue_profile_mem ha 0
  have h_mem_1714 : residue_profile_mem D (j + 1) a (projective_cases E₁ E₂ v) ∈ h_arg_943 := h_arg_3461.residue_profile_mem ha 1
  rw [h_loc_914, h_arg_3461.flat.add _ h_mem_1244 _ h_mem_1714 _ hum, hu]
  have hnb := residue_profile_equivariant (D := D) (j := j + 1) hb
  rw [bilinear_form_eq_zero_of_indep h_arg_3076 (hnb.preserved_under_nonneg_shift _ hF) (Eqv.exists_base_coordinates_of_galois_stable_line hnb.eqv hF)
      (Eqv.exists_base_coordinates_of_galois_stable_line (residue_profile_equivariant (D := D) (j := j + 1) ha).eqv hG),
    (residue_profile_add_smul hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases h_mem_2233 μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem integral_residue_pair_1 (to_homogeneous_elimination_data : HomogeneousEliminationData p η l) (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    isi_100 (residue_pair_measure D η l j E₁ E₂) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) to_homogeneous_elimination_data.meromorphic_data
  have hA : measurable_bounded_on_fundamental_interval p (window_indicator η l) := window_indicator_measurable_bounded_1 η l
  have hr₁ : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E₁) := siegel_uniformization_1.comp h₁ (residue_map_of_le (Nat.le_succ j))
  have hr₂ : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E₂) := siegel_uniformization_1.comp h₂ (residue_map_of_le (Nat.le_succ j))
  have h_loc_1352 : ∀ i : ℕ, measurable_bounded_on_fundamental_interval p ((fun _ : ℕ => window_indicator η l) i) := fun _ => hA
  have h_loc_22590 := residue_profile_equivariant (D := D) (j := j) h_loc_1352
  have hsq : ∀ {E : characteristic_locus → ZMod (p ^ j)}, siegel_uniformization_1 E → isi_100 (residue_profile_mem D j (fun _ => window_indicator η l) E) ^ 2 =
      j * det_scaled_evaluations_eq_smul η := by
    intro E hE
    rw [← pairing_self_eq_norm_sq, (residue_profile_add_smul h_loc_1352 h_loc_1352 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, CommonMeasureFamily.measure_eq_real_line D hp3, ← (HomogeneousEliminationData.window_indicator_moments to_homogeneous_elimination_data).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
  have hip : matrix_family_bilinear_form (residue_profile_mem D j (fun _ => window_indicator η l) (dist_le_of_rare_residue_error p j ∘ E₁))
      (residue_profile_mem D j (fun _ => window_indicator η l) (dist_le_of_rare_residue_error p j ∘ E₂)) = 0 :=
    bilinear_form_eq_zero_of_indep (Indep.mono h₁₂ (FiniteMeasureModels.observable_relation_comp_1 E₁ (dist_le_of_rare_residue_error p j))
        (FiniteMeasureModels.observable_relation_comp_1 E₂ (dist_le_of_rare_residue_error p j)))
      (h_loc_22590.preserved_under_nonneg_shift _ hr₁) (Eqv.exists_base_coordinates_of_galois_stable_line h_loc_22590.eqv hr₁) (Eqv.exists_base_coordinates_of_galois_stable_line h_loc_22590.eqv hr₂)
  show isi_100 (residue_profile_mem D j (fun _ => window_indicator η l) (dist_le_of_rare_residue_error p j ∘ E₁) ⊞₂ residue_profile_mem D j (fun _ => window_indicator η l)
      (dist_le_of_rare_residue_error p j ∘ E₂)) ^ 2 = _
  rw [norm_add_sq_1, hsq hr₁, hsq hr₂, hip]
  ring

private theorem projective_combination_reduction (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    siegel_uniformization_1 (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) :=
  (uniform_pair_iff.1 (uniformization_projective_transform (uniformization_digit hU hi) v).1).1

private theorem projective_combination_observable {e e' : characteristic_locus → ZMod p} (v : OnePoint (ZMod p)) :
    observable_relation (projective_linear_combination e e' v) (exi_114 e e') := by
  cases v with
  | infty => exact FiniteMeasureModels.coordinate_pair_relation e e'
  | coe s => exact FiniteMeasureModels.observable_relation_comp_1 (exi_114 e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem joint_ray_observable (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) (hj : 0 < j) :
    Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂)) (exi_114 (admissible_ray_of_local_bounds p j ∘ E₁) (admissible_ray_of_local_bounds p j ∘ E₂)) := by
  have h := siegel_uniformization_digits (uniformization_pair_of_ne.2 hU)
  exact indep_coordinate_of_not_mem h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem window_mul_complement_eq_zero (μ : ℝ) : (γ * (1 - window_indicator η l)) μ * (γ * window_indicator η l) μ = 0 := by
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]

private theorem window_partition_identity : γ * (1 - window_indicator η l) + γ * window_indicator η l = γ := by
  funext μ
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]

omit [NormalizedMeasureAction.IsDense W] in
private theorem weighted_matrix_condition_finset_sum {n n' : W.M.F} (h : Mri_100.compatible_ring_filtrations n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, Mri_100.weighted_witt_matrix_condition n n' (u i)) : Mri_100.weighted_witt_matrix_condition n n' (prime_power_fiber_scaling_finset_sum t u) := by
  simp only [← Finset.mem_toList] at hu; unfold prime_power_fiber_scaling_finset_sum; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.filtration_split_iff 0).2 (by simp)
  | cons a L ih => exact h.weighted_matrix_condition_add_2 (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem indep_const_of_loc {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) : Indep Z fun _ : characteristic_locus => () :=
  ⟨int_109, Loc.comp int_109 fun _ => (), fun c z => by
    rw [FiniteMeasureModels.probability_eq_one_of_forall (fun _ => Subsingleton.elim _ _ : ∀ _ : characteristic_locus, () = z), mul_one]
    simp⟩

private theorem exists_compatible_observable (hU : siegel_uniformization_1 (exi_114 E₁ E₂)) (hγ : measurable_bounded_on_fundamental_interval p γ) :
    ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 ∧
      (∀ x, admissible_point x → Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 x ∧ matrix_family_bilinear_form
          (observable_family_value W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 (projective_residue_value_2 D η l j ϱ γ E₁ E₂ v) := by
  have double_le_scaled_pow : siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω := uniformization_pair_of_ne.2 hU
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients double_le_scaled_pow (indep_const_of_loc double_le_scaled_pow.1)
  obtain ⟨h_arg_3910, h_loc_8599, ⟨h_le_5481, hXB⟩, ⟨h_arg_820, h_arg_6579⟩, -, h_loc_10909⟩ := observable_family_polar_bounds (W := W) double_le_scaled_pow hB
  refine ⟨h_arg_3910, h_loc_8599, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := exists_common_orthogonal_point h_loc_8599 ⟨h_le_5481, FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc hXB⟩ ⟨h_arg_820, FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc h_arg_6579⟩ hx
    exact ⟨h1, h2⟩
  have mem_and_valuation_lt_one_of_specialization : ∀ i, observable_relation (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂))
      (fun ω α => admissible_ray_of_local_bounds p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have h_lt_225 : ∀ i < j + 1, ∀ x : W.M.F, bou_100 (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) x →
      Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 x := fun i hi x hx =>
    h_loc_10909 i hi x (bou_100.mono hx (mem_and_valuation_lt_one_of_specialization i))
  unfold projective_residue_value_2 residue_profile_mem
  refine h_loc_8599.weighted_matrix_condition_add_2 (weighted_matrix_condition_finset_sum h_loc_8599 _ _ fun i hi => ?_) (weighted_matrix_condition_finset_sum h_loc_8599 _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [admissible_ray_composition E₁ E₂ v hi']
    exact h_lt_225 i hi' _ (bounded_projective_indicator D (uniformization_digit hU hi') (measurable_bounded_transform hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := uniform_pair_iff.1 (uniformization_digit hU hi')
    have hP := measurable_bounded_transform (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (measurable_bounded_on_fundamental_interval.const 0) i
    rw [projective_cases_comp_ray E₁ E₂ v i]
    rcases v with _ | v
    exacts [h_lt_225 i hi' _ (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      h_lt_225 i hi' _ (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end PrimeDistribution_12

variable {j : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))

include hE

open PrimeDistribution_12 in
theorem uniform_coefficient_control (h : HomogeneousEliminationData p η l) {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {q y : ReductionCompatible W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (quadratic_forms_eq_sum_embeddings : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ L))
    (ny : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (y L) (coefficient_bound_of_algebraic_independence D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ≤
        isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_average_term D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s ⊞₂ t • observable_family_value W (j + 1) ![E₁, E₂])) := by
  have h1 := bounded_mul_window_compl (η := η) (l := l) hγ
  have h2 := bounded_mul_window (η := η) (l := l) hγ
  obtain ⟨h_arg_3910, h_loc_8599, hinv, h_le_267⟩ := exists_compatible_observable (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := square_corner_family_bound h_loc_8599 C (fun v _ => h_le_267 v) (fun v _ =>
    let ⟨coefficient_norm_4, hL2, _⟩ := uniform_pair_iff.1 (uniformization_projective_transform hE v).1
    measurable_corner_bounds v hE (le_trans (by norm_num) h.meromorphic_data) (measurable_bounded_transform hγ)
        (measurable_bounded_transform (measurable_bounded_on_fundamental_interval.const 0))
      (Eqv.exists_base_coordinates_of_galois_stable_line hq coefficient_norm_4) (Eqv.exists_base_coordinates_of_galois_stable_line hy hL2) (quadratic_forms_eq_sum_embeddings _ coefficient_norm_4) (ny _ hL2)) s
  obtain ⟨n', h_arg_8548, -, h_arg_3183, hV⟩ := exists_compatible_residue_pair (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have h_loc_1352 : real_place_factor p C (projective_line_component D η l j γ E₁ E₂) s = projective_average_term D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : projective_line_component D η l 0 γ E₁ E₂ = fun v =>
          D.indicator_transform_at_six (γ * (1 - window_indicator η l) + γ * window_indicator η l) (projective_linear_combination (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂) v) := by
        funext v
        rw [CommonMeasureFamily.add D h1 h2 (projective_combination_reduction hE (by omega) v)]
        rfl
      rw [e, projective_average_term]
      exact real_place_factor_add D (uniformization_digit hE (by omega)) h1 C s h2 (window_mul_complement_eq_zero)
    · exact CommonMeasureFamily.bounded_parameter_restriction D (uniformization_digit hE (by omega))
        (joint_ray_observable hE hj) h1 C _ (fun v _ => bou_100.mono
          (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv _ h2) (projective_combination_reduction hE (by omega) v)) (projective_combination_observable v)) s
  have h_loc_3054 : real_place_factor p C (projective_residue_value_2 D η l j ϱ γ E₁ E₂) s =
      projective_average_term D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ := by
    rw [real_place_factor_congr_1 (fun v _ => (residue_observable_eq_smul hE hγ v).trans (binary_sum_comm _ _)),
      real_place_factor_update h_arg_8548 (fun v _ => (hV v).1) ϱ s, h_loc_1352]
  have h_loc_10190 : Mri_100.weighted_witt_matrix_condition (residue_pair_measure D η l j E₁ E₂) n' (projective_average_term D η l j γ C E₁ E₂ s) :=
    h_loc_1352 ▸ real_place_factor_matrix_condition h_arg_8548 (fun v _ => (hV v).1) s
  have h_loc_5810 : matrix_family_bilinear_form (residue_pair_measure D η l j E₁ E₂) (projective_average_term D η l j γ C E₁ E₂ s) = 0 := by
    rw [← h_loc_1352, bilinear_real_place_factor_eq_sum h_arg_8548 (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [matrix_family_pairing_comm]; exact (hV v).2
  have h_loc_15538 : isi_100 (projective_average_term D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p := by
    have hm := CommonMeasureFamily.measure_eq_real_line D (by have := h.meromorphic_data; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [projective_average_term, ← real_place_factor_add D (uniformization_digit hE (by omega)) h1 C s h2 (window_mul_complement_eq_zero),
        window_partition_identity, integral_square_identity D (uniformization_digit hE (by omega)) hγ C s, hm]
    · rw [projective_average_term, norm_add_sq_1, bilinear_form_eq_zero_of_indep (joint_ray_observable hE hj)
        (real_place_factor_mem_polar D (uniformization_digit hE (by omega)) h1 C s)
            (bounded_projective_combination_1 D (uniformization_digit hE (by omega)) h1 C s)
        (bounded_projective_combination_1 D (uniformization_digit hE (by omega)) h2 C s), integral_square_identity D
            (uniformization_digit hE (by omega)) h1 C s,
        integral_square_identity D (uniformization_digit hE (by omega)) h2 C s, hm]
      obtain ⟨h_ne_zero_368, hQi, -⟩ := (exists_integrable_majorant C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (rea_101 p) := hm ▸ CommonMeasureFamily.finite_model_measure D
      have hsupp : rea_101 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ CommonMeasureFamily.measure_compl_ico_eq_zero D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h, h_ne_zero_368]
  have hnorm : isi_100 (real_place_factor p C (projective_residue_value_2 D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) +
        ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p := by
    rw [h_loc_3054, norm_add_sq_1, gauss_valuation_smul, h_loc_15538,
      matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, h_loc_5810, mul_pow, integral_residue_pair_1 h hE]
    push_cast; ring
  have h_loc_10646 : mem_polar_cone_1 (projective_average_term D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [projective_average_term, ← real_place_factor_add D (uniformization_digit hE (by omega)) h1 C s h2 (window_mul_complement_eq_zero),
        window_partition_identity]
      exact real_place_factor_mem_polar D (uniformization_digit hE (by omega)) hγ C s
    · exact (indep_sum_polar_properties (joint_ray_observable hE hj) (real_place_factor_mem_polar D (uniformization_digit hE (by omega)) h1 C s)
        (bounded_projective_combination_1 D (uniformization_digit hE (by omega)) h1 C s)
            (bounded_projective_combination_1 D (uniformization_digit hE (by omega)) h2 C s)).2
        (real_place_factor_mem_polar D (uniformization_digit hE (by omega)) h2 C s)
  have h_loc_10777 : mem_polar_cone_1 (real_place_factor p C (projective_residue_value_2 D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [h_loc_3054, matrix_family_pairing_comm, Ari_102.Mri_100.compatible_ring_filtrations.pairing_affine_combination h_arg_8548 h_loc_10190 (h_arg_3183 x hx).1, matrix_family_pairing_comm x
        (residue_pair_measure D η l j E₁ E₂),
      (h_arg_3183 x hx).2, mul_zero, add_zero, matrix_family_pairing_comm]
    exact h_loc_10646 x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (matrix_norm_nonneg _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (matrix_norm_nonneg _) heq) h3 hs
    exact ⟨by rw [h_loc_3054, binary_sum_comm] at hn; exact hn, SquareCornerBounds.preserved_under_nonneg_shift h_loc_8599
        (real_place_factor_matrix_condition h_loc_8599 (fun v _ => h_le_267 v) s) hn h_loc_10777 hinv⟩

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
