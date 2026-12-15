import P.PolynomialAtlasHypotheses_M38138
import P.ValuationPowDegreeLeOfTotalDegreeLe_M16581

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem translate_zero_1 (Z : NormalizedWeightCoordinates dep → prime_residue_family) : exists_fraction_of_adjoin_eq dep (0 : ι → prime_measure_index_1) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [exists_fraction_of_adjoin_eq]

def triangular_coordinate_change (s : Finset (FilteredNilpotentGenerators dep)) (y : ι → prime_measure_index_1) (Z : NormalizedWeightCoordinates dep → prime_residue_family) : NormalizedWeightCoordinates dep → prime_residue_family
  | (β, false) => if β ∈ s then Z (β, false) + y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem specialize_empty (y : ι → prime_measure_index_1) (Z : NormalizedWeightCoordinates dep → prime_residue_family) : triangular_coordinate_change ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [triangular_coordinate_change]

theorem specialize_univ (y : ι → prime_measure_index_1) (Z : NormalizedWeightCoordinates dep → prime_residue_family) : triangular_coordinate_change Finset.univ y Z = exists_fraction_of_adjoin_eq dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [triangular_coordinate_change, exists_fraction_of_adjoin_eq]

theorem specialize_insert {s : Finset (FilteredNilpotentGenerators dep)} {β : FilteredNilpotentGenerators dep} (hβ : β ∉ s) (y : ι → prime_measure_index_1) (Z : NormalizedWeightCoordinates dep → prime_residue_family) :
    triangular_coordinate_change (insert β s) y Z = FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (triangular_coordinate_change s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [triangular_coordinate_change, FiniteMeasures.finite_polynomial_system_estimate, hγ, hβ]
    · simp [triangular_coordinate_change, FiniteMeasures.finite_polynomial_system_estimate, hγ]
  · simp [triangular_coordinate_change, FiniteMeasures.finite_polynomial_system_estimate]

theorem fraction_property_of_adjoin {P : (NormalizedWeightCoordinates dep → prime_residue_family) → Prop} {y : ι → prime_measure_index_1} {Z : NormalizedWeightCoordinates dep → prime_residue_family} (base : P Z)
    (step : ∀ V β, P V → P (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) V)) : P (exists_fraction_of_adjoin_eq dep y Z) := by
  rw [← specialize_univ]
  induction (Finset.univ : Finset (FilteredNilpotentGenerators dep)) using Finset.induction_on with
  | empty => rwa [specialize_empty]
  | insert β s hβ ih => exact specialize_insert hβ y Z ▸ step _ β ih

def coordinate_translation {A : Type} [CommRing A] (y : ι → A) : (NormalizedWeightCoordinates dep → A) →+ (NormalizedWeightCoordinates dep → A) where
  toFun := exists_fraction_of_adjoin_eq dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [exists_fraction_of_adjoin_eq]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [exists_fraction_of_adjoin_eq, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem witt_coordinate_hom_surjective {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (coordinate_translation (dep := dep) y) := fun v =>
  ⟨exists_fraction_of_adjoin_eq dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [coordinate_translation, exists_fraction_of_adjoin_eq]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem generator_depth_lt (hd : ∀ l, dep l ≤ n) (β : FilteredNilpotentGenerators dep) : FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hd _)

def generator_index (hd : ∀ l, dep l ≤ n) (β : FilteredNilpotentGenerators dep) : Fin n := ⟨FilteredNilpotentGenerators.mul_mem_of_compatible_extension β, generator_depth_lt hd β⟩

def interpolated_weight (s t : FilteredNilpotentGenerators dep → ℝ≥0) (α : NormalizedWeightCoordinates dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem weight_eq_coordinate_expression (hd : ∀ l, dep l ≤ n) (s t : FilteredNilpotentGenerators dep → ℝ≥0) :
    wt dep (n := n) s t = indexed_coordinate_pair_weight (fun α => generator_index hd α.1) (interpolated_weight s t) := by
  funext q
  simp [wt, indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, generator_index, interpolated_weight, Fin.ext_iff]

theorem generator_weight_estimate (hd : ∀ l, dep l ≤ n) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (β : FilteredNilpotentGenerators dep) (j : Fin n) :
    wt dep s t ((β, false), j) = exists_character_of_lie_compatibility (generator_index hd β) (s β) j := by
  simp [weight_eq_coordinate_expression hd, indexed_coordinate_pair_weight, interpolated_weight]

theorem generator_character_apply (hd : ∀ l, dep l ≤ n) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (β : FilteredNilpotentGenerators dep) (j : Fin n) :
    wt dep s t ((β, true), j) = exists_character_of_lie_compatibility (generator_index hd β) (t β) j := by
  simp [weight_eq_coordinate_expression hd, indexed_coordinate_pair_weight, interpolated_weight]

theorem ad_bracket_eigenvalue_add (s s' t t' : FilteredNilpotentGenerators dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem weight_smul_of_ne_zero (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem weight_eq_zero_iff_1 (hd : ∀ l, dep l ≤ n) {s t : FilteredNilpotentGenerators dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [generator_weight_estimate hd, exists_character_of_lie_compatibility] using congrFun h ((β, false), generator_index hd β)
  · simpa [generator_character_apply hd, exists_character_of_lie_compatibility] using congrFun h ((β, true), generator_index hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def generators_of_depth_one (ϖ : ι) (h1 : dep ϖ = 1) : FilteredNilpotentGenerators dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem depth_one_fiber_iff {ϖ : ι} (h1 : dep ϖ = 1) {β : FilteredNilpotentGenerators dep} : FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = ϖ ↔ β = generators_of_depth_one ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : FilteredNilpotentGenerators dep => b.1.1) e

theorem differential_height_of_entry_bound (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : FilteredNilpotentGenerators dep → ℝ≥0}
    (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (generators_of_depth_one ϖ h1, false) then exists_character_of_lie_compatibility (generator_index hd (generators_of_depth_one ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = generators_of_depth_one ϖ h1 <;> simp [generator_weight_estimate hd, hs, depth_one_fiber_iff h1, hβ, exists_character_of_lie_compatibility]
  · simp [wt]

end Weights

theorem projective_point_field_condition_mul {R : UltrafilterScale} {X : prime_residue_family} (h : R.locus_weight_bound X R.ultrafilter_scale_value) {u : prime_measure_index_1} (hu : R.finite_family_count_condition u)
    (h0 : R.hom_100 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.projective_point_field_condition (u • X) := fun ε hε => by
  refine FiniteMeasures.filtered_lift_smul h.rank_preserving_evaluation_bound _ ?_
  filter_upwards [Pri_101.FiniteSetMeasure_6.eventually_weighted_exp_le (Pri_101.FiniteSetMeasure_6.tendsto_log_height hu) (h0.trans_lt hε),
    UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) blo_104

end w_arith.G
