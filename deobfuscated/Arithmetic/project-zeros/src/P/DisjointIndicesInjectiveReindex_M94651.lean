module
public import P.DisjointAverageNormDistBounds_M28661
public import P.ProjMem_M64211
public import P.FinitePolynomialSystemEstimate_M15355

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteIndexData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

section WittPolynomialWitness_1

variable {X : Type} [MetricSpace X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem disjoint_indices_injective_reindex {I J : Finset prime_measure_index} (hIJ : Disjoint I J) {T : characteristic_locus → Γ}
    (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) {A : characteristic_locus → G} (hA : siegel_uniformization_1 A) (h_loc_16765 : DependsOn A (J : Set prime_measure_index))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : residue_coordinate_space} (h_arg_11528 : Renaming ς.1 (I ∪ J)) (h_arg_8137 : prime_power_lift_condition_reindex ς T = T)
    (h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : supported_on_variables I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, h_loc_6588, hg₁⟩ := IsometricOrbits.exists_disjoint_partial_renaming hT hg
  obtain ⟨e, I₂, hd, he⟩ := exists_disjoint_translate I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have h_loc_185 : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have h_loc_22854 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have h_mem_399 : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨h_loc_6588, h_loc_185⟩)
  have key := IsometricOrbits.isometric_weighted_index_estimate hIJ h_loc_185 h_loc_22854 hT h_loc_16765 hι h_arg_11528 h_loc_19272 hu hδ (hg₁.conj h_loc_6588 he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, h_mem_399]
    have h := dist_smul e (g • u) u
    rwa [h_mem_399] at h
  rw [← e1]
  exact key

theorem disjoint_coordinate_uniformity {I J : Finset prime_measure_index} (hIJ : Disjoint I J) {T : characteristic_locus → Γ}
    (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) {A : characteristic_locus → G} (hA : siegel_uniformization_1 A) (h_loc_16765 : DependsOn A (J : Set prime_measure_index))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : residue_coordinate_space} (h_arg_11528 : Renaming ς.1 (I ∪ J)) (h_arg_8137 : prime_power_lift_condition_reindex ς T = T)
    (h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : supported_on_variables I u) (h : ς • u = u) : bou_100 T u := by
  intro g hg
  have h0 := disjoint_indices_injective_reindex hIJ hT hA h_loc_16765 hι h_arg_11528 h_arg_8137 h_loc_19272 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end WittPolynomialWitness_1

section SquareCornerBounds

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem disjoint_index_independence {I J : Finset prime_measure_index} (hIJ : Disjoint I J) {T : characteristic_locus → Γ}
    (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) {A : characteristic_locus → G} (hA : siegel_uniformization_1 A) (h_loc_16765 : DependsOn A (J : Set prime_measure_index))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : residue_coordinate_space} (h_arg_11528 : Renaming ς.1 (I ∪ J)) (h_arg_8137 : prime_power_lift_condition_reindex ς T = T)
    (h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : supported_on_variables I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (filtration_level_condition_bounded_filtration_map T u) ≤ 4 * δ := by
  let S : Subgroup residue_coordinate_space :=
    { carrier := {g | prime_power_lift_condition_reindex g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [prime_power_lift_condition_reindex, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : residue_coordinate_space)⟩
  obtain ⟨p, hp, hpu⟩ := Had_100.exists_invariant_representative (G := S) u (4 * δ) fun g =>
    disjoint_indices_injective_reindex hIJ hT hA h_loc_16765 hι h_arg_11528 h_arg_8137 h_loc_19272 hu hδ g.2
  have h_loc_21698 : p ∈ {y : X | bou_100 T y} := fun g hg => hp ⟨g, hg⟩
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := X) T
  calc dist u (filtration_level_condition_bounded_filtration_map T u) ≤ dist u p := Had_100.dist_proj_le (hc.1.clo_100 hc.2) u h_loc_21698
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end SquareCornerBounds

end ExtendedRiemannHypothesis_1.FiniteIndexData
