import P.HasPointCoordinates_M99558

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale)

namespace FiniteEnumeration_10
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem periodic_relation_of_coefficients {l : ι} (hl : 0 < dep l) : ∃ β : FilteredNilpotentGenerators dep, FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem single_one_ne_zero (β : FilteredNilpotentGenerators dep) : (Pi.single β 1 : FilteredNilpotentGenerators dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem generator_evaluation_ne_zero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : FilteredNilpotentGenerators dep => ω (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := periodic_relation_of_coefficients (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem nilpotent_generators_list_ne_nil [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := periodic_relation_of_coefficients (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem bounded_adjoint_lattice_zero {R : UltrafilterScale} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : BoundedAdjointLattice R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → prime_measure_index_1) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.hom_100 (fun _ => (0 : ℝ)) = 0 := by
    simp only [UltrafilterScale.hom_100, UltrafilterScale.uniform_bound_of_projective_generators, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : RationalUltrascale) {R : UltrafilterScale} {τ : ι → ℝ≥0}

theorem positive_depth_lattice_bound [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : BoundedAdjointLattice R τ 0) :
    (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).box_parametrization_principle fun a => BoundedAdjointLattice R τ a.y ∧ a.AlgebraicCoordinateData := by
  have eva_108 := nilpotent_generators_list_ne_nil (dep := dep) hd
  unfold RationalUltrascale.M
  split
  · rename_i h
    exact absurd h eva_108
  · rename_i β l h
    refine (BoundedLatticePairs.box_parametrization_cons_iff _ _ _).2 ⟨⟨⟨h0, Or.inl (single_one_ne_zero _)⟩, h0, Or.inr (single_one_ne_zero _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (single_one_ne_zero β')⟩, h0, Or.inr (single_one_ne_zero β')⟩

theorem polynomial_atlas_of_bounded_adjoint [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : BoundedAdjointLattice R τ 0) :
    (RationalUltrascale.Pol_101 dep s (V := ι → prime_measure_index_1)).box_parametrization_principle fun a => BoundedAdjointLattice R τ a.y ∧ a.AlgebraicCoordinateData := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨positive_depth_lattice_bound s hd h0, (BoundedLatticePairs.box_principle_fold _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact generator_evaluation_ne_zero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (single_one_ne_zero β)⟩

theorem box_parametrization_independent [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : BoundedAdjointLattice R τ 0) {V : Type} {Y : V → ι → prime_measure_index_1}
    (hY : ∀ v, BoundedAdjointLattice R τ (Y v)) {k : ℕ} {a : SevenIndexConstraint ι V} (ha : a.AffineRelationSystem k) :
    (RationalUltrascale.S dep s (map_weierstrass_point Y a)).box_parametrization_principle fun a => BoundedAdjointLattice R τ a.y ∧ a.AlgebraicCoordinateData := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨positive_depth_lattice_bound s hd h0, hY z, Or.inl ?_⟩, polynomial_atlas_of_bounded_adjoint s hd h0⟩
    exact generator_evaluation_ne_zero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨positive_depth_lattice_bound s hd h0, h0, Or.inr ?_⟩, polynomial_atlas_of_bounded_adjoint s hd h0⟩
    exact generator_evaluation_ne_zero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : RationalUltrascale) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem ultrascale_map_of_zero_preserving : (RationalUltrascale.M dep s (V := V)).map (WeightedResidueData.map f) = RationalUltrascale.M dep s := by
  unfold RationalUltrascale.M
  generalize (Finset.univ : Finset (FilteredNilpotentGenerators dep)).toList = L
  cases L with
  | nil => simp only [BoundedLatticePairs.map, BoundedLatticePairs.bind_atom, WeightedResidueData.map, hf]
  | cons β l =>
    simp only [BoundedLatticePairs.map, BoundedLatticePairs.bind_combine_lattice_pairs, List.map_map, Function.comp_def, BoundedLatticePairs.homogeneous_action_inf, BoundedLatticePairs.bind_atom, WeightedResidueData.map,
      RationalUltrascale.generator_lattice_pairs, RationalUltrascale.compact_chart_density_gluing, hf]
    rfl

theorem atlas_map_of_zero : (RationalUltrascale.Pol_101 dep s (V := V)).map (WeightedResidueData.map f) = RationalUltrascale.Pol_101 dep s := by
  have hM := ultrascale_map_of_zero_preserving (dep := dep) s f hf
  simp only [BoundedLatticePairs.map] at hM
  simp only [RationalUltrascale.Pol_101, BoundedLatticePairs.map, BoundedLatticePairs.homogeneous_action_inf, hM]
  simp only [BoundedLatticePairs.bind_bihomogeneous_fold, List.map_map, Function.comp_def, BoundedLatticePairs.bind_atom, WeightedResidueData.map, RationalUltrascale.compact_chart_density_gluing, RationalUltrascale.mat_100, hf]

theorem map_weighted_residue_data (b : SevenIndexConstraint ι V) : (RationalUltrascale.S dep s b).map (WeightedResidueData.map f) = RationalUltrascale.S dep s (map_weierstrass_point f b) := by
  have hM := ultrascale_map_of_zero_preserving (dep := dep) s f hf
  have hO := atlas_map_of_zero (dep := dep) s f hf
  simp only [BoundedLatticePairs.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [RationalUltrascale.S, map_weierstrass_point, BoundedLatticePairs.map, BoundedLatticePairs.bind_bihomogeneous_sup, BoundedLatticePairs.homogeneous_action_inf, hM, hO]
    rfl
  | c ω γ =>
    simp only [RationalUltrascale.S, map_weierstrass_point, BoundedLatticePairs.map, BoundedLatticePairs.bind_bihomogeneous_sup, BoundedLatticePairs.homogeneous_action_inf, hM, hO]
    simp only [BoundedLatticePairs.bind_atom, WeightedResidueData.map, RationalUltrascale.mat_100, hf]

end Map

theorem residue_map_homogeneous_bind (s : RationalUltrascale) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : BoundedLatticePairs (SevenIndexConstraint ι U)) :
    (x.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point Y a)).map (WeightedResidueData.map f) =
      x.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point (fun v => f (Y v)) a) := by
  rw [BoundedLatticePairs.map, BoundedLatticePairs.homogeneous_bind_assoc]
  refine congrArg (BoundedLatticePairs.is_homogeneous_bind_bihomogeneous · x) (funext fun a => ?_)
  have e : map_weierstrass_point (fun v => f (Y v)) a = map_weierstrass_point f (map_weierstrass_point Y a) := by cases a <;> rfl
  rw [e, ← map_weighted_residue_data s f hf]
  rfl

theorem residue_mul_eq_zero_of_gap_relations (i m : ℕ) : residue_coordinates_1 i m (0 : ι → prime_measure_index_1) = 0 := by
  funext l
  simp [residue_coordinates_1]

theorem bounded_lattice_pair_condition_1 {X : determinant_product_equations} {R : UltrafilterScale} {τ : ι → ℝ≥0} (W : WeightedResidueLattice dep X R τ) (s : RationalUltrascale) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : BoundedAdjointLattice R τ 0) {V : Type} {Y : V → ι → prime_measure_index_1} (hY : ∀ v, BoundedAdjointLattice R τ (Y v)) {k : ℕ}
    {q : BoundedLatticePairs (SevenIndexConstraint ι V) × BoundedLatticePairs (SevenIndexConstraint ι V)} (hq : q.1.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) ∧ q.2.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.prime_scale_filter, |Con_101.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      Con_101.rel (residue_weighted_subobject s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (residue_weighted_subobject s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have h_loc_10644 := W.red (q.1.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point Y a)) (q.2.is_homogeneous_bind_bihomogeneous fun a => RationalUltrascale.S dep s (map_weierstrass_point Y a))
    (hq.1.is_homogeneous_bind_bihomogeneous fun _ ha => box_parametrization_independent s hd h0 hY ha) (hq.2.is_homogeneous_bind_bihomogeneous fun _ ha => box_parametrization_independent s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 h_loc_10644 δ hδ] with p hp
  rw [residue_map_homogeneous_bind s _ (residue_mul_eq_zero_of_gap_relations _ _), residue_map_homogeneous_bind s _ (residue_mul_eq_zero_of_gap_relations _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end FiniteEnumeration_10

open FiniteEnumeration_10 in
theorem determinant_product_congruence (X : determinant_product_equations) : determinant_product_lift_condition X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η eva_108 h_linIndep_45 hτ hY h_arg_3257 hη
  have hd : ∀ l, 0 < dep l := fun l => (h_linIndep_45 l).1
  have h0 : BoundedAdjointLattice R τ 0 := bounded_adjoint_lattice_zero hτ
  obtain ⟨s, v₀, σ₀, hv₀, h_arg_10075⟩ := hD dep R.n k 𝒲 (η / 2) eva_108 h_linIndep_45 h_arg_3257 (half_pos hη)
  refine ⟨s, ?_⟩
  have h_loc_10644 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    bounded_lattice_pair_condition_1 W s hd h0 hY (h_arg_3257 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [h_loc_10644, W.ex, W.exi_138.eventually_ge_atTop σ₀, W.small 1] with p hp hex h_loc_15676 h_loc_18716
  obtain ⟨hℓ, h_loc_8553⟩ := h_arg_10075 p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 h_loc_15676
    (by simpa using h_loc_18716)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (h_loc_8553 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
