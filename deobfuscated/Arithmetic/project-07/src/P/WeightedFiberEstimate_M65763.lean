module

public import P.CompatibleProjectiveFiltrations_M90152

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMass_1
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure FiltrationFiberCondition (L : OnePoint K → BoundedLieFiltration M) (Y : Set (BoundedLieFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → BoundedLieFiltration M), (∀ v ∈ C, y (exists_intermediate_field_with_indep_generators p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) → ∀ s,
      finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
        projective_weight_sum_2 C ω • L (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → HomogeneousEliminationData (L (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s')) y

structure WeightedFiberEstimate (L : OnePoint K → BoundedLieFiltration M) (Y : Set (BoundedLieFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → BoundedLieFiltration M), (∀ v ∈ C, y (exists_intermediate_field_with_indep_generators p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) → ∀ s,
      dist (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s))
        (projective_weight_sum_2 C ω • L (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + projective_weight_sum_2 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |matrix_family_bilinear_form y (L (exists_intermediate_field_with_indep_generators p s)) + matrix_family_bilinear_form y (L (exists_intermediate_field_with_indep_generators p s'))| ≤ 2 * isi_100 y * ε

private theorem nonpos_of_arbitrarily_small_bounds {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem FiltrationFiberCondition.tensor_growth_of_eventual_estimates {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} (h : ∀ ε > 0, WeightedFiberEstimate p L Y ε) : FiltrationFiberCondition p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_of_arbitrarily_small_bounds fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (nonpos_of_arbitrarily_small_bounds fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem FiltrationFiberCondition.approx {L L' : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} {ε : ℝ} (h : FiltrationFiberCondition p L' Y)
    (mab_100 : ∀ s, dist (L' (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ ε) : WeightedFiberEstimate p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (exists_intermediate_field_with_indep_generators p v) ⊞₂ z) (a • L (exists_intermediate_field_with_indep_generators p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, add_zero, MetricCone.dist_smul_smul]; gcongr; exact mab_100 v)
    have exists_eval_growth_lipschitz := dist_finite_modification_le p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at exists_eval_growth_lipschitz
    refine (dist_triangle_left _ _ _).trans (add_le_add (exists_eval_growth_lipschitz.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v wed_100 => hw v wed_100 ▸ box _ _ _
  par y hy s s' ne := by
    have exists_eval_growth_lipschitz : ∀ v, |matrix_family_bilinear_form y (L' (exists_intermediate_field_with_indep_generators p v)) - matrix_family_bilinear_form y (L (exists_intermediate_field_with_indep_generators p v))| ≤ isi_100 y * ε := fun v =>
      (pairing_sub_profile_bound _ _ _).trans (mul_le_mul_of_nonneg_left (mab_100 v) (matrix_norm_nonneg y))
    have zero : matrix_family_bilinear_form y (L' (exists_intermediate_field_with_indep_generators p s)) + matrix_family_bilinear_form y (L' (exists_intermediate_field_with_indep_generators p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (exists_eval_growth_lipschitz s), abs_le.1 (exists_eval_growth_lipschitz s')]

theorem WeightedFiberEstimate.measure_preserving_map_bound {M' : Fin_101.{0} K} {φ : M.toint_102.Hom M'.toint_102}
    {hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A} {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)}
    {ε : ℝ} (h : WeightedFiberEstimate p (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (L v)) (Fin_101.map_mem_cone_of_maps_generators φ hφ '' Y) ε) : WeightedFiberEstimate p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (Fin_101.isometry_cone_map φ hφ).dist_eq]
    simp only [← measure_hom_of_singleton_bounds, Fin_101.map_binary_sum, Fin_101.map_cone_smul]
    exact h.fibre C _ (fun v wed_100 => ⟨_, hy v wed_100, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [Fin_101.pairing_map_map, Fin_101.pairing_map_map, isi_100, ← Fin_101.cone_map_zero φ hφ, (Fin_101.isometry_cone_map φ hφ).dist_eq] at this

theorem FiltrationFiberCondition.mono {L : OnePoint K → BoundedLieFiltration M} {Y Y' : Set (BoundedLieFiltration M)} (h : FiltrationFiberCondition p L Y) (le : Y' ⊆ Y) : FiltrationFiberCondition p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v wed_100 => le (hy v wed_100), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem projective_weight_scaling (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    projective_weight_sum_2 C (fun v => p ^ j * ω v) = p ^ j * projective_weight_sum_2 C ω ∧
      (0 < projective_weight_sum_2 C ω → weighted_point_map C (fun v => p ^ j * ω v) = weighted_point_map C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨field_tower_derivation_property_of_uniformity, line⟩ := weighted_point_scale_invariant C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [field_tower_derivation_property_of_uniformity, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem FiltrationFiberCondition.filtration_fiber_inv_pow_smul {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} (h : FiltrationFiberCondition p L Y) (j : ℕ) :
    FiltrationFiberCondition p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨field_tower_derivation_property_of_uniformity, line⟩ := projective_weight_scaling C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at field_tower_derivation_property_of_uniformity line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v wed_100 => by rw [hw v wed_100]) s, field_tower_derivation_property_of_uniformity, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (projective_weight_sum_2 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).bilinear_rat_smul_left _
end Ari_102.PrimeLocalAnalysis.PrimeMass_1
