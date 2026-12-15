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

variable {p}

private theorem nonpos_of_arbitrarily_small_bounds {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem FiltrationFiberCondition.tensor_growth_of_eventual_estimates {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} (h : ∀ ε > 0, WeightedFiberEstimate p L Y ε) : FiltrationFiberCondition p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_of_arbitrarily_small_bounds fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (nonpos_of_arbitrarily_small_bounds fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem FiltrationFiberCondition.approx {L L' : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} {ε : ℝ} (h : FiltrationFiberCondition p L' Y)
    (mab_100 : ∀ s, dist (L' (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ ε) : WeightedFiberEstimate p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (exists_intermediate_field_with_indep_generators p t) ⊞₂ z) (a • L (exists_intermediate_field_with_indep_generators p t) ⊞₂ z) ≤ a * ε := by
    refine (MetricCone.dist_translate_scaled_sum _ z _ z).trans ?_
    rw [dist_self, add_zero, MetricCone.dist_smul_smul]
    gcongr
    exact mab_100 t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L' v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s))).trans
      (add_le_add ((dist_finite_modification_le p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v wed_100
      simpa [hw v wed_100] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |matrix_family_bilinear_form y (L' (exists_intermediate_field_with_indep_generators p t)) - matrix_family_bilinear_form y (L (exists_intermediate_field_with_indep_generators p t))| ≤ isi_100 y * ε :=
      (pairing_sub_profile_bound _ _ _).trans (mul_le_mul_of_nonneg_left (mab_100 t) (matrix_norm_nonneg y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem WeightedFiberEstimate.measure_preserving_map_bound {M' : Fin_101.{0} K} {φ : M.toint_102.Hom M'.toint_102}
    {hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A} {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)}
    {ε : ℝ} (h : WeightedFiberEstimate p (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (L v)) (Fin_101.map_mem_cone_of_maps_generators φ hφ '' Y) ε) : WeightedFiberEstimate p L Y ε := by
  have iso := Fin_101.isometry_cone_map φ hφ
  have hn y : isi_100 (Fin_101.map_mem_cone_of_maps_generators φ hφ y) = isi_100 y := by
    simpa [isi_100, Fin_101.cone_map_zero] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← Fin_101.map_cone_smul, ← Fin_101.map_binary_sum, measure_hom_of_singleton_bounds, iso.dist_eq] using
      h.fibre C (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) (fun v wed_100 => ⟨_, hy v wed_100, rfl⟩) ω w hw s
  · simpa only [Fin_101.pairing_map_map, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem FiltrationFiberCondition.mono {L : OnePoint K → BoundedLieFiltration M} {Y Y' : Set (BoundedLieFiltration M)} (h : FiltrationFiberCondition p L Y) (le : Y' ⊆ Y) : FiltrationFiberCondition p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v wed_100 => le (hy v wed_100), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem projective_weight_scaling (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    projective_weight_sum_2 C (fun v => p ^ j * ω v) = p ^ j * projective_weight_sum_2 C ω ∧
      (0 < projective_weight_sum_2 C ω → weighted_point_map C (fun v => p ^ j * ω v) = weighted_point_map C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := weighted_point_scale_invariant (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem FiltrationFiberCondition.filtration_fiber_inv_pow_smul {L : OnePoint K → BoundedLieFiltration M} {Y : Set (BoundedLieFiltration M)} (h : FiltrationFiberCondition p L Y) (j : ℕ) :
    FiltrationFiberCondition p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).bilinear_rat_smul_left c⟩
  obtain ⟨d, f⟩ := projective_weight_scaling (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v wed_100 => by rw [hw v wed_100, mul_comm]) s]
  rcases eq_zero_or_pos (projective_weight_sum_2 C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end Ari_102.PrimeLocalAnalysis.PrimeMass_1
