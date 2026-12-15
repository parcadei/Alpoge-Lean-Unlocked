module

public import P.HomogeneousEliminationData_M68397

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

section intermediate_field_polynomial_condition_10
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem inv_fun_frame_representative (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v
theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) : real_place_factor p C z s = real_place_factor p C z' s :=
  finite_point_modification_congr p _ _ _ _ fun v wed_100 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    rw [inv_fun_frame_representative, h w hw]
theorem dist_place_factor_le_sum : dist (real_place_factor p C z s) (real_place_factor p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (dist_finite_modification_le p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_fun_frame_representative]
theorem sum_pairing_le_place_factor (u : M.F) : ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  refine (sum_pairing_le_modified_pairing p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, inv_fun_frame_representative]
private theorem weighted_condition_of_cone_elimination {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := fun v wed_100 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_frame_representative]
  exact (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk w hw)
theorem homogeneous_elimination_real_place {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    MetricCone.HomogeneousEliminationData n n' (real_place_factor p C z s) :=
  (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).1 (weighted_condition_finite_modification p _ _ _ hn (weighted_condition_of_cone_elimination C hn hk))
theorem real_place_factor_translate {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) (c : ℝ≥0) :
    real_place_factor p C (fun v => z v ⊞₂ c • n) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (finite_modification_add_smul p _ _ _ hn (weighted_condition_of_cone_elimination C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end intermediate_field_polynomial_condition_10

structure LieFactorIsomorphism (n₀ n₀' n₁ n₁' : M.F) : Prop where
  binary_sum_eq_zero : n₀ ⊞₂ n₀' = 0
  sum_eq_zero_1 : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.HomogeneousEliminationData n₀ n₀' n₁
def FiniteScaleHypotheses (n₀ n₀' n₁ n₁' x : M.F) : Prop := MetricCone.HomogeneousEliminationData n₀ n₀' x ∧ MetricCone.HomogeneousEliminationData n₁ n₁' x

namespace LieFactorIsomorphism
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : LieFactorIsomorphism n₀ n₀' n₁ n₁')
include T
theorem finite_scale_add (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) : FiniteScaleHypotheses n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.binary_sum_eq_zero hx.1 hy.1, .box T.sum_eq_zero_1 hx.2 hy.2⟩
theorem real_factor_scale_bounds {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, FiniteScaleHypotheses n₀ n₀' n₁ n₁' (z v)) (s) : FiniteScaleHypotheses n₀ n₀' n₁ n₁' (real_place_factor p C z s) :=
  ⟨homogeneous_elimination_real_place C s T.binary_sum_eq_zero fun v wed_100 => (hz v wed_100).1, homogeneous_elimination_real_place C s T.sum_eq_zero_1 fun v wed_100 => (hz v wed_100).2⟩
private theorem homogeneous_elimination_add_smul (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) (c : ℝ≥0) : MetricCone.HomogeneousEliminationData n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.binary_sum_eq_zero hx (T.keep.smul c)
theorem shift (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_metric_cone_box, binary_sum_comm (c • n₀), HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) (hx.bilinear_rat_smul_left c) ((T.keep.smul c).bilinear_rat_smul_left c)]
theorem indep_pair_reassoc (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.finite_scale_add hx hy).1, T.shift hy.1, HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c) (hy.2.bilinear_rat_smul_left c),
    HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) (hx.1.bilinear_rat_smul_left c) ((T.homogeneous_elimination_add_smul hy.1 c).bilinear_rat_smul_left c)]
theorem dist_translate_scaled_sum (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 T.binary_sum_eq_zero c) ((T.homogeneous_elimination_add_smul hx.1 c).bilinear_rat_smul_left c) ((T.homogeneous_elimination_add_smul hy.1 c).bilinear_rat_smul_left c),
    HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c) (hy.2.bilinear_rat_smul_left c)]
theorem cone_sum_compatibility (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.finite_scale_add hx hy).1, HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c) (hy.2.bilinear_rat_smul_left c),
    binary_sum_comm x (y ⊞₂ c • n₁),
    HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) ((T.homogeneous_elimination_add_smul hy.1 c).bilinear_rat_smul_left c) (hx.1.bilinear_rat_smul_left c), binary_sum_comm (c • n₀) x,
    binary_sum_comm (c • n₁) y, binary_sum_comm]
theorem shadow_frame_of_admissible_sequence (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) : matrix_family_bilinear_form x (n₀ ⊞₂ n₁) = matrix_family_bilinear_form x n₀ + matrix_family_bilinear_form x n₁ := by
  rw [binary_sum_comm, HomogeneousEliminationData.pairing_box_add_of_opposite T.binary_sum_eq_zero T.keep hx, add_comm]
theorem real_place_factor_translate_2 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, FiniteScaleHypotheses n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    real_place_factor p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [real_place_factor_congr_1 C s fun v wed_100 => T.shift (hz v wed_100).1 c, real_place_factor_translate C s T.binary_sum_eq_zero fun v wed_100 => T.homogeneous_elimination_add_smul (hz v wed_100).1 c,
    real_place_factor_translate C s T.sum_eq_zero_1 fun v wed_100 => (hz v wed_100).2, T.shift (T.real_factor_scale_bounds hz s).1]
end LieFactorIsomorphism

theorem real_place_form_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, matrix_family_bilinear_form (z v) n = 0 ∧ matrix_family_bilinear_form (z v) n' = 0) (s) : matrix_family_bilinear_form (real_place_factor p C z s) n = 0 := by
  have a := sum_pairing_le_place_factor (z := z) C s n
  have b := sum_pairing_le_place_factor (z := z) C s n'
  rw [Finset.sum_eq_zero fun v wed_100 => (h v wed_100).1] at a
  rw [Finset.sum_eq_zero fun v wed_100 => (h v wed_100).2] at b
  linarith [bilinear_add_nonpos_of_sum_zero hn (real_place_factor p C z s)]

theorem measurable_bounded_zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨mea_102, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp mea_102).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section NormalizedActionData
variable (B : NormalizedActionData p M) {d d' : finite_coordinate_space p} {a b a' b' : ℝ → ℝ≥0}
theorem map_eq_zero_of_condition (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.map_smul_of_ne_zero measurable_bounded_zero 0 hd
theorem dist_sq_eq_integral_sub_sq (ha : measurable_bounded_on_fundamental_interval p a) (ha' : measurable_bounded_on_fundamental_interval p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : measurable_bounded_on_fundamental_interval p a) (hb : measurable_bounded_on_fundamental_interval p b) => int_101 B.measure_compl_ico_eq_zero ha hb
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul ha ha hd, B.bilinear_form_eq_integral_mul ha' ha' hd, B.bilinear_form_eq_integral_mul ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem indicator_transform_range (hd : d ≠ 0) : BoxCone {x | ∃ a, measurable_bounded_on_fundamental_interval p a ∧ B.F a d = x} where
  zero := ⟨0, measurable_bounded_zero, map_eq_zero_of_condition B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.map_smul_of_ne_zero ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.configuration_add_eq_union ha hb hd⟩
theorem dist_direct_sum_sq (hd : LinearIndependent (ZMod p) ![d, d']) (ha : measurable_bounded_on_fundamental_interval p a) (hb : measurable_bounded_on_fundamental_interval p b)
    (ha' : measurable_bounded_on_fundamental_interval p a') (hb' : measurable_bounded_on_fundamental_interval p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (dist_add_le_on_compact (indicator_transform_range B (hd.ne_zero 0)) (indicator_transform_range B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.bilinear_eq_zero_of_linear_independent ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end NormalizedActionData

end Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
