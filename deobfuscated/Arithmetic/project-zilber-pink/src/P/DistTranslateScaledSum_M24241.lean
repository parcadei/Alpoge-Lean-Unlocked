module

public import P.HomogeneousEliminationData_M89851

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (etale_chart_condition CommonFormallyEtaleHypersurfaceChart BoxCone linear_relation_space finite_point_modification_congr finite_modification_add_smul)
export _root_.Ari_102.PrimeLocalAnalysis (weighted_condition_finite_modification dist_finite_modification_le sum_pairing_le_modified_pairing inv_fun_apply_projective_lift exists_intermediate_field_with_indep_generators)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

private theorem inv_fun_apply_projective_lift (u : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators p : OnePoint (ZMod p) ↪ OnePoint (padic_matrix_set_transform p)) (exists_intermediate_field_with_indep_generators p u) = u :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective u

private theorem inv_fun_frame_representative (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v

section intermediate_field_polynomial_condition_10

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem weighted_condition_of_cone_elimination {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := by
  intro v wed_100
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_frame_representative]
  exact (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination hn).2 (hk u hu)

theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) : real_place_factor p C z s = real_place_factor p C z' s := by
  unfold real_place_factor
  exact finite_point_modification_congr _ _ _ _ _ fun v wed_100 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100; rw [inv_fun_apply_projective_lift]; exact h u hu

theorem dist_place_factor_le_sum : dist (real_place_factor p C z s) (real_place_factor p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold real_place_factor
  refine (dist_finite_modification_le _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_fun_apply_projective_lift]

theorem sum_pairing_le_place_factor (u : M.F) : ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  unfold real_place_factor
  refine le_of_eq_of_le ?_ (sum_pairing_le_modified_pairing _ _ _ _ u)
  simp only [Finset.sum_map, inv_fun_apply_projective_lift]

theorem homogeneous_elimination_real_place {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    MetricCone.HomogeneousEliminationData n n' (real_place_factor p C z s) := by
  unfold real_place_factor
  refine (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination hn).1 (weighted_condition_finite_modification _ _ _ _ hn fun v wed_100 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_apply_projective_lift]; exact (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination hn).2 (hk u hu)

theorem real_place_factor_translate {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) (c : ℝ≥0) :
    real_place_factor p C (fun v => z v ⊞₂ c • n) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold real_place_factor
  have := finite_modification_add_smul p _ (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) hn (fun v wed_100 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
    rw [inv_fun_apply_projective_lift]; exact (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end intermediate_field_polynomial_condition_10

structure LieFactorIsomorphism (n₀ n₀' n₁ n₁' : M.F) : Prop where
  binary_sum_eq_zero : n₀ ⊞₂ n₀' = 0
  sum_eq_zero_1 : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.HomogeneousEliminationData n₀ n₀' n₁

def FiniteScaleHypotheses (n₀ n₀' n₁ n₁' x : M.F) : Prop := MetricCone.HomogeneousEliminationData n₀ n₀' x ∧ MetricCone.HomogeneousEliminationData n₁ n₁' x

namespace LieFactorIsomorphism

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : LieFactorIsomorphism n₀ n₀' n₁ n₁')

include T

private theorem homogeneous_elimination_add_smul (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) (c : ℝ≥0) : MetricCone.HomogeneousEliminationData n₀ n₀' (x ⊞₂ c • n₁) :=
  HomogeneousEliminationData.box T.binary_sum_eq_zero hx (T.keep.smul c)

theorem finite_scale_add (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) : FiniteScaleHypotheses n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨HomogeneousEliminationData.box T.binary_sum_eq_zero hx.1 hy.1, HomogeneousEliminationData.box T.sum_eq_zero_1 hx.2 hy.2⟩

theorem real_factor_scale_bounds {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, FiniteScaleHypotheses n₀ n₀' n₁ n₁' (z v)) (s) : FiniteScaleHypotheses n₀ n₀' n₁ n₁' (real_place_factor p C z s) := by
  exact ⟨homogeneous_elimination_real_place C s T.binary_sum_eq_zero fun v wed_100 => (hz v wed_100).1, homogeneous_elimination_real_place C s T.sum_eq_zero_1 fun v wed_100 => (hz v wed_100).2⟩

theorem shift (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_metric_cone_box, binary_sum_comm (c • n₀), (HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) (hx.bilinear_rat_smul_left c) ((T.keep.smul c).bilinear_rat_smul_left c)).symm]

theorem indep_pair_reassoc (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (HomogeneousEliminationData.box T.binary_sum_eq_zero hx.1 hy.1), T.shift hy.1, HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c)
    (hy.2.bilinear_rat_smul_left c), HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) (hx.1.bilinear_rat_smul_left c)
    ((HomogeneousEliminationData.box T.binary_sum_eq_zero hy.1 (T.keep.smul c)).bilinear_rat_smul_left c)]

theorem dist_translate_scaled_sum (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 T.binary_sum_eq_zero c) ((HomogeneousEliminationData.box T.binary_sum_eq_zero hx.1 (T.keep.smul c)).bilinear_rat_smul_left c)
    ((HomogeneousEliminationData.box T.binary_sum_eq_zero hy.1 (T.keep.smul c)).bilinear_rat_smul_left c), HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c)
    (hy.2.bilinear_rat_smul_left c)]

theorem cone_sum_compatibility (hx : FiniteScaleHypotheses n₀ n₀' n₁ n₁' x) (hy : FiniteScaleHypotheses n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (HomogeneousEliminationData.box T.binary_sum_eq_zero hx.1 hy.1), binary_sum_comm (c • n₀) x, binary_sum_comm (c • n₁) y, binary_sum_comm (x ⊞₂ c • n₀),
    ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.binary_sum_eq_zero c) ((HomogeneousEliminationData.box T.binary_sum_eq_zero hy.1 (T.keep.smul c)).bilinear_rat_smul_left c) (hx.1.bilinear_rat_smul_left c),
    binary_sum_comm (y ⊞₂ c • n₁) x, ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 T.sum_eq_zero_1 c) (hx.2.bilinear_rat_smul_left c) (hy.2.bilinear_rat_smul_left c)]

theorem shadow_frame_of_admissible_sequence (hx : MetricCone.HomogeneousEliminationData n₀ n₀' x) : matrix_family_bilinear_form x (n₀ ⊞₂ n₁) = matrix_family_bilinear_form x n₀ + matrix_family_bilinear_form x n₁ := by
  rw [binary_sum_comm, HomogeneousEliminationData.pairing_box_add_of_opposite T.binary_sum_eq_zero T.keep hx, add_comm]

theorem real_place_factor_translate_2 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, FiniteScaleHypotheses n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    real_place_factor p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [real_place_factor_congr_1 (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v wed_100 => T.shift (hz v wed_100).1 c]
  have h1 := real_place_factor_translate (z := fun v => z v ⊞₂ c • n₁) C s T.binary_sum_eq_zero
    (fun v wed_100 => HomogeneousEliminationData.box T.binary_sum_eq_zero (hz v wed_100).1 (T.keep.smul c)) c
  have h2 := real_place_factor_translate (z := z) C s T.sum_eq_zero_1 (fun v wed_100 => (hz v wed_100).2) c
  rw [h1, h2, ← T.shift (T.real_factor_scale_bounds hz s).1]

end LieFactorIsomorphism

theorem real_place_form_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, matrix_family_bilinear_form (z v) n = 0 ∧ matrix_family_bilinear_form (z v) n' = 0) (s) : matrix_family_bilinear_form (real_place_factor p C z s) n = 0 := by
  have h1 := sum_pairing_le_place_factor C s n (z := z)
  have h2 := sum_pairing_le_place_factor C s n' (z := z)
  rw [Finset.sum_eq_zero fun v wed_100 => (h v wed_100).1] at h1
  rw [Finset.sum_eq_zero fun v wed_100 => (h v wed_100).2] at h2
  have h3 := homogeneous_elimination_real_place C s hn fun v wed_100 => (by simp [MetricCone.HomogeneousEliminationData, (h v wed_100).1, (h v wed_100).2] : MetricCone.HomogeneousEliminationData n n' (z v))
  unfold MetricCone.HomogeneousEliminationData at h3; linarith

theorem measurable_bounded_zero : measurable_bounded_on_fundamental_interval p 0 := by
  exact measurable_bounded_on_fundamental_interval.const 0

theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem exists_dual_pair {d d' : finite_coordinate_space p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → CommonFormallyEtaleHypersurfaceChart p, (∀ α, etale_chart_condition p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have wed_100 : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, wed_100]⟩
  · simpa [hπ, wed_100] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section NormalizedActionData

variable (B : NormalizedActionData p M) {d d' : finite_coordinate_space p} {a b a' b' : ℝ → ℝ≥0}

theorem map_eq_zero_of_condition (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.map_smul_of_ne_zero measurable_bounded_zero 0 hd

private theorem indicator_transform_range (hd : d ≠ 0) : BoxCone {x | ∃ a, measurable_bounded_on_fundamental_interval p a ∧ B.F a d = x} := by
  refine ⟨⟨0, measurable_bounded_zero, map_eq_zero_of_condition B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.map_smul_of_ne_zero ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.configuration_add_eq_union ha hb hd⟩

theorem dist_sq_eq_integral_sub_sq (ha : measurable_bounded_on_fundamental_interval p a) (ha' : measurable_bounded_on_fundamental_interval p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p g → measurable_bounded_on_fundamental_interval p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => int_101 B.measure_compl_ico_eq_zero hg hg'
  rw [MetricCone.dist_sq_eq_symm_integral, ← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul ha ha hd, B.bilinear_form_eq_integral_mul ha' ha' hd, B.bilinear_form_eq_integral_mul ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem dist_direct_sum_sq (hd : LinearIndependent (ZMod p) ![d, d']) (ha : measurable_bounded_on_fundamental_interval p a) (hb : measurable_bounded_on_fundamental_interval p b)
    (ha' : measurable_bounded_on_fundamental_interval p a') (hb' : measurable_bounded_on_fundamental_interval p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h_loc_19202⟩ := exists_dual_pair hd
  obtain ⟨K, hK, hm, -⟩ := B.exists_pairing_cone_of_dual_family ![d, d'] φ hφ h_loc_19202
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → matrix_family_bilinear_form (x ⊞₂ y) z = matrix_family_bilinear_form x z + matrix_family_bilinear_form y z := @fun x y z hx hy hz => by
    rw [matrix_family_pairing_comm, hK.add _ hx _ hy _ hz, matrix_family_pairing_comm z x, matrix_family_pairing_comm z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have spe_100 := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at spe_100
  simp only [MetricCone.dist_sq_eq_symm_integral, ← MetricCone.pairing_self_eq_norm_sq]
  rw [e1, e2, spe_100]
  linarith [B.bilinear_eq_zero_of_linear_independent ha hb hd, B.bilinear_eq_zero_of_linear_independent ha hb' hd, B.bilinear_eq_zero_of_linear_independent ha' hb hd, B.bilinear_eq_zero_of_linear_independent ha' hb' hd, matrix_family_pairing_comm (B.F b d') (B.F a d),
    matrix_family_pairing_comm (B.F b' d') (B.F a' d), matrix_family_pairing_comm (B.F b d') (B.F a' d), matrix_family_pairing_comm (B.F a' d) (B.F a d), matrix_family_pairing_comm (B.F b' d') (B.F b d')]

end NormalizedActionData

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
