module

public import P.SiegelValueLeOfPolynomialMap_M19597
public import P.PairedIntegralsEqDiagonal_M44720

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MeasureWeights
open MetricCone Had_100
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem pairing_sub_tendsto_zero {M : Fin_101.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, isi_100 (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => matrix_family_bilinear_form (y n) (u n) - matrix_family_bilinear_form (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := pairing_mixed_sub_le (y n) 0 (u n) v
  have h₂ := pairing_mixed_sub_le (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [bilinear_form_zero_left, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section scale_radius_condition_1
variable {M : Fin_101.{0} K} {b b' : M.F} {c : ℕ → weighted_atlas_transform.CoreHypotheses M}
  (hc : ∀ n, CellTailIdentities b b' (n + 1) (c n))
include hc
theorem tendsto_dist_normalized_zero :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have scaled_span_pow_mul_mem := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.paired_integrals_eq_diagonal)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((Mri_100.tendsto_filtration_approx b).comp scaled_span_pow_mul_mem))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le_of_approx_minimizers n.succ_ne_zero) lim
theorem tendsto_neg_bilinear_form (h : Mri_100.compatible_ring_filtrations b b') (x : M.F) :
    Tendsto (fun n => matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b) atTop (𝓝 (matrix_family_bilinear_form x b)) ∧
      Tendsto (fun n => matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b') atTop (𝓝 (-matrix_family_bilinear_form x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_dist_normalized_zero hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_dist_normalized_zero hc).congr fun n => ((hc n).dist_le' h).symm)
  have norm_sq_mul_pow_le_sum_of_squares n : isi_100 ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) ≤ isi_100 x := ((c n).siegel_value_le_of_polynomial_map.integral_test_invariant_2 x).le
  have sum n := ((c n).adj_100.filtration_split_iff _).1 (section_weighted_matrix_condition (c n) x)
  have mab_100 := (pairing_sub_tendsto_zero (y := fun _ => x) (fun _ => le_rfl) hw).add_const (matrix_family_bilinear_form x b)
  simp only [sub_add_cancel, zero_add] at mab_100
  have l₁ := mab_100.sub (pairing_sub_tendsto_zero norm_sq_mul_pow_le_sum_of_squares hw)
  have l₂ := mab_100.neg.sub (pairing_sub_tendsto_zero norm_sq_mul_pow_le_sum_of_squares hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [matrix_family_bilinear_form_smul_right, eq_neg_of_add_eq_zero_right (sum n), (c n).bilinear_form_preserved] <;> ring
theorem compatible_pair_limit (h : Mri_100.compatible_ring_filtrations b b') {N : Fin_101.{0} K} {g : Fin_101.MeasurePreservingSubmoduleMap M N} {V' : N.F}
    (hg : Fin_101.CompatibleMeasureSubspaces g b V') (n : ℕ) (x y : M.F) :
    dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) := by
  have adj_100 := adjoint_pair_comparison g h (by rw [matrix_family_pairing_comm, hg.independent_sum_matrix_estimate, matrix_family_pairing_comm])
  have sta_101 z : g.adjoint_sub_eq_smul_imaginary_unit ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit z) = g.adjoint_sub_eq_smul_imaginary_unit z := (hc n).adjoint_pair_identity n.succ_ne_zero g adj_100
    (hg.independent_sum_matrix_estimate z).le (eq_of_compatible_weighted_pair_1 hg.adj_100 adj_100 (hg.the_104 b') ▸ hg.the_104 z)
  simpa [sta_101] using g.action_map_lipschitz.dist_le_mul ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)

end scale_radius_condition_1

theorem weighted_matrix_compatibility {M N P : Fin_101.{0} K} {g : Fin_101.MeasurePreservingSubmoduleMap M N} {D : Fin_101.MeasurePreservingSubmoduleMap M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : Fin_101.CompatibleMeasureSubspaces g V V') (adj_100 : Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit V) W)
    (the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition (D.adjoint_sub_eq_smul_imaginary_unit V) W (D.adjoint_sub_eq_smul_imaginary_unit x)) (independent_sum_matrix_estimate : ∀ x, matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form x V)
    (le : ∀ x y, dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit y)) :
    Fin_101.CompatibleMeasureSubspaces D V W := by
  have shift (t : ℝ≥0) z : D.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ t • V) = D.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ t • D.adjoint_sub_eq_smul_imaginary_unit V := by
    rw [D.shadow_map_add_pair, D.action_smul]
    rw [D.action_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, independent_sum_matrix_estimate]
  have ge x y : dist (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) := by
    refine hg.dist_eq_inf_common_translates x y ▸ le_ciInf fun t => ?_
    rw [← (adj_100.smul t).dist_translate_scaled_sum (adj_100.weighted_matrix_condition_smul_1 (the_104 x) t) (adj_100.weighted_matrix_condition_smul_1 (the_104 y) t),
      ← shift, ← shift]
    simpa using D.action_map_lipschitz.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨adj_100, the_104, independent_sum_matrix_estimate, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem exists_equivariant_scale_extension (S : ScaleStepHypotheses K G) (b b' : S.src.M.F) (h : Mri_100.compatible_ring_filtrations (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b'))
    (hb : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b = b) (hb' : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ (T : ScaleStepHypotheses K G) (E : Ext S T) (c : EquivariantSubobjectMap S.src.a T.src.a),
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap b (E.i.adjoint_sub_eq_smul_imaginary_unit b') ∧ (∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ x, matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit x) (S.d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b → Mri_100.weighted_witt_matrix_condition (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b') (S.d.adjoint_sub_eq_smul_imaginary_unit x) →
        T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x) := by
  have pri_108 := compatible_of_image S.d.toMeasurePreservingSubmoduleMap h
  choose c hc using fun n : ℕ => exists_cell_tail_identities pri_108 n.succ_ne_zero
  have eventually_ge_hyperfilter := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.paired_integrals_eq_diagonal = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, h_loc_2669⟩ := E.U.exists_ultraproduct_submodule_map one Set.univ univ_mem fun n _ => (c n).siegel_value_le_of_polynomial_map
  have lim x := h_loc_2669 x _ fun _ _ => rfl
  have local_derivation_defect_le x (hx : Mri_100.weighted_witt_matrix_condition b b' x) : D.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x := by
    rw [(lim x).2, E.embedding_eq_constant_limit_1]
    exact congrArg _ (funext fun n => comparison_map_fixes_point (c n) ((hc n).the_104 x hx))
  have h_loc_6191 := local_derivation_defect_le b pri_108.weighted_matrix_condition_self
  have sesquilinear_form_smul x : matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit b) = matrix_family_bilinear_form x b ∧ matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit b') = -matrix_family_bilinear_form x b := by
    have l := tendsto_neg_bilinear_form hc pri_108 x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left eventually_ge_hyperfilter),
      tendsto_nhds_unique ?_ (l.2.mono_left eventually_ge_hyperfilter)⟩ <;>
      rw [(lim x).2, E.embedding_eq_constant_limit_1] <;> exact E.U.tendsto_bilinear_form_1 one (lim x).1 (ultrafilter_bounded.const _)
  obtain ⟨N, g, V', hg⟩ := Fin_101.exists_compatible_measure_subspaces S.src.M b
  have adj_100 : Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit b) (E.i.adjoint_sub_eq_smul_imaginary_unit b') := h_loc_6191 ▸ (compatible_pair_map_iff _ _).2 pri_108
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    weighted_matrix_compatibility hg adj_100 (fun x => (adj_100.filtration_split_iff _).2 ?_) (fun x => h_loc_6191 ▸ (sesquilinear_form_smul x).1)
      (fun x y => ?_), local_derivation_defect_le, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).nor_100 pri_108 _ g (hb g) (hb' g)
    exact action_commutes_with_coordinates _ _ g fix.1 fix.2 ι A
  · rw [h_loc_6191, (sesquilinear_form_smul x).1, (sesquilinear_form_smul x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.tendsto_dist_lift one (lim x).1 (lim y).1)
      (.of_forall fun n => compatible_pair_limit hc pri_108 hg n x y)
  · show T.d.adjoint_sub_eq_smul_imaginary_unit (D.adjoint_sub_eq_smul_imaginary_unit x) = _
    rw [(lim x).2, E.map_ultralimit (lim x).1, E.embedding_eq_constant_ultralimit]
    exact congrArg _ (funext fun n => (hc n).adjoint_pair_identity n.succ_ne_zero S.d.toMeasurePreservingSubmoduleMap h hip hk)
theorem exists_invariant_compatible_subspace (O : ProbabilityAction K G) (V : O.M.F) (hV : ∀ g, O.a.adjoint_sub_eq_smul_imaginary_unit g V = V) :
    ∃ (O' : ProbabilityAction K G) (c : EquivariantSubobjectMap O.a O'.a) (V' : O'.M.F),
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap V V' ∧ ∀ g, O'.a.adjoint_sub_eq_smul_imaginary_unit g V' = V' := by
  obtain ⟨N, d, V', a', transfer_invariant_valuation_predicate, modular_action_equivariance, fix, -⟩ := Fin_101.exists_equivariant_subspace_map O.M V ⟨O.a.toAdmissibleSubobjectAction, O.a.eta_100⟩ hV
  exact ⟨⟨N, ⟨a'.toAdmissibleSubobjectAction, a'.eta_100⟩, (total_mass_eq_of_measure_map d).trans O.one⟩, ⟨d, modular_action_equivariance⟩, V', transfer_invariant_valuation_predicate, fix⟩

end Ari_102.PrimeLocalAnalysis.MeasureWeights
