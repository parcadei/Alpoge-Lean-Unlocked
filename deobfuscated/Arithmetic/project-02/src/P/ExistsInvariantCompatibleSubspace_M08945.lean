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

section scale_radius_condition_1
variable {M : Fin_101.{0} K} {b b' : M.F} {c : ℕ → weighted_atlas_transform.CoreHypotheses M} (hc : ∀ n, CellTailIdentities b b' (n + 1) (c n))
include hc

theorem tendsto_dist_normalized_zero : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.paired_integrals_eq_diagonal)).add (Mri_100.tendsto_dist_approx_zero b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le_of_approx_minimizers n.succ_ne_zero) lim

theorem tendsto_neg_bilinear_form (h : Mri_100.compatible_ring_filtrations b b') (x : M.F) :
    Tendsto (fun n => matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b) atTop (𝓝 (matrix_family_bilinear_form x b)) ∧
      Tendsto (fun n => matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b') atTop (𝓝 (-matrix_family_bilinear_form x b)) := by
  have lim := (tendsto_dist_normalized_zero hc).const_mul (2 * isi_100 x)
  rw [mul_zero] at lim
  have pairing_bound_of_geometric_decay : ∀ n, |matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b - matrix_family_bilinear_form x b| ≤ 2 * isi_100 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) b' - -matrix_family_bilinear_form x b| ≤ 2 * isi_100 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (pairing_sub_profile_bound ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (pairing_sub_profile_bound ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (pairing_sub_profile_bound x (δ • (c n).z) b)
    have h₄ := (((c n).adj_100.smul δ).filtration_split_iff _).1 ((c n).adj_100.weighted_matrix_condition_smul_1 (section_weighted_matrix_condition (c n) x) δ)
    have h₅ : matrix_family_bilinear_form ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) (δ • (c n).z) = matrix_family_bilinear_form x (δ • (c n).z) := by
      rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, (c n).bilinear_form_preserved]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).siegel_value_le_of_polynomial_map.integral_test_invariant_2] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (pairing_bound_of_geometric_decay n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (pairing_bound_of_geometric_decay n).2) lim)⟩

theorem compatible_pair_limit (h : Mri_100.compatible_ring_filtrations b b') {N : Fin_101.{0} K} {g : Fin_101.MeasurePreservingSubmoduleMap M N} {V' : N.F} (hg : Fin_101.CompatibleMeasureSubspaces g b V')
    (n : ℕ) (x y : M.F) : dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) ((c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) := by
  obtain rfl := compatible_pair_projection hg h
  have factor := fun w => (hc n).adjoint_pair_identity n.succ_ne_zero g hg.adj_100 (hg.independent_sum_matrix_estimate w).le (hg.the_104 w)
  rw [← factor x, ← factor y]
  simpa using g.action_map_lipschitz.dist_le_mul _ _
end scale_radius_condition_1

theorem weighted_matrix_compatibility {M N P : Fin_101.{0} K} {g : Fin_101.MeasurePreservingSubmoduleMap M N} {D : Fin_101.MeasurePreservingSubmoduleMap M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : Fin_101.CompatibleMeasureSubspaces g V V') (adj_100 : Mri_100.compatible_ring_filtrations (D.adjoint_sub_eq_smul_imaginary_unit V) W) (the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition (D.adjoint_sub_eq_smul_imaginary_unit V) W (D.adjoint_sub_eq_smul_imaginary_unit x))
    (independent_sum_matrix_estimate : ∀ x, matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form x V)
    (le : ∀ x y, dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit y)) : Fin_101.CompatibleMeasureSubspaces D V W := by
  refine ⟨adj_100, the_104, independent_sum_matrix_estimate, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.adjoint_sub_eq_smul_imaginary_unit (r • V ⊞₂ w) = D.adjoint_sub_eq_smul_imaginary_unit w ⊞₂ r • D.adjoint_sub_eq_smul_imaginary_unit V := fun r w => by
    rw [binary_sum_comm, D.shadow_map_add_pair, D.action_smul]
    rw [D.action_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, independent_sum_matrix_estimate]
  have ge : dist (D.adjoint_sub_eq_smul_imaginary_unit x) (D.adjoint_sub_eq_smul_imaginary_unit y) ≤ dist (g.adjoint_sub_eq_smul_imaginary_unit x) (g.adjoint_sub_eq_smul_imaginary_unit y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (adj_100.smul r).dist_translate_scaled_sum (adj_100.weighted_matrix_condition_smul_1 (the_104 x) r) (adj_100.weighted_matrix_condition_smul_1 (the_104 y) r), ← box, ← box]
    simpa using D.action_map_lipschitz.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem exists_equivariant_scale_extension (S : ScaleStepHypotheses K G) (b b' : S.src.M.F) (h : Mri_100.compatible_ring_filtrations (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b'))
    (hb : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b = b) (hb' : ∀ g, S.src.a.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    ∃ (T : ScaleStepHypotheses K G) (E : Ext S T) (c : EquivariantSubobjectMap S.src.a T.src.a), Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap b (E.i.adjoint_sub_eq_smul_imaginary_unit b') ∧
      (∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ x, matrix_family_bilinear_form (S.d.adjoint_sub_eq_smul_imaginary_unit x) (S.d.adjoint_sub_eq_smul_imaginary_unit b) ≤ matrix_family_bilinear_form x b → Mri_100.weighted_witt_matrix_condition (S.d.adjoint_sub_eq_smul_imaginary_unit b) (S.d.adjoint_sub_eq_smul_imaginary_unit b') (S.d.adjoint_sub_eq_smul_imaginary_unit x) →
        T.d.adjoint_sub_eq_smul_imaginary_unit (c.adjoint_sub_eq_smul_imaginary_unit x) = E.i'.adjoint_sub_eq_smul_imaginary_unit (S.d.adjoint_sub_eq_smul_imaginary_unit x) := by
  have ho : Mri_100.compatible_ring_filtrations b b' := compatible_of_image S.d.toMeasurePreservingSubmoduleMap h
  choose c hc using fun n : ℕ => exists_cell_tail_identities ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := exists_scale_ultraproduct_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.paired_integrals_eq_diagonal = 1 := fun _ => S.src.one
  obtain ⟨D, transfer_invariant_valuation_predicate, adjoint_sub_eq_smul_imaginary_unit⟩ := E.U.exists_ultraproduct_submodule_map one Set.univ univ_mem fun n _ => (c n).siegel_value_le_of_polynomial_map
  have eq_zero_of_mem_kernel := fun x => (adjoint_sub_eq_smul_imaginary_unit x (fun n => (c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) fun _ _ => rfl).1
  have lim := fun x => (adjoint_sub_eq_smul_imaginary_unit x (fun n => (c n).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) fun _ _ => rfl).2
  have modular_action_equivariance : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.transfer_invariant_valuation_predicate ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.transfer_invariant_valuation_predicate ι A) := fun g ι _ A => by
    rw [transfer_invariant_valuation_predicate ι A _ fun _ _ => rfl, E.act]
    symm
    refine (transfer_invariant_valuation_predicate ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).nor_100 ho S.src.a g (hb g) (hb' g)
    exact (action_commutes_with_coordinates (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, Mri_100.weighted_witt_matrix_condition b b' x → D.adjoint_sub_eq_smul_imaginary_unit x = E.i.adjoint_sub_eq_smul_imaginary_unit x := fun x hx => by
    rw [lim, E.embedding_eq_constant_limit_1]
    exact congrArg _ (funext fun n => comparison_map_fixes_point (c n) ((hc n).the_104 x hx))
  have prod : ∀ x, matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit b) = matrix_family_bilinear_form x b ∧ matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit x) (E.i.adjoint_sub_eq_smul_imaginary_unit b') = -matrix_family_bilinear_form x b := fun x => by
    rw [lim, E.embedding_eq_constant_limit_1, E.embedding_eq_constant_limit_1]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_bilinear_form_1 one (eq_zero_of_mem_kernel x) (ultrafilter_bounded.const b))
        ((tendsto_neg_bilinear_form hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_bilinear_form_1 one (eq_zero_of_mem_kernel x) (ultrafilter_bounded.const b'))
        ((tendsto_neg_bilinear_form hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have adj_100 : Mri_100.compatible_ring_filtrations (E.i.adjoint_sub_eq_smul_imaginary_unit b) (E.i.adjoint_sub_eq_smul_imaginary_unit b') := (compatible_pair_map_iff _ _).2 ho
  rw [← fix b ho.weighted_matrix_condition_self] at prod adj_100
  obtain ⟨N, g, V', hg⟩ := S.src.M.exists_compatible_measure_subspaces b
  refine ⟨T, E.toExt, ⟨D, modular_action_equivariance⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine weighted_matrix_compatibility hg adj_100 (fun x => (adj_100.filtration_split_iff _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_dist_lift one (eq_zero_of_mem_kernel x) (eq_zero_of_mem_kernel y)) fun n => compatible_pair_limit hc ho hg n x y
  · refine (congrArg T.d.adjoint_sub_eq_smul_imaginary_unit (lim x)).trans ?_
    rw [E.map_ultralimit (eq_zero_of_mem_kernel x), E.embedding_eq_constant_ultralimit]
    exact congrArg _ (funext fun n => (hc n).adjoint_pair_identity n.succ_ne_zero S.d.toMeasurePreservingSubmoduleMap h hip hx)

theorem exists_invariant_compatible_subspace (O : ProbabilityAction K G) (V : O.M.F) (hV : ∀ g, O.a.adjoint_sub_eq_smul_imaginary_unit g V = V) :
    ∃ (O' : ProbabilityAction K G) (c : EquivariantSubobjectMap O.a O'.a) (V' : O'.M.F),
      Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap V V' ∧ ∀ g, O'.a.adjoint_sub_eq_smul_imaginary_unit g V' = V' := by
  obtain ⟨N, d, V', a', transfer_invariant_valuation_predicate, modular_action_equivariance, fix, -⟩ := O.M.exists_equivariant_subspace_map V ⟨O.a.toAdmissibleSubobjectAction, O.a.eta_100⟩ hV
  exact ⟨⟨N, ⟨a'.toAdmissibleSubobjectAction, a'.eta_100⟩, d.paired_integrals_eq_diagonal.trans O.one⟩, ⟨d, modular_action_equivariance⟩, V', transfer_invariant_valuation_predicate, fix⟩

end Ari_102.PrimeLocalAnalysis.MeasureWeights
