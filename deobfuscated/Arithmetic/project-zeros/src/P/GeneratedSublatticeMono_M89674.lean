module

public import P.SeparatedScaleBounds_M23067
import P.FiltrationMeasureSum_M16148
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.Closed_M69452
import P.IndependentSumMatrixEstimate_M99878
import P.SmulEqLeftMulMatrix_M44585
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1.MatrixMeasure_7

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

def residue_sublattice (w : com_125.FlatUltrafilterModel) (I : Finset prime_measure_index) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => int_102.GeneratedSublattice.sup ha hb
  infClosed' := fun _ ha _ hb => int_102.GeneratedSublattice.inf ha hb

theorem generated_sublattice_mono_2 {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : int_102.GeneratedSublattice 𝒰' ι S := by
  induction hS with
  | gen hU => exact int_102.GeneratedSublattice.gen (h hU)
  | bot ι => exact int_102.GeneratedSublattice.bot ι
  | inf _ _ ih₁ ih₂ => exact int_102.GeneratedSublattice.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact int_102.GeneratedSublattice.sup ih₁ ih₂
  | map t _ ih => exact int_102.GeneratedSublattice.map t ih
  | comap t _ ih => exact int_102.GeneratedSublattice.comap t ih

theorem configuration_subspaces_mono {I I' : Finset prime_measure_index} (h : I ⊆ I') :
    configuration_subspaces configuration_space.EventualResidueModel w.A.F I ⊆ configuration_subspaces configuration_space.EventualResidueModel w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.finite_left_continuous_filtration_mono h, hU⟩

theorem disjoint_residue_steps {I I' : Finset prime_measure_index} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F I) Unit (y.step a))
    (hz : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).exists_computable_theta_level = (∫ t, Real.exp (s * t) ∂y.exists_computable_theta_level) * ∫ t, Real.exp (s * t) ∂z.exists_computable_theta_level := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h2 := Fin_101.Indep.sum_distribution_eq_map_add (configuration_measure_condition_1.alg_100 w.A.prod hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) hm
    hy hz hy hz
  have := Mri_100.is_probability_measure_theta_sum hm y y
  have := Mri_100.is_probability_measure_theta_sum hm z z
  have h_loc_11455 : (y ⊞₂ z).exists_computable_theta_level = ((Mri_100.theta_add_two_smul y y).prod (Mri_100.theta_add_two_smul z z)).map fun p => p.1.1 + p.2.1 := by
    rw [Mri_100.exists_computable_theta_level, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have projection_intertwines_matrix := integral_prod_mul (μ := Mri_100.theta_add_two_smul y y) (ν := Mri_100.theta_add_two_smul z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at projection_intertwines_matrix
  rw [h_loc_11455, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [projection_intertwines_matrix]
  simp only [Mri_100.exists_computable_theta_level]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem disjoint_generated_sublattice_bound {N : ℕ} {J : Fin N → Finset prime_measure_index} (blo_104 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.type_a_weight_parity_condition (u i))
    (hw : ∀ i a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.type_a_weight_parity_condition ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).exists_computable_theta_level =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, Mri_100.zero_step]
      split_ifs
      · have h0 : (int_102.Sub.exi_108 (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          int_102.Sub.matrix_preimage_zero _
        exact h0 ▸ int_102.GeneratedSublattice.comap (0 : Matrix Unit Unit ℚ) (int_102.GeneratedSublattice.bot Unit)
      · exact int_102.GeneratedSublattice.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [Mri_100.exists_computable_theta_level, Mri_100.zero_measure_sum_eq_dirac (paired_integrals_unit w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact blo_104 (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, DenseRationalPlaceSystem.type_a_weight_parity_condition.box (hu a) ih2, ?_⟩
    · exact (Mri_100.supermodular_degree_filtration_comparison (fun _ => (0 : ℝ)) (residue_sublattice w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => generated_sublattice_mono_2 (configuration_subspaces_mono Finset.subset_union_left) (hw a c))
        (fun c => generated_sublattice_mono_2 (configuration_subspaces_mono Finset.subset_union_right) (ih1 c))).2 b
    · rw [disjoint_residue_steps hd (hw a) ih1 s, ih3]

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1.MatrixMeasure_7
