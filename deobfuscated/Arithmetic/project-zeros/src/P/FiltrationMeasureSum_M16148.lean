module
public import P.Full_M02596
import P.PlaneMeasureUpperRectangle_M00392

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem is_probability_measure_theta_sum (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : IsProbabilityMeasure (theta_add_two_smul x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), pair_measure_univ, hm, ENNReal.ofReal_one]⟩

theorem theta_pair_smul {t : ℝ≥0} (ht : t ≠ 0) (x y : Mri_100 L) :
    theta_add_two_smul (t • x) (t • y) = (theta_add_two_smul x y).map fun z => (t : ℝ) • z := by
  rw [smul_eq_left_mul_matrix, smul_eq_left_mul_matrix, paired_measure_smul]
  rfl

theorem zero_measure_sum_eq_dirac (hm : paired_integrals_eq_diagonal L = 1) : theta_add_two_smul (0 : Mri_100 L) 0 = Measure.dirac 0 :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step, zero_step]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, CompleteValuedLattice.val_bot]
end Mri_100

private theorem disjoint_initial_term_images {c c' : ℕ} (h : c ≠ c') (I : Finset prime_measure_index) :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (prime_measure_index.initial_term_injective e).1.symm

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}

instance (x x' : configuration_space prime_measure_index) : IsProbabilityMeasure (Mri_100.theta_add_two_smul (P.F x) (P.F x')) :=
  Mri_100.is_probability_measure_theta_sum (L := P.M.Sub Unit) P.rep.mass _ _

theorem theta_pair_move (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (g : configuration_permutation_subgroup prime_measure_index) :
    Mri_100.theta_add_two_smul (P.F (x.move g.1)) (P.F (x'.move g.1)) = Mri_100.theta_add_two_smul (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.base_preserving_action_on_lattice eventual_residue_model_closure P.model P.gen
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun s t => ?_
  rw [Mri_100.measure_upper_rectangle_eq_inf, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem theta_pair_move_smul (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    Mri_100.theta_add_two_smul (P.F ((x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale w)) (P.F ((x'.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale w)) =
      (Mri_100.theta_add_two_smul (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have weighted_scale_eval : ∀ y : configuration_space prime_measure_index, y.FiniteLeftContinuousFiltration I → P.F ((y.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.weighted_scale_eval eventual_residue_model_closure P.model (eventual_residue_model_closure.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [weighted_scale_eval x hx, weighted_scale_eval x' hx', Mri_100.theta_pair_smul ne, P.theta_pair_move ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem theta_pair_add {I' : Finset prime_measure_index} {y y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I')
    (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : Mri_100.theta_add_two_smul (P.F (x.add y)) (P.F (x'.add y')) =
      ((Mri_100.theta_add_two_smul (P.F x) (P.F x')).prod (Mri_100.theta_add_two_smul (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : configuration_space prime_measure_index} {A : Finset prime_measure_index}, z.FiniteLeftContinuousFiltration A → ∀ a,
      (P.F z).step a ∈ {S | int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel P.F A) Unit S} :=
    fun hz a => int_102.GeneratedSublattice.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact Fin_101.Indep.sum_distribution_eq_map_add (P.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem filtration_measure_sum (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    Mri_100.theta_add_two_smul (P.F (configuration_space.pol_100 s fun k => (x.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k)))
        (P.F (configuration_space.pol_100 s fun k => (x'.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k))) =
      (Measure.pi fun _ : J => Mri_100.theta_add_two_smul (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration I → ∀ t : Finset J,
      (configuration_space.pol_100 t fun k => (z.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k)).FiniteLeftContinuousFiltration (t.biUnion fun k => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c k))) :=
    fun hz t => configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun k _ => (hz.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k))
      fun k _ k' _ hk => disjoint_initial_term_images (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, P.rep.zero, Mri_100.zero_measure_sum_eq_dirac (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, map_sum_insert_eq_convolution _ w hk, ← ih, ← P.theta_pair_move_smul hx hx' (c k) (hw k)]
    refine P.theta_pair_add ((hx.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k)) ((hx'.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_initial_term_images (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end ConfigurationMeasureData

theorem PositiveUnitWeights.weighted_reindex_eval (W : PositiveUnitWeights) (x : configuration_space prime_measure_index) :
    W.exists_ball_eventually_regular x = configuration_space.pol_100 Finset.univ fun c : W.s => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c) := by
  funext t
  simp only [PositiveUnitWeights.exists_ball_eventually_regular, configuration_space.pol_100, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => configuration_space.eval_weighted_homogeneous_scale (W.w c) (configuration_space.nonempty_limit_model_reindex c x) t).symm
  · exact (Finset.inf_attach W.s fun c => configuration_space.eval_weighted_homogeneous_scale (W.w c) (configuration_space.nonempty_limit_model_reindex c x) t).symm

end Ari_102
