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
  isProbabilityMeasure_iff_real.2 (by rw [pair_measure_univ, hm])

theorem theta_pair_smul {t : ℝ≥0} (ht : t ≠ 0) (x y : Mri_100 L) :
    theta_add_two_smul (t • x) (t • y) = (theta_add_two_smul x y).map fun z => (t : ℝ) • z :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), smul_step_bounds ht, smul_step_bounds ht,
      ← measure_upper_rectangle_eq_inf]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem zero_measure_sum_eq_dirac (hm : paired_integrals_eq_diagonal L = 1) : theta_add_two_smul (0 : Mri_100 L) 0 = Measure.dirac 0 :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step, zero_step]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, CompleteValuedLattice.val_bot, Prod.le_def, ← hm, paired_integrals_eq_diagonal]
end Mri_100

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}

instance (x x' : configuration_space prime_measure_index) : IsProbabilityMeasure (Mri_100.theta_add_two_smul (P.F x) (P.F x')) :=
  Mri_100.is_probability_measure_theta_sum (L := P.M.Sub Unit) P.rep.mass _ _

theorem theta_pair_move (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (g : configuration_permutation_subgroup prime_measure_index) :
    Mri_100.theta_add_two_smul (P.F (x.move g.1)) (P.F (x'.move g.1)) = Mri_100.theta_add_two_smul (P.F x) (P.F x') := by
  obtain ⟨act, eta_100, step⟩ := P.rep.base_preserving_action_on_lattice eventual_residue_model_closure P.model P.gen
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [Mri_100.measure_upper_rectangle_eq_inf, ← step g x a hx, ← step g x' b hx']
  exact (eta_100 g Unit _).symm.trans (congrArg Fin_101.eta_100 ((act.hom g).app_inf _ _))

theorem theta_pair_move_smul (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    Mri_100.theta_add_two_smul (P.F ((x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale w)) (P.F ((x'.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale w)) =
      (Mri_100.theta_add_two_smul (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
  rw [P.rep.weighted_scale_eval eventual_residue_model_closure P.model ⟨_, hx.nonempty_limit_model_reindex c⟩ ne, P.rep.weighted_scale_eval eventual_residue_model_closure P.model ⟨_, hx'.nonempty_limit_model_reindex c⟩ ne,
    Mri_100.theta_pair_smul ne, hg x hx, hg x' hx', P.theta_pair_move ⟨I, hx⟩ ⟨I, hx'⟩]

theorem theta_pair_add {I' : Finset prime_measure_index} {y y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I')
    (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : Mri_100.theta_add_two_smul (P.F (x.add y)) (P.F (x'.add y')) =
      ((Mri_100.theta_add_two_smul (P.F x) (P.F x')).prod (Mri_100.theta_add_two_smul (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset prime_measure_index} {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration A → ∀ a,
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact Fin_101.Indep.sum_distribution_eq_map_add (P.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem filtration_measure_sum (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    Mri_100.theta_add_two_smul (P.F (configuration_space.pol_100 s fun k => (x.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k)))
        (P.F (configuration_space.pol_100 s fun k => (x'.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k))) =
      (Measure.pi fun _ : J => Mri_100.theta_add_two_smul (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disjoint_span_image_1 : ∀ {k k'}, k ≠ k' → Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c k))) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (prime_measure_index.initial_term_injective e).1).symm
  have on : ∀ {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration I → ∀ s : Finset J, (configuration_space.pol_100 s fun k => (z.nonempty_limit_model_reindex (c k)).eval_weighted_homogeneous_scale (w k)).FiniteLeftContinuousFiltration
      (s.biUnion fun k => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c k))) := fun hz s =>
    configuration_space.finite_filtration_sum_of_disjoint s _ _ (fun k _ => (hz.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k)) fun _ _ _ _ ne => disjoint_span_image_1 ne
  induction s using Finset.induction_on with
  | empty =>
    rw [configuration_space.filtration_sum_empty, configuration_space.filtration_sum_empty, P.rep.zero,
      Mri_100.zero_measure_sum_eq_dirac (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [configuration_space.configuration_sum_insert, configuration_space.configuration_sum_insert, map_sum_insert_eq_convolution _ w hk, ← ih, ← P.theta_pair_move_smul hx hx' (c k) (hw k)]
    exact P.theta_pair_add ((hx.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k)) ((hx'.nonempty_limit_model_reindex _).eval_weighted_homogeneous_scale (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_span_image_1 fun e => hk (e ▸ hk'))
end ConfigurationMeasureData

theorem PositiveUnitWeights.weighted_reindex_eval (W : PositiveUnitWeights) (x : configuration_space prime_measure_index) :
    W.exists_ball_eventually_regular x = configuration_space.pol_100 Finset.univ fun c : W.s => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c) := by
  funext t
  simp only [PositiveUnitWeights.exists_ball_eventually_regular, configuration_space.pol_100, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c) t,
    Finset.inf_attach W.s fun c => (x.nonempty_limit_model_reindex c).eval_weighted_homogeneous_scale (W.w c) t]

end Ari_102
