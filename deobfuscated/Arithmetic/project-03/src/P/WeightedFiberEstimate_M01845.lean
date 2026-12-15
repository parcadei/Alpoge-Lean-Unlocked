module

public import P.PullChainAndFiltration_M45710
import P.ContinuousAtMatrixScale_M47454
import P.RatioMultiplierMono_M85829
import P.ExistsAuxiliaryInteger_M60369
import P.TendstoScaledCombination_M57977

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MatrixMeasure
open MetricCone configuration_space Con_101

variable {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}

theorem pull_configuration_eq_local_expansion (k : ℕ) : (exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).pull k = exists_bounded_local_ideal_expansion := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, exists_bounded_local_ideal_expansion, F, ht, ite_true]
  · simp only [pull, exists_bounded_local_ideal_expansion, F, ht, ite_false, ite_self]
    rfl

theorem projective_chain_map_pull (hx : x.ProjectiveKobayashiChain) (k : ℕ) : (x.pull k).ProjectiveKobayashiChain := let ⟨_, h⟩ := hx.1; (pull_chain_and_filtration k hx h).1

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_pull_norm (hx : x.ProjectiveKobayashiChain) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_pull_pairing hx hx (agree_on_finset_refl h)).sqrt
  simpa only [← h.norm_sq_eq_self_pairing, fun k => (pull_chain_and_filtration k hx h).2.norm_sq_eq_self_pairing.symm, Real.sqrt_sq (configuration_space.place_norm_nonneg _)] using lim

theorem matrix_subspace_distance_le {M : Fin_101.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |Fin_101.eta_100 (matrix_subspace v U) - Fin_101.eta_100 (matrix_subspace v V)| ≤ ∑ i, is_term_conditional_prod (U i) (V i) := by
  have mat_110 : ∀ U V : κ → M.Sub Unit, Fin_101.eta_100 (matrix_subspace v U) - Fin_101.eta_100 (matrix_subspace v V) ≤ ∑ i, is_term_conditional_prod (U i) (V i) :=
    fun U V => (SubspaceMeasure.matrix_subspace_rel_le_sum v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [derivation_correction_formula]; exact le_add_of_nonneg_right (rel_nonneg _ _))
  exact abs_sub_le_iff.2 ⟨mat_110 U V, by simpa only [controlled_product_with_indicator_comm] using mat_110 V U⟩

variable (m : NormalizedMeasureModel indexed_three_by_three_matrix)

def configuration_element (x : configuration_space prime_measure_index) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_pull (hx : x.ProjectiveKobayashiChain) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (configuration_element m x)) :=
  haveI := Mri_100.exists_field_model_of_saturation (L := m.M.Sub Unit)
  (m.pullback_values_cauchy hx).tendsto_limUnder

theorem local_expansion_map_eq : configuration_element m exists_bounded_local_ideal_expansion = m.F exists_bounded_local_ideal_expansion :=
  tendsto_nhds_unique (tendsto_pull m configuration_chain_closed.zero) (by simpa only [pull_configuration_eq_local_expansion] using tendsto_const_nhds)

theorem configuration_step_val (hx : x.ProjectiveKobayashiChain) (ne : x ≠ exists_bounded_local_ideal_expansion) (b : ℝ) : val ((configuration_element m x).step b) = matrix_scale_bound x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.place_norm_eq_zero_iff.1 e)
  refine Mri_100.step_val_of_tendsto (L := m.M.Sub Unit) m.mass (tendsto_pull m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuous_at_matrix_scale pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuous_at_matrix_scale pos c).tendsto.comp
    ((tendsto_pull_norm hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.eventually_bounded_matrix_ratio configuration_chain_closed m.is_model_iff_integral_projective_family (projective_chain_map_pull hx k) c).symm

structure WeightedFiberEstimate (y : ℕ → configuration_space indexed_three_by_three_matrix) (x : configuration_space prime_measure_index) : Prop where
  chain : x.ProjectiveKobayashiChain
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (configuration_element m x))
  zero : x = exists_bounded_local_ideal_expansion → ∀ k, y k = exists_bounded_local_ideal_expansion

theorem weighted_fiber_estimate_pull (hx : x.ProjectiveKobayashiChain) : WeightedFiberEstimate m (fun k => x.pull k) x :=
  ⟨hx, tendsto_pull m hx, fun e k => e ▸ pull_configuration_eq_local_expansion k⟩

variable {m} in
theorem WeightedFiberEstimate.tendsto_controlled_product_1 {y : ℕ → configuration_space indexed_three_by_three_matrix} (h : WeightedFiberEstimate m y x) (b : ℝ) :
    Tendsto (fun k => is_term_conditional_prod ((m.F (y k)).step b) ((configuration_element m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = configuration_space.exists_bounded_local_ideal_expansion
  · simpa only [h.zero e, e, local_expansion_map_eq, controlled_product_self] using tendsto_const_nhds
  refine Mri_100.step_distance_tendsto_zero (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [configuration_step_val m h.chain e]
  exact (continuous_at_matrix_scale (fun n => e (h.chain.1.place_norm_eq_zero_iff.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem exists_admissible_fiber_permutations {κ : Type} [Finite κ] {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).ProjectiveKobayashiChain)
    {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : admissible_permutation g) : ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix),
      (∀ k, admissible_permutation (h k)) ∧ ∀ i, WeightedFiberEstimate m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := exists_common_number_field_extension x fun i => (hx i).1
  obtain ⟨h, exists_polynomial_lift_with_support, lim⟩ := m.filtration_chain_convergence (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => configuration_chain_closed.move (hx i) ⟨I, hI⟩
  refine ⟨h, exists_polynomial_lift_with_support, fun i => ⟨chain i, (tendsto_pull m (chain i)).congr_dist
    (lim _ (hx i) ((on i).finite_left_continuous_filtration_mono Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = configuration_space.exists_bounded_local_ideal_expansion := by
    rw [← (hx i).1.place_norm_eq_zero_iff, ← (hx i).1.norm_move ⟨I, hI⟩, (chain i).1.place_norm_eq_zero_iff, e]
  rw [this, pull_configuration_eq_local_expansion, move_base_configuration]

theorem tendsto_matrix_subspace_ratio {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → configuration_space prime_measure_index}
    {y : κ → ℕ → configuration_space indexed_three_by_three_matrix} (h : ∀ i, WeightedFiberEstimate m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => Fin_101.eta_100 (matrix_subspace v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => matrix_subspace_distance_le v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_controlled_product_1 (a i)

theorem configuration_subspace_estimate {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → configuration_space prime_measure_index) (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space prime_measure_index)) (hx : ∀ i, (x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m (x i)).step (a i)) := by
  obtain ⟨h, exists_polynomial_lift_with_support, approx⟩ := exists_admissible_fiber_permutations m hx hg
  exact tendsto_nhds_unique ((tendsto_matrix_subspace_ratio m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => projective_chain_map_pull (hx i) k) (exists_polynomial_lift_with_support k))
    (tendsto_matrix_subspace_ratio m v (fun i => weighted_fiber_estimate_pull m (hx i)) a)

theorem finite_rank_measure_comparison {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x : configuration_space prime_measure_index // x.ProjectiveKobayashiChain} × ℝ) ι) :
    Tendsto (fun k => Fin_101.eta_100 (M := m.M) (w.eval (configuration_slice configuration_space.ProjectiveKobayashiChain fun x => m.F (x.pull k)))) atTop
      (𝓝 (Fin_101.eta_100 (M := m.M) (w.eval (configuration_slice configuration_space.ProjectiveKobayashiChain (configuration_element m))))) := by
  obtain ⟨l, exists_eval_growth_lipschitz⟩ := w.controlled_indicator_product.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_val_sub_le_controlled_product (L := m.M.Sub ι) _ _).trans (exists_eval_growth_lipschitz _ _ _)) ?_)
  simpa [configuration_slice] using tendsto_list_sum l fun a _ => (weighted_fiber_estimate_pull m a.1.2).tendsto_controlled_product_1 a.2

theorem pairing_gram_decomposition {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x x' : configuration_space N}
    (hc : agree_on_finset I x x') : x.norm ^ 2 = pairing_eq_weighted_sum I x x ∧ x.norm * (pairing_eq_weighted_sum I x x' / x.norm) = pairing_eq_weighted_sum I x x' ∧
      (pairing_eq_weighted_sum I x x' / x.norm) ^ 2 + √(pairing_eq_weighted_sum I x' x' - (pairing_eq_weighted_sum I x x' / x.norm) ^ 2) ^ 2 = pairing_eq_weighted_sum I x' x' := by
  have root : √(pairing_eq_weighted_sum I x x) = x.norm := by rw [← hc.1.norm_sq_eq_self_pairing, Real.sqrt_sq x.place_norm_nonneg]
  exact root ▸ sqrt_gram_decomposition (hc.1.norm_sq_eq_self_pairing ▸ sq_nonneg _) (hc.2.1.norm_sq_eq_self_pairing ▸ sq_nonneg _) (pairing_cauchy_schwarz hc.1 hc.2.1)

theorem normalized_pull_pairing_tendsto (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (hc : agree_on_finset I x x') :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (pairing_eq_weighted_sum I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(projective_chain_map_pull hx k).1.place_norm_eq_zero_iff, hx.1.place_norm_eq_zero_iff.1 e, pull_configuration_eq_local_expansion]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_pull_pairing hx hx' hc).div (tendsto_pull_norm hx) e

theorem configuration_chain_condition : configuration_function_condition configuration_space.ProjectiveKobayashiChain (configuration_element m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, Mri_100.theta_add_two_smul (m.F (x.pull k)) (m.F (x'.pull k)) = plane_measure _ _ _ := fun k =>
    have h := pairing_gram_decomposition (pullbacks_agree_on_coordinates k hx hx' hc)
    Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => (plane_measure_upper_rectangle _ _ _ a b).trans (m.normal _ _ _ (projective_chain_map_pull hx k)
      (projective_chain_map_pull hx' k) (pullbacks_agree_on_coordinates k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := pairing_gram_decomposition hc
  rw [← plane_measure_upper_rectangle, plane_measure_eq_of_equal_moments (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← Fin_101.val_eq_ratio_multiplier, ← Mri_100.measure_upper_rectangle_eq_inf]
  congr 1
  refine quadrant_measure_limit (l := atTop) (fun k => Mri_100.theta_add_two_smul (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := finite_rank_measure_comparison m ((SubmoduleExpr.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleExpr.eval, configuration_slice] at word
    simp only [Mri_100.measure_upper_rectangle_eq_inf]
    exact word
  · have h_loc_22741 := normalized_pull_pairing_tendsto hx hx' hc
    simp only [law]
    exact plane_measure_integral_tendsto (tendsto_pull_norm hx) h_loc_22741
      ((tendsto_pull_pairing hx' hx' (agree_on_finset_refl hc.2.1)).sub (h_loc_22741.pow 2)).sqrt hf bound

theorem configuration_element_add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (on : x.FiniteLeftContinuousFiltration I)
    (finset_condition_4 : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : configuration_element m (x.add x') = configuration_element m x ⊞₂ configuration_element m x' := by
  refine tendsto_nhds_unique (tendsto_pull m (configuration_chain_closed.add hx hx' on finset_condition_4 hd))
    (((continuous_pair_add.tendsto _).comp ((tendsto_pull m hx).prodMk_nhds (tendsto_pull m hx'))).congr fun k => ?_)
  rw [pull_add_smul]
  exact (m.add _ _ _ _ (projective_chain_map_pull hx k) (projective_chain_map_pull hx' k) (pull_chain_and_filtration k hx on).2 (pull_chain_and_filtration k hx' finset_condition_4).2
    (coordinate_functionals_comparison k hd k)).symm

theorem configuration_chain_compatibility : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain (configuration_element m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_configuration_slice_representation hS
  obtain ⟨w', rfl, finset_condition_4⟩ := exists_configuration_slice_representation hT
  obtain ⟨v, wed_100⟩ := w.submodule_eq_span_tensors w'
  have step : ∀ k {A : Finset prime_measure_index} (x : configuration_space prime_measure_index) (a : ℝ), x.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration A →
      (m.F (x.pull k)).step a ∈ configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F (prime_measure_index.lie_100 k A) :=
    fun k _ x a hx hA => ⟨_, a, projective_chain_map_pull hx k, (pull_chain_and_filtration k hx hA).2, rfl⟩
  have lim := finite_rank_measure_comparison m v
  rw [wed_100 m.M.toint_102] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((finite_rank_measure_comparison m w).mul (finite_rank_measure_comparison m w'))
  rw [wed_100 m.M.toint_102]
  exact m.prod _ _ (coordinate_functionals_comparison k hd k) _ _ (on _ _ _ (step k)) (finset_condition_4 _ _ _ (step k))

end Ari_102.MatrixMeasure
