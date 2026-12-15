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
  simp only [configuration_space.pull, configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem projective_chain_map_pull (hx : x.ProjectiveKobayashiChain) (k : ℕ) : (x.pull k).ProjectiveKobayashiChain :=
  (pull_chain_and_filtration k hx hx.1.choose_spec).1

private theorem agree_on_finset_refl_1 {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {y : configuration_space N}
    (h : y.FiniteLeftContinuousFiltration I) : agree_on_finset I y y := by
  simpa only [h.local_test_iff_exists_nearby_root] using (h.exists_agreeing_integral_tuple le_rfl le_rfl).1

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x x := agree_on_finset_refl_1 h

theorem tendsto_pull_norm (hx : x.ProjectiveKobayashiChain) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendsto_pull_pairing hx hx (agree_on_finset_refl hI)).sqrt
  rw [← hI.norm_sq_eq_self_pairing, Real.sqrt_sq (configuration_space.place_norm_nonneg x)] at lim
  refine lim.congr fun k => ?_
  rw [← (pull_chain_and_filtration k hx hI).2.norm_sq_eq_self_pairing, Real.sqrt_sq (configuration_space.place_norm_nonneg _)]

theorem matrix_subspace_distance_le {M : Fin_101.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |Fin_101.eta_100 (matrix_subspace v U) - Fin_101.eta_100 (matrix_subspace v V)| ≤ ∑ i,
        is_term_conditional_prod (U i) (V i) := by
  have h1 := SubspaceMeasure.matrix_subspace_rel_le_sum v U V
  have h2 := SubspaceMeasure.matrix_subspace_rel_le_sum v V U
  have s : ∑ i, is_term_conditional_prod (U i) (V i) = ∑ i, Con_101.rel (U i) (V i) + ∑ i, Con_101.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => derivation_correction_formula _ _
  have n1 : 0 ≤ ∑ i, Con_101.rel (U i) (V i) := Finset.sum_nonneg fun i _ => rel_nonneg _ _
  have power_growth_estimate_of_le_pow : 0 ≤ ∑ i, Con_101.rel (V i) (U i) := Finset.sum_nonneg fun i _ => rel_nonneg _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : NormalizedMeasureModel indexed_three_by_three_matrix)

def configuration_element (x : configuration_space prime_measure_index) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_pull (hx : x.ProjectiveKobayashiChain) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (configuration_element m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.pullback_values_cauchy hx))

theorem local_expansion_map_eq : configuration_element m exists_bounded_local_ideal_expansion = m.F exists_bounded_local_ideal_expansion := by
  simp only [configuration_element, pull_configuration_eq_local_expansion]
  exact tendsto_const_nhds.limUnder_eq

private theorem step_order_eq_scale_bound {y : configuration_space indexed_three_by_three_matrix} (hy : y.ProjectiveKobayashiChain) (b : ℝ) :
    Fin_101.eta_100 ((m.F y).step b) = matrix_scale_bound y.norm b := by
  obtain ⟨J, blo_104⟩ := hy.1
  have h := m.normal J y y hy hy (agree_on_finset_refl_1 blo_104) y.norm y.norm 0 blo_104.norm_sq_eq_self_pairing
    (by rw [← sq, blo_104.norm_sq_eq_self_pairing]) (by rw [blo_104.norm_sq_eq_self_pairing]; ring) b b
  rw [inf_idem] at h
  rw [h, local_factor, matrix_scale_bound]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem configuration_step_val (hx : x.ProjectiveKobayashiChain) (ne : x ≠ exists_bounded_local_ideal_expansion) (b : ℝ) : val ((configuration_element m x).step b) =
    matrix_scale_bound x.norm b := by
  have hm : paired_integrals_eq_diagonal (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.place_norm_eq_zero_iff).1 h)
  refine Mri_100.step_val_of_tendsto hm (tendsto_pull m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (continuous_at_matrix_scale hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (continuous_at_matrix_scale hd c).tendsto.comp
      ((tendsto_pull_norm hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (step_order_eq_scale_bound m (projective_chain_map_pull hx k) c).symm

structure WeightedFiberEstimate (y : ℕ → configuration_space indexed_three_by_three_matrix) (x : configuration_space prime_measure_index) : Prop where
  chain : x.ProjectiveKobayashiChain
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (configuration_element m x))
  zero : x = exists_bounded_local_ideal_expansion → ∀ k, y k = exists_bounded_local_ideal_expansion

theorem weighted_fiber_estimate_pull (hx : x.ProjectiveKobayashiChain) : WeightedFiberEstimate m (fun k => x.pull k) x :=
  ⟨hx, tendsto_pull m hx, fun h k => by rw [h, pull_configuration_eq_local_expansion]⟩

variable {m} in
theorem WeightedFiberEstimate.tendsto_controlled_product_1 {y : ℕ → configuration_space indexed_three_by_three_matrix} (h : WeightedFiberEstimate m y x) (b : ℝ) :
    Tendsto (fun k => is_term_conditional_prod ((m.F (y k)).step b) ((configuration_element m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = configuration_space.exists_bounded_local_ideal_expansion
  · subst hz
    simp only [h.zero rfl, local_expansion_map_eq, controlled_product_self, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.place_norm_eq_zero_iff).1 e)
  have hm : paired_integrals_eq_diagonal (m.M.Sub Unit) = 1 := m.mass
  refine Mri_100.step_distance_tendsto_zero hm h.tendsto ?_
  have e : (fun c => val ((configuration_element m x).step c)) = fun c => matrix_scale_bound x.norm c :=
    funext (configuration_step_val m h.chain hz)
  rw [e]
  exact (continuous_at_matrix_scale hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem exists_admissible_fiber_permutations {κ : Type} [Finite κ] {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).ProjectiveKobayashiChain)
    {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : admissible_permutation g) : ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix),
      (∀ k, admissible_permutation (h k)) ∧ ∀ i,
          WeightedFiberEstimate m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := exists_common_number_field_extension x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.filtration_chain_convergence (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).ProjectiveKobayashiChain := configuration_chain_closed.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendsto_pull m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).finite_left_continuous_filtration_mono Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = exists_bounded_local_ideal_expansion := ((hx i).1.place_norm_eq_zero_iff).1 (by
    rw [← (hx i).1.norm_move ⟨I₀, hI₀⟩, e, base_configuration_norm_zero])
  simp only [this, pull_configuration_eq_local_expansion, move_base_configuration]

theorem tendsto_matrix_subspace_ratio {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → configuration_space prime_measure_index}
    {y : κ → ℕ → configuration_space indexed_three_by_three_matrix} (h : ∀ i, WeightedFiberEstimate m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => Fin_101.eta_100 (matrix_subspace v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_controlled_product_1 (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (matrix_subspace_distance_le v _ _)) lim

theorem configuration_subspace_estimate {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → configuration_space prime_measure_index)
    (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space prime_measure_index)) (hx : ∀ i, (x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (configuration_element m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := exists_admissible_fiber_permutations m hx hg
  refine tendsto_nhds_unique (tendsto_matrix_subspace_ratio m v ap a) ?_
  refine (tendsto_matrix_subspace_ratio m v (fun i => weighted_fiber_estimate_pull m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => projective_chain_map_pull (hx i) k) (hh k)).symm

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (A A' B B' : L) :
    is_term_conditional_prod (A ⊓ B) (A' ⊓ B') ≤ is_term_conditional_prod A A' + is_term_conditional_prod B B' := by
  have e : is_term_conditional_prod (A' ⊓ B) (A' ⊓ B') ≤ is_term_conditional_prod B B' := by
    rw [inf_comm A', inf_comm A']
    exact controlled_product_inf_le_1 _ _ _
  linarith [symm_rel_triangle (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), controlled_product_inf_le_1 A A' B]

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (A A' B B' : L) :
    is_term_conditional_prod (A ⊔ B) (A' ⊔ B') ≤ is_term_conditional_prod A A' + is_term_conditional_prod B B' := by
  have e : is_term_conditional_prod (A' ⊔ B) (A' ⊔ B') ≤ is_term_conditional_prod B B' := by
    rw [sup_comm A', sup_comm A']
    exact join_contraction _ _ _
  linarith [symm_rel_triangle (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), join_contraction A A' B]

private theorem abs_val_sub_le_controlled_product {L : Type*} [Lattice L] [Con_101 L] (A B : L) : |val A - val B| ≤
    is_term_conditional_prod A B := by
  rw [abs_sub_le_iff, is_term_conditional_prod]
  constructor <;> linarith [val_mono (le_sup_left : A ≤ A ⊔ B), val_mono (le_sup_right : B ≤ A ⊔ B),
    val_mono (inf_le_left : A ⊓ B ≤ A), val_mono (inf_le_right : A ⊓ B ≤ B)]

private theorem tendsto_zero_of_abs_le_add {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem tendsto_controlled_product {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x : configuration_space prime_measure_index // x.ProjectiveKobayashiChain} × ℝ) ι) :
    Tendsto (fun k => is_term_conditional_prod (w.eval (M := m.M.toint_102) (configuration_slice configuration_space.ProjectiveKobayashiChain fun x => m.F (x.pull k)))
      (w.eval (configuration_slice configuration_space.ProjectiveKobayashiChain (configuration_element m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (weighted_fiber_estimate_pull m p.1.2).tendsto_controlled_product_1 p.2
  | bot ι => simp only [SubmoduleExpr.eval, controlled_product_self, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact tendsto_zero_of_abs_le_add (fun _ => controlled_product_nonneg_1 _ _) (fun _ => lattice_inf_bound _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact tendsto_zero_of_abs_le_add (fun _ => controlled_product_nonneg_1 _ _) (fun _ => controlled_product_bound _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun _ => Fin_101.controlled_product_with_indicator_map_le_1 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) (fun _ => Fin_101.controlled_product_map_le t _ _) ih

theorem finite_rank_measure_comparison {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x : configuration_space prime_measure_index // x.ProjectiveKobayashiChain} × ℝ) ι) :
    Tendsto (fun k => Fin_101.eta_100 (M := m.M)
        (w.eval (configuration_slice configuration_space.ProjectiveKobayashiChain fun x => m.F (x.pull k)))) atTop
      (𝓝 (Fin_101.eta_100 (M := m.M) (w.eval (configuration_slice configuration_space.ProjectiveKobayashiChain (configuration_element m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← Fin_101.val_eq_ratio_multiplier, ← Fin_101.val_eq_ratio_multiplier]; exact abs_val_sub_le_controlled_product _ _)) (tendsto_controlled_product m w)

theorem pairing_gram_decomposition {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x x' : configuration_space N}
    (hc : agree_on_finset I x x') : x.norm ^ 2 = pairing_eq_weighted_sum I x x ∧ x.norm * (pairing_eq_weighted_sum I x x' / x.norm) =
        pairing_eq_weighted_sum I x x' ∧
      (pairing_eq_weighted_sum I x x' / x.norm) ^ 2 + √(pairing_eq_weighted_sum I x' x' - (pairing_eq_weighted_sum I x x' / x.norm) ^ 2) ^ 2 =
          pairing_eq_weighted_sum I x' x' := by
  have hA := hc.1.norm_sq_eq_self_pairing
  have hC := hc.2.1.norm_sq_eq_self_pairing
  rw [← Real.sqrt_sq (configuration_space.place_norm_nonneg x), hA]
  exact sqrt_gram_decomposition (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (pairing_cauchy_schwarz hc.1 hc.2.1)

theorem normalized_pull_pairing_tendsto (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (hc : agree_on_finset I x x') :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (pairing_eq_weighted_sum I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = exists_bounded_local_ideal_expansion := (hx.1.place_norm_eq_zero_iff).1 h0
    simp only [pull_configuration_eq_local_expansion, base_configuration_norm_zero, div_zero]
    exact tendsto_const_nhds
  · exact (tendsto_pull_pairing hx hx' hc).div (tendsto_pull_norm hx) h0

private theorem tendsto_valuation_inf {L : Type*} [Lattice L] [Con_101 L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => is_term_conditional_prod (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => is_term_conditional_prod (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_zero_of_abs_le_add (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (abs_val_sub_le_controlled_product _ _)).trans
        (lattice_inf_bound _ _ _ _)) hU hV

theorem configuration_chain_condition : configuration_function_condition configuration_space.ProjectiveKobayashiChain (configuration_element m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := pairing_gram_decomposition hc
  rw [← plane_measure_upper_rectangle, plane_measure_eq_of_equal_moments (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      local_factor (x.pull k).norm (pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x'.pull k) (x'.pull k) -
          (pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := pullbacks_agree_on_coordinates k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := pairing_gram_decomposition hk
    exact m.normal _ _ _ (projective_chain_map_pull hx k) (projective_chain_map_pull hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := normalized_pull_pairing_tendsto hx hx' hc
  have hr' := ((tendsto_pull_pairing hx' hx' (agree_on_finset_refl hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : Mri_100.theta_add_two_smul (configuration_element m x) (configuration_element m x') = plane_measure x.norm (pairing_eq_weighted_sum I x x' / x.norm)
      √(pairing_eq_weighted_sum I x' x' - (pairing_eq_weighted_sum I x x' / x.norm) ^ 2) := by
    refine quadrant_measure_limit (fun k => plane_measure _ _ _) (fun a b => ?_)
      (fun f hf norm_sq_mul_pow_le_sum_of_squares => plane_measure_integral_tendsto (tendsto_pull_norm hx) hq' hr' hf norm_sq_mul_pow_le_sum_of_squares)
    simp only [Mri_100.measure_upper_rectangle_eq_inf, plane_measure_upper_rectangle, ← corner]
    exact tendsto_valuation_inf ((weighted_fiber_estimate_pull m hx).tendsto_controlled_product_1 a) ((weighted_fiber_estimate_pull m hx').tendsto_controlled_product_1 b)
  rw [← law, Mri_100.measure_upper_rectangle_eq_inf]
  rfl

theorem configuration_element_add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain)
    (on : x.FiniteLeftContinuousFiltration I)
    (finset_condition_4 : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : configuration_element m (x.add x') = configuration_element m x ⊞₂ configuration_element m x' := by
  refine tendsto_nhds_unique (tendsto_pull m (configuration_chain_closed.add hx hx' on finset_condition_4 hd)) ?_
  refine ((MetricCone.continuous_pair_add.tendsto _).comp
      ((tendsto_pull m hx).prodMk_nhds (tendsto_pull m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := pull_chain_and_filtration k hx on
  obtain ⟨c', o'⟩ := pull_chain_and_filtration k hx' finset_condition_4
  rw [Function.comp_apply, pull_add_smul, m.add _ _ _ _ c c' o o' (coordinate_functionals_comparison k hd k)]

theorem configuration_chain_compatibility : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain (configuration_element m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_configuration_slice_representation hS
  obtain ⟨w', rfl, hw'⟩ := exists_configuration_slice_representation hT
  obtain ⟨v, wed_100⟩ := SubmoduleExpr.submodule_eq_span_tensors.{0} w w'
  have lim := finite_rank_measure_comparison m v
  simp only [wed_100] at lim
  refine tendsto_nhds_unique lim (((finite_rank_measure_comparison m w).mul (finite_rank_measure_comparison m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset prime_measure_index} (x : configuration_space prime_measure_index) (a : ℝ), x.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration J →
      (m.F (x.pull k)).step a ∈ configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F (prime_measure_index.lie_100 k J) := fun x a hx on =>
    ⟨x.pull k, a, projective_chain_map_pull hx k, (pull_chain_and_filtration k hx on).2, rfl⟩
  exact (m.prod _ _ (coordinate_functionals_comparison k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end Ari_102.MatrixMeasure
