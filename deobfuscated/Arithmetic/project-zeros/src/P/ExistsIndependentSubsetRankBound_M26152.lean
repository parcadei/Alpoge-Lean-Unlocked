module

public import P.CoordinatesOfWeightOperator_M75473
public import P.ProjectionSupportCongr_M71033
public import P.ConfigurationSubspaceAction_M07017
public import P.UniformCriterionIffCongruent_M26108
public import P.FrameMatrixCongr_M64917
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.DistReductionZeroLeZero_M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSums_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem dist_smul_eq_1 (g : residue_coordinate_space) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [Ari_102.NormalizedMeasureAction.smul_eq_left_mul_matrix, Ari_102.NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact (w.A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq a b

private theorem depends_on_residue_reindex_2 {Δ : Type} {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : residue_index_sets_compatible g I I')
    {Z : characteristic_locus → Δ} (int_109 : DependsOn Z (I : Set prime_measure_index)) : DependsOn (prime_power_lift_condition_reindex g Z) (I' : Set prime_measure_index) := by
  obtain ⟨τ, hτ, -, h_loc_2541, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply int_109
  intro n hn
  rw [FiniteMeasureModels.coordinate_perm_symm_apply, FiniteMeasureModels.coordinate_perm_symm_apply]
  apply hω
  rw [← h_loc_2541, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem bounded_and_zero_smul {Γ : Type} {Z : characteristic_locus → Γ} {a : w.A.M.F} (h : PrimeLocalAnalysis.bou_100 Z a ∧ a.mul_volume_ball_le_lintegral_of_circle_average = 0) (c : ℝ≥0) :
    PrimeLocalAnalysis.bou_100 Z (c • a) ∧ (c • a).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [Mri_100.residue_weight_eq_succ, h.2, mul_zero]

private theorem supported_smul_and_projection_eq_zero {I : Finset prime_measure_index} {a : w.A.M.F} (h : supported_on_variables I a ∧ a.mul_volume_ball_le_lintegral_of_circle_average = 0) (c : ℝ≥0) :
    supported_on_variables I (c • a) ∧ (c • a).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  ⟨(supported_box_cone_and_closed I).1.smul c a h.1, by rw [Mri_100.residue_weight_eq_succ, h.2, mul_zero]⟩

private theorem exists_independent_subset_rank_bound {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : characteristic_locus → (Fin N → Γ)) (h_le_5730 : siegel_uniformization_1 X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : characteristic_locus → (Fin N → Γ), siegel_uniformization_1 X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • u i) ((Inv_100.wei_100 fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (joint_iff_marginals_and_independence (E := fun i ω => X₀ ω i)).1 h_le_5730
  have hX₁ : siegel_uniformization_1 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, h_mem_1062, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := h_mem_1062.fin.polynomial_subalgebra_restriction
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, blo_104⟩ := FiniteSetMeasure.exists_pairwise_disjoint_renamings (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have int_109 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have h_le_3757 : ∀ i : Fin N, DependsOn (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set prime_measure_index) :=
    fun i => depends_on_residue_reindex_2 (hσ i) int_109
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => blo_104 (Fin.val_injective.ne hij)
  have hX : siegel_uniformization_1 fun ω (i : Fin N) => prime_power_lift_condition_reindex (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (joint_iff_marginals_and_independence (E := fun (i : Fin N) => prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.prime_power_lift_condition_reindex (σ i), FiniteMeasureModels.independent_of_disjoint_dependencies h_le_3757 hJ'⟩
  have hU' := (joint_iff_marginals_and_independence (E := fun (i : Fin N) => prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, dist_smul_eq_1]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.exists_bihomogeneous_coordinates h_mem_1062 (σ i), ?_⟩
  have hx : ∀ i : Fin N, supported_on_variables (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i =>
    supported_smul_and_projection_eq_zero ⟨residue_model_supported_on_variables fun a => Fin_101.mem_divisor_data_of_generated
      (FiniteMeasureSum_1.FiniteMeasureFamily_1.configuration_subspace_action (hσ i) hw₀ a), (IsRat.g w.exists_bihomogeneous_coordinates h_mem_1062 (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, supported_on_variables (J i) (c i • y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i =>
    supported_smul_and_projection_eq_zero ⟨bou_100.supported_on_of_depends_on (fun g hg => y.fix _ (hU'.1 i) g hg) (h_le_3757 i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := FiniteMeasureSum_1.FiniteMeasureFamily_1.projection_support_congr hJ' hx hx'
  change dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • σ i • u₀)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [MetricCone.dist_smul_smul]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • σ i • u₀)
        (prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem operator_coordinate_weight_le_one (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ scale_threshold β r by unfold scale_threshold; omega)

private theorem finset_sum_character_zero {ι : Type} (s : Finset ι) : prime_power_fiber_scaling_finset_sum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact MetricCone.box_zero_eq_top 0

private theorem admissible_box_scale_estimate {q : ℕ} [NeZero q] (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    (h_loc_21284 : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q) (X : characteristic_locus → (Fin (coordinates_of_weight_operator β r + 1) → ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : siegel_uniformization_1 X) (g : residue_coordinate_space) (hg : prime_power_lift_condition_reindex g X = fun ω => scale_box_equiv q (h_loc_21284 ω)) :
    (admissible_scale_preimage_shear (β := β) y).Y h_loc_21284 = g • (Inv_100.wei_100 fun l => y.smul (operator_coordinate_weight β r l)).Y X := by
  rw [(Inv_100.wei_100 fun l => y.smul (operator_coordinate_weight β r l)).eqv g X hX, hg]
  rfl

theorem weight_index_dimension_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) {q : ℕ} [NeZero q]
    {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((coordinates_of_weight_operator β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((coordinates_of_weight_operator β r : ℝ) + 1) * D + ((coordinates_of_weight_operator β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : cartier_image_condition y R D o) :
    cartier_image_condition (admissible_scale_preimage_shear (β := β) y) (((coordinates_of_weight_operator β r : ℝ) + 1) * (R + δ))
      ((∑ l, (operator_coordinate_weight β r l : ℝ)) * D + ((coordinates_of_weight_operator β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + δ) := by
  intro h_loc_21284 h_loc_6197
  have hX' : siegel_uniformization_1 fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) :=
    uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv _) h_loc_21284 h_loc_6197
  obtain ⟨X, hX, u, hu, hd⟩ := exists_independent_subset_rank_bound h (Nat.succ_pos _) _ hX' (fun l => operator_coordinate_weight β r l) operator_coordinate_weight_le_one
  obtain ⟨g, hg⟩ := siegel_uniformization_1.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have hS0 : (0 : ℝ) < S := by linarith
  have h_loc_20382 : (0 : ℝ) < S₁ := by linarith
  have prime_bound_le : 0 ≤ δ := le_trans (by positivity) hr.inv_scale_le
  have exh_100 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hlo_118 : 0 ≤ R := (hu 0).range.nonneg_of_filtration_level (paired_integrals_unit w.A)
  set n : ℝ := (coordinates_of_weight_operator β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)]
  have h_le_1754 : ((Finset.univ : Finset (Fin (coordinates_of_weight_operator β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (operator_coordinate_weight β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast operator_coordinate_weight_le_one l
  have hc0 : ∀ l, (0 : ℝ) ≤ operator_coordinate_weight β r l := fun l => (operator_coordinate_weight β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_mem_2232 : D ≤ S := by
    have abv_100 : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (coordinates_of_weight_operator β r + 1))).card : ℝ) ≤ S := by
    rw [h_le_1754]; nlinarith
  have h_le_3439 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_loc_20382 h_loc_16387) hr.inv_scale_le
  have h_loc_20888 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, wed_100, h_loc_17015, -⟩ := simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS h_le_3439 hr.inv_le_one_1 Finset.univ hcard
    (u := fun l => operator_coordinate_weight β r l • u l) (R := fun l => (operator_coordinate_weight β r l : ℝ) * R)
    (B := fun l => (operator_coordinate_weight β r l : ℝ) * D) (fun l _ => IsRat.smul w.exists_bihomogeneous_coordinates (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left hlo_118 (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) h_mem_2232
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) h_loc_20888
  have h_mem_1513 : ∑ l, (operator_coordinate_weight β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (operator_coordinate_weight β r l : ℝ) * R ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left hlo_118 (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, h_le_1754]
  have h_le_8856 : 0 ≤ ∑ l, (operator_coordinate_weight β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) hlo_118
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_loc_19600 : 2 * 10 ^ 5 * (∑ l, (operator_coordinate_weight β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (operator_coordinate_weight β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.exists_bihomogeneous_coordinates wed_100 g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [h_le_1754, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left h_loc_19600 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) exh_100)
    nlinarith
  · rw [admissible_box_scale_estimate y h_loc_21284 X hX g hg, dist_smul_eq_1]
    have hN : Real.sqrt ((coordinates_of_weight_operator β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun l => operator_coordinate_weight β r l • u l) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun l => operator_coordinate_weight β r l • u l)
            ((Inv_100.wei_100 fun l => y.smul (operator_coordinate_weight β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add h_loc_17015 hd
      _ = Real.sqrt n * o + δ := by ring

theorem shear_height_data {q : ℕ} [NeZero q] (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) :
    specialized_height_data (admissible_scale_preimage_shear (β := β) y) ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * specialized_height_data y := by
  have hy0 : 0 ≤ specialized_height_data y := by
    unfold specialized_height_data
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q), siegel_uniformization_1 X
  · obtain ⟨h_loc_21284, h_loc_6197⟩ := hex
    have hX' : siegel_uniformization_1 fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) :=
      uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv _) h_loc_21284 h_loc_6197
    have hU := (joint_iff_marginals_and_independence (E := fun l ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l)).1 hX'
    have hx : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
        PrimeLocalAnalysis.bou_100 (fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l)
          (operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) ∧
        (operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      fun l => bounded_and_zero_smul ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
        PrimeLocalAnalysis.bou_100 (fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun l => ⟨fun g _ => pri_109 g, Mri_100.projection_eq_zero_of_galois⟩
    have hb := (bounded_coordinate_family_estimate w.A hU.2 hx hx0).1
    rw [finset_sum_character_zero] at hb
    rw [siegel_value_eq_of_uniformization _ h_loc_21284 h_loc_6197]
    change isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun l => operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) ≤ _
    have h_loc_5629 : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
        dist (operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) 0 ^ 2 ≤ specialized_height_data y ^ 2 := by
      intro l
      have e1 : dist (operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) 0 =
          (operator_coordinate_weight β r l : ℝ) * specialized_height_data y := by
        rw [siegel_value_eq_of_uniformization y _ (hU.1 l), ← MetricCone.gauss_valuation_smul]
        rfl
      rw [e1]
      have h1 : (operator_coordinate_weight β r l : ℝ) ≤ 1 := by exact_mod_cast operator_coordinate_weight_le_one l
      have h2 : (operator_coordinate_weight β r l : ℝ) * specialized_height_data y ≤ specialized_height_data y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (operator_coordinate_weight β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (coordinates_of_weight_operator β r + 1),
        dist (operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) 0 ^ 2 ≤
        ((coordinates_of_weight_operator β r : ℝ) + 1) * specialized_height_data y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), specialized_height_data y ^ 2 := Finset.sum_le_sum fun l _ => h_loc_5629 l
        _ = ((coordinates_of_weight_operator β r : ℝ) + 1) * specialized_height_data y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have form_nonneg_of_mem : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by positivity
    calc isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun l => operator_coordinate_weight β r l • y.Y fun ω => scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l)
        ≤ |dist (prime_power_fiber_scaling_finset_sum Finset.univ fun l => operator_coordinate_weight β r l • y.Y fun ω =>
            scale_box_equiv (Φ := Φ) (β := β) (r := r) q (h_loc_21284 ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((coordinates_of_weight_operator β r : ℝ) + 1) * specialized_height_data y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * specialized_height_data y := by rw [Real.sqrt_mul form_nonneg_of_mem, Real.sqrt_sq hy0]
  · have h0 : specialized_height_data (admissible_scale_preimage_shear (β := β) y) = 0 := by
      unfold specialized_height_data
      simp [hex]
    rw [h0]
    positivity

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSums_2
