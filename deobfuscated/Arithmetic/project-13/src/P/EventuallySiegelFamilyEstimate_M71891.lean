import P.ResidueDerivationData_M13863
import P.ExLeExpMul_M88908
import P.EvalAppendRenameRight_M50171
import P.ExLeExpMul_M95535
import P.ResidueDerivationData_M78082
import P.EventuallySiegelFamilyEstimate_M72616

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w_arith.Pri_100.siegel_estimate_mono {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.eventually_siegel_family_estimate
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
        ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) x (y : A.M.F) (L : characteristic_locus → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L →
        IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) D →
    w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x L → ς ≤ ε → e + s.inu_100 1 ≤ ε → w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε D := by
  filter_upwards [w_arith.Pri_100.exists_uniform_siegel_bound_1 (A := A) (n := n) h₀ 1
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := C₀) (by omega)]
    with s mab_100 lie_representation_subquotient 𝒮 x y L z ς e ε D hx hz hL hy hl h_arg_11528 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (mab_100 𝒮 ς e _ x _ L' hx (lie_representation_subquotient z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.exists_column_choice_for_det_product g)).mono h_arg_11528 he⟩
theorem _root_.w_arith.Pri_100.exists_eventual_arithmetic_bound (C₁ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)]
        (h_loc_7519 : 30 * C₁ + 79 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : characteristic_locus → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.FinitePlacePairing n C₀ ≤ z →
        locus_weight_bound s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (hol_101 ς fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (u p)) ≤ e) →
    (∀ p E, prime_power_residue_family_condition s E L → dist (filtration_level_condition_bounded_filtration_map L (u p)) ((𝒮 p).T.EquivariantPeriodMap j α E) ≤ s.inu_100 1) →
    ς + s.inu_100 1 ≤ ε → e + 4 * s.inu_100 1 ≤ ε → ε ≤ 1 / 2 →
    w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_arg_5657, h_loc_10773⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (C₁ + 1)
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_loc_10773,
    w_arith.Pri_100.exists_integrable_prime_family (n := n) hA h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_siegel_family_estimate (n := n) hA h₀,
    w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_weighted_shift_le n 0 1 (w_arith.Pri_100.le_family_threshold (n : ℝ)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s h_loc_10773 h_le_3629 trace_bound_of_entry_bounds lie_representation_subquotient ⟨_, eval_append_rename_right, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_rat_cast_le_1 hD
        mab_100 hu h_arg_11528 he hε
  clear h_loc_7519 h_arg_5657
  have inu_100 : s.inu_100 (C₁ + 1) ≤ s.inu_100 1 := anti (by omega)
  have hw₀ : 0 ≤ det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := by linarith [hw.half_le_step, hw.pos]
  obtain ⟨w', h_loc_14826, -, h_loc_10644⟩ := h_loc_10773 𝒮 L w _ D u hL.exists_column_choice_for_det_product log_height_rat_cast_le_1 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + s.inu_100 1) (e + 2 * s.inu_100 1) w' (fun p => (𝒮 p).T.EquivariantPeriodMap j α) L :=
    (mab_100.eve_100 h_loc_10644).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_embedding_eq] at h₃
      linarith [dist_triangle (A.map_105 p.1 w') ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map L (u p)))
          ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j α E))]
  have unit : √(n * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ 1 := by
    have h₁ : (w_arith.Pri_100.eval_append_rename_right s) 1 ≤ 1 := by simpa [w_arith.Pri_100.eval_append_rename_right] using eval_append_rename_right (Nat.zero_le 1)
    have h₂ : n * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ n * (w_arith.Pri_100.eval_append_rename_right s) 2 := by gcongr; exact hw.abs_entry_list_prod_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_le_3629 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.interpolation_sq_bound j hj α hα E hE).1,
    (period_map_norm_le _ hj hα hw₀ hE).trans unit,
        ((equivariant_period_map_filtration _ hj hα).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) (lie_representation_subquotient z L hz hL) (by linarith)
    (by linarith [pos 1]) h_loc_14826 lift
  exact trace_bound_of_entry_bounds 𝒮 _ y L z _ _ ε _ (fun p => ⟨(equivariant_period_map_filtration _ hj hα).eqv, period_map_le _ hj hα⟩) hz hL hy hlift h_arg_11528
      (by linarith)
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
