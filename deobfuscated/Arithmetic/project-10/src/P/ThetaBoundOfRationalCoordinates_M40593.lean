module
public import P.DistNormalizedEqAbsShift_M98400
public import P.EvalAppendRenameRight_M50171
public import P.PrimeParameterGeSeven_M34459
public import P.ParameterCornerBound_M07574

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Lift
variable [w_arith.Pri_100.Ari_100]
open MetricCone
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
end Shadow
theorem _root_.w_arith.Pri_100.scale_le_twice {s : Sc} (h : 0 ≤ s.lam) : (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := sq_nonneg _
  rw [nonnegative_scale_1, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}
theorem _root_.w_arith.Pri_100.theta_bound_of_rational_coordinates (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 6 * c + 27 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset prime_measure_index) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (fin_110 I) ≤ (w_arith.Pri_100.hom_200 s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      isi_100 w ≤ ∑ v, isi_100 (y v) + 2 * s.lam * √(H (fin_110 I)) + 8 ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.map_105 p.1 w) (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6 ⊞₂
          θ • finite_coordinate_element (A.res p.1) I) ≤ ∑ v, dist (A.map_105 p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, h_arg_5657, log_height_ratio_le⟩ := w_arith.Pri_100.uniform_box_prime_estimate hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, neg⟩ := w_arith.Pri_100.normalized_prime_estimate hA (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₃, h_arg_767, box⟩ := w_arith.Pri_100.eventually_exists_rat_combination hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [log_height_ratio_le,
    neg,
    box,
    w_arith.Pri_100.eventually_le_scale_parameter 18 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 1 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 2 m (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scaled_shift_le 2 1 (c + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scaled_shift_le 2 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone] with s log_height_ratio_le neg box hl tendsto_coeff_sum_smul hm blo_104 h_loc_23411 h_loc_2265 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h_loc_7519 h_arg_5657 h_arg_1518 h_arg_767
  have h1 : 1 ≤ s.lam := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_5033 : ∀ a, s.inu_100 a ≤ 1 := fun a => by simpa [Sc.inu_100] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have theta_pair_condition : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul blo_104 blo_104 (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_arg_7462, h_arg_11337⟩ := log_height_ratio_le y R D hy (hR.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega))) hD
  obtain ⟨n₀, h_arg_4551, uniformized_family_estimate⟩ := neg I hI
  have h_loc_16385 : IsRat d (θ • n₀) (2 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2) (2 * s.lam ^ m) := by
    refine (h_arg_4551.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h_le_4879 : dist (θ • n₀) (θ • finite_coordinate_element A.toNormalizedMeasureAction I) ≤ 1 := by
    rw [MetricCone.dist_smul_smul]
    rw [pow_one] at h_loc_23411
    exact le_trans (by gcongr) (h_loc_23411.trans (h_le_5033 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨exists_uniform_valuation_bound_of_is_algebraic (by omega), exists_uniform_valuation_bound_of_is_algebraic (by omega), by positivity⟩
  obtain ⟨w, h_arg_13371, h_arg_8608, h_arg_12008⟩ := box h (θ • n₀) _ _ _ _ rat h_loc_16385
    (by linarith [step c, exists_uniform_valuation_bound_of_is_algebraic (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, exists_uniform_valuation_bound_of_is_algebraic (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, h_arg_13371.mono (by linarith) (by linarith [step m]), ?_, (h_arg_11337.eve_100 h_arg_12008).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have valuation_neg_1 : isi_100 (finite_coordinate_element A.toNormalizedMeasureAction I) = √(H (fin_110 I)) := by
      rw [← (finite_coordinate_integrable_and_norm_sq (W := A.toNormalizedMeasureAction) I).2, Real.sqrt_sq (matrix_norm_nonneg _)]
    have h_le_4597 : isi_100 (θ • finite_coordinate_element A.toNormalizedMeasureAction I) ≤ 2 * s.lam * √(H (fin_110 I)) := by
      rw [gauss_valuation_smul, valuation_neg_1]
      gcongr
    have := dist_translate_scaled_sum h (θ • n₀) 0 0
    rw [box_zero_eq_top] at this
    unfold isi_100 at h_arg_7462 h_le_4597 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • finite_coordinate_element A.toNormalizedMeasureAction I) 0, h_le_5033 (c + 3)]
  · rw [pow_zero, mul_one] at h_loc_2265
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (dist_map_to_residue_field_le p.1 _ _).trans h_le_4879
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2 p.1 θ (finite_coordinate_element _ I), restrict_coordinate_element] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_translate_scaled_sum _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [h_le_5033 (c + 3)]
end Ari_102.PrimeLocalAnalysis.Lift
