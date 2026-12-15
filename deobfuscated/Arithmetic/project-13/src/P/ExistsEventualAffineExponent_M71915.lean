import P.LocalComponentLifting_M78262

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.ModularMeasures

namespace residue_sum_bound

section Word
variable [w_arith.Pri_100.Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem exists_eventual_affine_exponent (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)]
    (h_loc_7519 : 36 * c + 183 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧
        (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
    ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ)
        (nonpos_of_binary_coordinates : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (w_arith.Pri_100.hom_200 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, bou_100 (exi_114 B.X B.Y) (nonpos_of_binary_coordinates p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2) (3 * D + s.lam ^ C') ∧
        hol_101 (s.inu_100 c) fun p =>
      dist (B.g 6 • A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval θ B (nonpos_of_binary_coordinates p)))) ≤
          3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20 ∧
        isi_100 (exi_148 (differential_coefficient_eval θ B (nonpos_of_binary_coordinates p))) ≤ 3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20) := by
  obtain ⟨C₁, h_arg_5657, pre⟩ := w_arith.Pri_100.theta_bound_of_rational_coordinates hA h₀ (c + 3)
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, proj⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (c + 3)
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    w_arith.Pri_100.eventually_distance_bound_of_rationality (n := n) hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.prime_parameter_ge_seven h₀,
    w_arith.Pri_100.eventually_le_scale_parameter 18 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 1 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 3 m (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scaled_shift_le 5 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s pre proj eventually_distance_bound_of_rationality place_mul_norm_pow_le_one hl tendsto_coeff_sum_smul ht hm blo_104 small
        ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D nonpos_of_binary_coordinates θ hq hq' exists_uniform_residue_bound hz hR hD fix hθ
  clear h_loc_7519 h_arg_5657 h_arg_1518
  have h1 : 1 ≤ s.lam := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_5033 : s.inu_100 (c + 3) ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le (c + 3))
  have h_le_4 : 5 * s.inu_100 (c + 3) ≤ s.inu_100 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨exists_uniform_valuation_bound_of_is_algebraic (by omega), exists_uniform_valuation_bound_of_is_algebraic (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 :=
      hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), exists_uniform_valuation_bound_of_is_algebraic (show c + 1 ≤ c + 2 by omega), exists_uniform_valuation_bound_of_is_algebraic (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendsto_coeff_sum_smul (show 0 ≤ s.lam by linarith),
          pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.projection_entropy_eq_log_add B hq hq'] at exists_uniform_residue_bound
  obtain ⟨v, h_arg_10662, -, h_arg_7459⟩ := pre (fun i => B.g (polynomial_bound_by_sixth_power i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega))) hD exists_uniform_residue_bound hθ
  obtain ⟨u, h_arg_4897, -, h_arg_13869⟩ := proj 𝒮 (fin_110 B.I) v _ _ (fun p => int_109 p.1 (fun i => (polynomial_bound_by_sixth_power i : ℤ))
    (fun i => B.g (polynomial_bound_by_sixth_power i) • nonpos_of_binary_coordinates p) 6 ⊞₂ θ • finite_coordinate_element (𝒮 p).W B.I) (finite_projection_uniformization _).1 h_arg_10662 (by linarith)
        (by linarith)
  have h_loc_8200 : Loc B.box_residue := Loc.prime_power_lift_condition_reindex ⟨_, depends_on_single_prime_index q B.prime_level⟩ _
  obtain ⟨w, h_arg_13371, -, h_arg_12008⟩ := proj 𝒮 B.box_residue u _ _ (fun p => differential_coefficient_eval θ B (nonpos_of_binary_coordinates p)) h_loc_8200 h_arg_4897 (by linarith)
      (by linarith)
  have h_loc_19337 := eventually_distance_bound_of_rationality 𝒮 u _ _ (fun p => differential_coefficient_eval θ B (nonpos_of_binary_coordinates p)) h_arg_4897 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_arg_13371.g hA _).mono (by linarith) (by linarith [step m]),
    (((h_arg_7459.eve_100 h_arg_13869).eve_100 h_arg_12008).eve_100 h_loc_19337).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).exi_102 (B.g (polynomial_bound_by_sixth_power i) • nonpos_of_binary_coordinates p)
  rw [← Lift.sixth_power_filtration_bound B hq hq' (place_mul_norm_pow_le_one p) _ (fix p), EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_finite_coordinate_element,
    EquivariantResidueModel.map_interpolate_filtration_at_int _ (int_cast_injective_of_seven_le (place_mul_norm_pow_le_one p))] at h₂
  have scaled_pair_sum : ∀ g : residue_coordinate_space, dist (A.map_105 p.1 (g • z)) ((𝒮 p).exi_102 (g • nonpos_of_binary_coordinates p)) =
      dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) :=
    fun g => by rw [map_to_residue_field_smul, EquivariantResidueModel.relation_map_smul, _root_.dist_smul]
  simp only [scaled_pair_sum, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [map_to_residue_field_smul, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem residue_error_gluing {m : ℕ} (h : m ≤ n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (c : ℤ) :
    dist_le_of_rare_residue_error p m ∘ homogeneous_gluing_base_change E₁ E₂ c = homogeneous_gluing_base_change (dist_le_of_rare_residue_error p m ∘ E₁) (dist_le_of_rare_residue_error p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), dist_le_of_rare_residue_error p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x :=
      fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, dist_le_of_rare_residue_error]
  funext ω
  simp only [Function.comp, homogeneous_gluing_base_change, hr, map_add, map_mul, map_intCast]

theorem residue_error_reindex {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (hE : Loc E) (hV : Loc V)
    (g : residue_coordinate_space) :
    thi_100 (fun ω => prime_power_lift_condition_reindex g E ω ≠ derivation_residue_set m (prime_power_lift_condition_reindex g V) ω) = thi_100 (fun ω => E ω ≠ derivation_residue_set m V ω) :=
  frame_matrix_reindex_eq g (ResidueSums.loc_map_two hE hV fun e v => e ≠ (v : ZMod m))

theorem residue_distance_bound_2 (h_le_872 : orbit_distance_bound_transfer) {OrbitChartFamily : prime_measure_space_2 p} {lam η : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n lam η) {m : ℕ}
    [NeZero m] {X : characteristic_locus → ZMod m} (hX : siegel_uniformization_1 X) {i : ℕ} (hi : i ≤ n) {x : ReductionCompatible S.W i} (hx : Eqv x)
    {E₀ : characteristic_locus → ZMod (p ^ n)} (h₀ : prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound X)) (r : OrbitChartFamily.M.F) (e : ℝ) : ∃ a : S.W.M.F, bou_100 X a ∧
      ((∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound X) → dist r (S.exi_102 (x.up n E)) ≤ e) → dist r (S.exi_102 a) ≤ e) := by
  have ex : Eqv fun F : characteristic_locus → ZMod (p ^ n) => x (dist_le_of_rare_residue_error p i ∘ F) := hx.comp (residue_map_of_le hi)
  refine ⟨filtration_level_condition_bounded_filtration_map X (x.up n E₀), bounded_filtration_map_mem _ _, fun H => h_le_872 S hX.1 h₀.1.1 (ex.exists_base_coordinates_of_galois_stable_line h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (prime_power_condition_reindex h₀ hX.1 (observable_residual_left X) hg)

variable {W : prime_measure_space_2 p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem compatible_reduction_gluing {j : ℕ} {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (v : Fin 3) :
    bou_100 (exi_114 E E₂) (y (homogeneous_gluing_base_change E E₂ ((polynomial_bound_by_sixth_power v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  exists_uniform_witt_bound_1 ((hy.exists_base_coordinates_of_galois_stable_line (uniformization_shear_3 hE _).exists_level_three_translate).mono fun ω ω' h => by
      simp only [homogeneous_gluing_base_change, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (residue_map_of_le (Nat.le_succ j))).exists_base_coordinates_of_galois_stable_line hE.snd).mono (ModularMeasure_3.coordinate_pair_relation _ _))

theorem reduction_term_smul_invariant (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E₂)) (g : residue_coordinate_space) :
    g • reduction_comparison_term θ y y' E E₂ = reduction_comparison_term θ y y' (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g E₂) := by
  rw [reduction_comparison_term, reduction_comparison_term, weighted_triple_invariant hp hE.1 (compatible_reduction_gluing hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_box_add, hy g _ (uniformization_shear_3 hE _).exists_level_three_translate, (hy'.comp (residue_map_of_le (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem integral_polynomial_extension_lemma (h_loc_531 : admissible_pair_residue_condition) (B : Box q q') (hs : CommonModulusApproximation_1 s (p ^ n) q q')
    (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : ReductionCompatible W (j + 1)} {y' : ReductionCompatible W j} (hy : Eqv y) (hy' : Eqv y')
    {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.X) → dist a (y.up n E) ≤ 2 * e)
    (ha' : ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (period_pairing_add_left_1 : bou_100 B.X a) (hfa' : bou_100 B.Y a') {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    (h_loc_16937 : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.box_residue) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : residue_coordinate_space) (E₂ : characteristic_locus → ZMod (p ^ n)), prime_power_lift_condition_reindex g B.box_residue = B.box_residue ∧ siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex g E) E₂) ∧
      Indep B.Y (exi_114 (prime_power_lift_condition_reindex g E) B.box_residue) ∧ Indep E₂ (exi_114 (prime_power_lift_condition_reindex g E) B.box_residue) ∧
      dist (differential_coefficient_eval θ B (a ⊞₂ a')) (reduction_comparison_term θ y y' (dist_le_of_rare_residue_error p (j + 1) ∘ prime_power_lift_condition_reindex g E) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂)) ≤
          12 * e := by
  have h_loc_7277 := hs.uniformization_of_vector_action B 6
  obtain ⟨g, hg, hi₁⟩ := h_loc_531 (T := complex_vector_action B 6) (Z := B.Y) (E := E) h_loc_7277.alg_100 hE.1
  obtain ⟨H, hH, h_loc_2757⟩ := hs.exists_invariant_lift_mod_submodule B.Y h_loc_7277.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h_loc_531 (T := B.Y) (Z := exi_114 (prime_power_lift_condition_reindex g E) (complex_vector_action B 6)) (E := H) hi₁.symm hH.1
  set E₁ := prime_power_lift_condition_reindex g E
  set E₂ := prime_power_lift_condition_reindex g₂ H
  have h_loc_12332 : Indep E₂ (exi_114 E₁ (complex_vector_action B 6)) := ModularMeasure_3.indep_of_observable_left hi₂ (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)
  have h_loc_17661 : siegel_uniformization_1 (exi_114 E₁ E₂) :=
    uniform_pair_iff.2 ⟨hE.prime_power_lift_condition_reindex g, hH.prime_power_lift_condition_reindex g₂,
        (ModularMeasure_3.indep_of_observable_relation h_loc_12332 (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)).symm⟩
  have local_data := hs.local_residual_bound B
  have h_loc_8200 : Loc (exists_uniform_adjoint_residual_bound (complex_vector_action B 6)) := h_loc_7277.exists_level_three_translate.1.smooth_curve_pair_function (observable_residual_left _)
  have h₁ : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (complex_vector_action B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := residue_error_reindex hE.1 h_loc_8200 g
    rw [show prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound (complex_vector_action B 6)) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g (complex_vector_action B 6)) from rfl, show prime_power_lift_condition_reindex g (complex_vector_action B 6) =
        complex_vector_action B 6 from hg] at this
    exact this.trans_le h_loc_16937
  have h₂ : thi_100 (fun ω => E₂ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := residue_error_reindex hH.1 local_data g₂
    rw [show prime_power_lift_condition_reindex g₂ (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h_loc_2757
  have share := hs.share
  have eventually_eq_of_equal_invariants : 0 ≤ s.J⁻¹ ^ 5 := hs.exception_bound_nonneg
  have h_loc_2218 : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) := ⟨hH.prime_power_lift_condition_reindex g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have specialize_coefficients : Eqv fun F : characteristic_locus → ZMod (p ^ n) => y (dist_le_of_rare_residue_error p (j + 1) ∘ F) := hy.comp (residue_map_of_le hjn)
  have label : ∀ v : Fin 3, dist (B.g (polynomial_bound_by_sixth_power v) • (a ⊞₂ a'))
      (y (homogeneous_gluing_base_change (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂) ((polynomial_bound_by_sixth_power v : ℤ) - 6)) ⊞₂ y'.up (j + 1)
          (dist_le_of_rare_residue_error p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := homogeneous_gluing_base_change E₁ E₂ ((polynomial_bound_by_sixth_power v : ℤ) - 6)
    have hF : prime_power_residue_family_condition s F (exists_uniform_adjoint_residual_bound (complex_vector_action B (polynomial_bound_by_sixth_power v))) := by
      refine ⟨(uniformization_shear_3 h_loc_17661 _).exists_level_three_translate, ?_⟩
      refine (ModularMeasure_3.measure_le_add_of_cover (ModularMeasure_3.measure_or_le (ModularMeasure_3.measure_or_le h₁ h₂)
          (hs.measure_lift_add_error_le B le_rfl))
        (hs.measure_lift_add_error_le B (polynomial_bound_le_six v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, derivation_residue_set] at e₁ e₂ ⊢
      simp only [F, homogeneous_gluing_base_change, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.residual_bound_reindex B hF)
    have hu : siegel_uniformization_1 (prime_power_lift_condition_reindex (B.g (polynomial_bound_by_sixth_power v))⁻¹ F) := hF.1.prime_power_lift_condition_reindex _
    rw [← _root_.dist_smul (B.g (polynomial_bound_by_sixth_power v)), specialize_coefficients _ _ hu, reindex_inv_cancel_1] at back
    rw [smul_box_add, hfa' _ (B.directional_valuation _), ← residue_error_gluing hjn]
    have up' : y'.up (j + 1) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [ReductionCompatible.up]
      congr 1
      funext ω
      exact residue_residue (Nat.le_succ j) hjn _
    rw [up']
    exact (dist_translate_scaled_sum _ _ _ _).trans (by linarith [ha' E₂ h_loc_2218])
  have h_loc_10475 : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂)) :=
      weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair hjn hjn h_loc_17661
  have aut_fixes_algebra_map : ∀ v : Fin 3, bou_100 (exi_114 B.X B.Y) (B.g (polynomial_bound_by_sixth_power v) • (a ⊞₂ a')) := fun v =>
    parameter_set_smul B (exists_uniform_witt_bound_1 (period_pairing_add_left_1.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))
        (hfa'.mono (ModularMeasure_3.coordinate_pair_relation _ _))) _
  refine ⟨g, E₂, hg, h_loc_17661, hi₁.symm, h_loc_12332, ?_⟩
  have exists_eval_growth_lipschitz := dist_weighted_triple_le_sum hp (B.eventually_norm_sub_fderiv_le_second_variable hs.two hs.neg_eq_of_pairing_le_neg_two).1 h_loc_10475.1 aut_fixes_algebra_map (compatible_reduction_gluing hy hy' h_loc_10475) θ
  simp only [Fin.sum_univ_three] at exists_eval_growth_lipschitz
  exact exists_eval_growth_lipschitz.trans (by linarith [label 0, label 1, label 2])

end Prime
end residue_sum_bound
open residue_sum_bound

theorem residue_sum_bound_of_modular_reduction (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_5958 : admissible_pair_residue_condition)
    (h_arg_3546 : orbit_distance_bound_transfer) : residue_sum_bound := by
  intro K A d C n acc s hn hlo_156 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ wed_100 hv' hR hD he
      heqv h_loc_11894
    hX hY
  obtain ⟨C₁, rfl, box⟩ := w_arith.Pri_100.eventually_exists_rat_combination (C₀ := 10) hA le_rfl 2
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, rfl, linear_coeff_smul_expansion⟩ := exists_eventual_affine_exponent (n := n) (C₀ := 10) hA le_rfl 2
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨box, linear_coeff_smul_expansion, sizes, place_mul_norm_pow_le_one, hl, ht, blo_104, small, -, -, pos, anti⟩ :=
      w_arith.Pri_100.eventually_iff_affine_relations.1
    (box.and <| linear_coeff_smul_expansion.and <| (w_arith.Pri_100.prime_power_vanishing_estimate n le_rfl).and <|
        (w_arith.Pri_100.prime_parameter_ge_seven le_rfl).and <|
      (w_arith.Pri_100.eventually_le_scale_parameter 3 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))).and <|
      (w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))).and <|
      (w_arith.Pri_100.eventually_mul_pow_le_scale 3 8 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
          (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))).and <|
      (w_arith.Pri_100.eventually_scaled_shift_le 2 0 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))).and w_arith.Pri_100.eventually_pos_and_antitone)
          s adm.ok
  obtain ⟨-, -, -, -, -, -, exists_affine_lie_morphism, exh_100⟩ := h_arg_8180 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : TupleClosureAxioms 10 s.J, CommonModulusApproximation_1 s (((p.1 : ℕ)) ^ n) (s.hom_100 n 10 k) (s.hom_100 n 10 1) :=
      fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.two_le_homogeneous_vanishing_bound s n 10 k
  have neg_eq_of_pairing_le_neg_two := Sc.two_le_homogeneous_vanishing_bound s n 10 1
  have uXY := B.eventually_norm_sub_fderiv_le_second_variable two neg_eq_of_pairing_le_neg_two
  have hat : ∀ p : TupleClosureAxioms 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).exception_bound_nonneg]
  have mono : Monotone fun i => (s.hom_100 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := exists_affine_lie_morphism i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.hom_100 n 10 i).cast_nonneg (α := ℝ)]
  have hle_124 : 0 ≤ Real.log (size n s 0) :=
      Real.log_nonneg (by exact_mod_cast (Sc.two_le_homogeneous_vanishing_bound s n 10 _).trans' one_le_two)
  have exists_uniform_residue_bound : Real.log (s.hom_100 n 10 k) + Real.log (s.hom_100 n 10 1) ≤ w_arith.Pri_100.hom_200 s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.hom_100 n 10 k; exact_mod_cast (show 0 < s.hom_100 n 10
                                     k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.hom_100 n 10 1; exact_mod_cast (show 0 < s.hom_100 n 10
                                     1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have exists_common_valuation_denominator : ∀ p : TupleClosureAxioms 10 s.J, ∃ a : (𝒮 p).W.M.F, bou_100 B.X a ∧ ((∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.X) →
      dist (A.map_105 p.1 v) ((𝒮 p).exi_102 ((y p).up n E)) ≤ e) → dist (A.map_105 p.1 v) ((𝒮 p).exi_102 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_loc_16118, hpr⟩ := (sz p).lie_representation_subquotient B.X uXY.exists_level_three_translate
    exact residue_distance_bound_2 h_arg_3546 (𝒮 p) uXY.exists_level_three_translate hjn (heqv p).1
        ⟨h_loc_16118, hpr.trans (by linarith [(sz p).share, (sz p).exception_bound_nonneg])⟩ _ e
  have fixes_ad_kernel : ∀ p : TupleClosureAxioms 10 s.J, ∃ a : (𝒮 p).W.M.F, bou_100 B.Y a ∧ ((∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) →
      dist (A.map_105 p.1 v') ((𝒮 p).exi_102 ((y' p).up n E)) ≤ e) → dist (A.map_105 p.1 v') ((𝒮 p).exi_102 a) ≤
          e) := fun p => by
    obtain ⟨E₀, h_loc_16118, hpr⟩ := (sz p).exists_invariant_lift_mod_submodule B.Y uXY.snd
    exact residue_distance_bound_2 h_arg_3546 (𝒮 p) uXY.snd hj.le (heqv p).2
        ⟨h_loc_16118, hpr.trans (by linarith [(sz p).share, (sz p).exception_bound_nonneg])⟩ _ e
  choose a fa nonarchimedean_sum_le_one_mul using exists_common_valuation_denominator
  choose a' fa' na' using fixes_ad_kernel
  have finite_of_separating_valuations : ∀ p, bou_100 (exi_114 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    exists_uniform_witt_bound_1 ((fa p).mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)) ((fa' p).mono (ModularMeasure_3.coordinate_pair_relation _ _))
  have exists_square_decomposition_of_quartic : 9 ≤ s.lam ^ 2 := by nlinarith
  have continuous_derivative_bound_3 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, h_arg_12163, -, h_arg_3181⟩ := box v v' R R D D wed_100 hv' (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨w, h_arg_13371, h_arg_11906⟩ := linear_coeff_smul_expansion 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two neg_eq_of_pairing_le_neg_two exists_uniform_residue_bound h_arg_12163 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) finite_of_separating_valuations hθ
  have lt := one_le_pow₀ (n := 2) ht
  have polynomial_continuity_2 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval θ B (a p ⊞₂ a' p)),
      (h_arg_13371.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith
          [pow_succ s.lam 8,
              mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]),
                  fun p => bounded_filtration_map_mem _ _, (((h_arg_3181.eve_100 h_arg_11906).eve_100 hX).eve_100 hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h_le_3396 : s.inu_100 2 ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le 2)
  have derivation_eq_on_transcendence_basis : dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [EquivariantResidueModel.map_pair_add]
    linarith [dist_triangle (A.map_105 p.1 z) (A.map_105 p.1 v ⊞₂ A.map_105 p.1 v')
        ((𝒮 p).exi_102 (a p) ⊞₂ (𝒮 p).exi_102 (a' p)),
      dist_translate_scaled_sum (A.map_105 p.1 v) (A.map_105 p.1 v') ((𝒮 p).exi_102 (a p)) ((𝒮 p).exi_102 (a' p)), nonarchimedean_sum_le_one_mul p hx,
          na' p hy]
  have h_le_1393 := (h_loc_11894 p)
  have bounded_aeval_int : ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← EquivariantResidueModel.dist_embedding_eq (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).exi_102 (a p)) ((𝒮 p).exi_102 ((y p).up n E)) (A.map_105 p.1 v),
        hx E hE, nonarchimedean_sum_le_one_mul p hx,
      dist_comm (A.map_105 p.1 v) ((𝒮 p).exi_102 (a p))]
  have mixed_anticommute : ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← EquivariantResidueModel.dist_embedding_eq (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).exi_102 (a' p)) ((𝒮 p).exi_102 ((y' p).up n E)) (A.map_105 p.1 v'),
        hy E hE, na' p hy,
      dist_comm (A.map_105 p.1 v') ((𝒮 p).exi_102 (a' p))]
  have mab_100 := fun E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n) => integral_polynomial_extension_lemma (E := E) h_arg_5958 B (sz p)
      (place_mul_norm_pow_le_one p) hj (θ := θ) (heqv p).1 (heqv p).2 bounded_aeval_int mixed_anticommute (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' hle_121 => ?_, fun E hE hpr => ?_⟩
  · rw [map_to_residue_field_smul]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, h_loc_16118, hpr⟩ := (sz p).lie_representation_subquotient (complex_vector_action B 6) ((sz p).uniformization_of_vector_action B 6).exists_level_three_translate
    obtain ⟨g, E₂, -, h_loc_10475, -, -, hn⟩ := mab_100 E₀ h_loc_16118 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := siegel_uniformization_1.weight_three_modular_form_comparison (weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair hjn hjn h_loc_10475) hle_121
    rw [← reduction_term_smul_invariant (place_mul_norm_pow_le_one p) θ (heqv p).1 (heqv p).2 (weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair hjn hjn h_loc_10475),
        (kernel_projector_smul _ _).1]
    linarith [projector_value_le_add_dist (reduction_comparison_term θ (y p) (y' p) (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ prime_power_lift_condition_reindex g E₀)
        (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ E₂))
      (differential_coefficient_eval θ B (a p ⊞₂ a' p)), dist_comm (reduction_comparison_term θ (y p) (y' p) (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ prime_power_lift_condition_reindex g E₀)
               (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ E₂))
      (differential_coefficient_eval θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, h_loc_10475, iY, h_loc_12332, hn⟩ := mab_100 E hE hpr
    have signed_trivariate_family := weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair hjn hjn h_loc_10475
    have hu : bou_100 (exi_114 B.Y (complex_vector_action B 6)) (differential_coefficient_eval θ B (a p ⊞₂ a' p)) := by
      have : bou_100 (fin_110 B.I) (differential_coefficient_eval θ B (a p ⊞₂ a' p)) := by
        rw [Lift.sixth_power_filtration_bound B two neg_eq_of_pairing_le_neg_two (place_mul_norm_pow_le_one p) θ (finite_of_separating_valuations p)]
        exact bounded_filtration_map_mem _ _
      exact this.mono (ModularMeasure_3.observable_relation_trans (B.trace_bound_observable_of_projection two neg_eq_of_pairing_le_neg_two).2 (trace_bound_composition B 6))
    have hc := (bounded_parameter_combination (place_mul_norm_pow_le_one p) signed_trivariate_family.1 (compatible_reduction_gluing (heqv p).1 (heqv p).2 signed_trivariate_family) θ).mono
      (ModularMeasure_3.observable_relation_pair_1 (ModularMeasure_3.coordinate_pair_relation _ _) (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))
    have h_loc_10196 := bounded_filtration_map_eq iY (ModularMeasure_3.coordinate_pair_relation _ _) hu
    have h_loc_4628 := bounded_filtration_map_eq (E := dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ prime_power_lift_condition_reindex g E) (V := dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ E₂)
        (ModularMeasure_3.indep_of_observable_left h_loc_12332 fun ω ω' h => congrArg (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have finite_prime_condition_of_max_valuation_diff : Eqv fun F : characteristic_locus → ZMod ((p.1 : ℕ) ^ n) => y₄ p (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ F) :=
        (h_loc_11894 p).1.comp (residue_map_of_le hjn)
    have key : dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval θ B (a p ⊞₂ a' p))) (y₄ p (dist_le_of_rare_residue_error (p.1 : ℕ) (j + 1) ∘ prime_power_lift_condition_reindex g E)) ≤
        12 * e := by
      rw [(h_loc_11894 p).2 _ _ signed_trivariate_family, ← h_loc_10196, reduction_comparison_term, ← h_loc_4628]
      exact (dist_filtration_map_le_1 _ _ _).trans hn
    rw [← _root_.dist_smul g, bounded_filtration_map_mem _ _ g hg]
    exact (finite_prime_condition_of_max_valuation_diff g E hE).symm ▸ key
end w_arith.E.PrimePowerResidues
