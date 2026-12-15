module
public import P.EstimateOfSingleDepthWeight_M84529

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace ExtendedMatrixNorm
open Con_101
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M N : Fin_101.{0} K}

section Hom
variable (φ : M.toint_102.Hom N.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
include hφ

theorem holds_of_eventually_generic (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.hom_apply_fiber φ hφ _

theorem square_corner_bounds_translate_1 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.coefficient_bound_invariant_1 φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [holds_of_eventually_generic φ hφ]
  exact (controlled_product_le_of_monotone_val_preserving (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem backward_orbit_weight_map (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).backward_orbit_weight_1 Λ f s (Fin_101.map_mem_cone_of_maps_generators φ hφ z) = 𝔟.backward_orbit_weight_1 Λ f s z := by
  have e : Λ.Q f • Fin_101.map_mem_cone_of_maps_generators φ hφ z = Fin_101.map_mem_cone_of_maps_generators φ hφ (Λ.Q f • z) := (Mri_100.filtration_map_smul_1 _ _ _ _ _).symm
  simp only [SaturatedSiegelFamilyData.backward_orbit_weight_1, e]
  rw [SaturatedSiegelFamilyData.depth_weight_map (by rw [det_projective_point_matrix]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section h_arg_11298
variable [DecidableEq K]

theorem one_point_map_smul (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def semilinear_degree_transfer (Λ : ThresholdIndexedPath K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem specialization_eq_one_point_map (f : ℕ) (s : OnePoint K) :
    Λ.coordinate_derivative_of_simple_root f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [ThresholdIndexedPath.coordinate_derivative_of_simple_root, RingHom.coe_pow]; rfl

theorem specialization_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.coordinate_derivative_of_simple_root f (γ • s) = semilinear_degree_transfer Λ f γ • Λ.coordinate_derivative_of_simple_root f s := by
  rw [specialization_eq_one_point_map, specialization_eq_one_point_map]
  exact OnePoint.map_smul _ γ s

theorem mobius_transform_at (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) :
    (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_smul_projective_repr (semilinear_degree_transfer Λ f γ) (Λ.coordinate_derivative_of_simple_root f s)
  simp only [SaturatedSiegelFamilyData.at]
  rw [SaturatedSiegelFamilyData.finite_fiber_matrix_action, e, SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ hc, specialization_smul]

theorem square_corner_bounds_mobius (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ}
    (h : SquareCornerBounds Λ x f 𝔟 ε) : SquareCornerBounds Λ (fun s => x (γ • s)) f (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)) ε :=
  ⟨(𝔟.mobius_preserves_coefficient_bound _).2.1.2 h.1, fun s => by rw [mobius_transform_at]; exact h.2 _⟩

omit [DecidableEq K] in
theorem exists_smul_projective_row {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (field_range_le_of_ratios_generate s).1 + r 1 * (field_range_le_of_ratios_generate s).2 = 0) :
    ∃ a : K, r = a • projective_point_matrix s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [field_range_le_of_ratios_generate] at h
    fin_cases i <;> simp [projective_point_matrix, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [field_range_le_of_ratios_generate] at h
    fin_cases i <;> simp [projective_point_matrix]
    linear_combination h

theorem depth_weight_action_invariant (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (s : OnePoint K) (z : M.F) :
    (𝔟.exists_polynomial_mobius_transform γ).estimate_of_single_depth_weight (projective_point_matrix s) z = 𝔟.estimate_of_single_depth_weight (projective_point_matrix (γ • s)) z := by
  obtain ⟨c, -, e⟩ := exists_smul_projective_repr γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (projective_row_vanishes_iff (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (projective_point_matrix t).det ≠ 0 := fun t => by simp [det_projective_point_matrix]
  obtain ⟨a, ha⟩ := exists_smul_projective_row (r := (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination projective_point_matrix (γ • s) 0 0 * e.1 + projective_point_matrix (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, det_projective_point_matrix, one_mul]; exact γ.det_ne_zero
  rw [← SaturatedSiegelFamilyData.estimate_invariant (hn s) _ hd ha, SaturatedSiegelFamilyData.depth_weight_mobius_action (hn _)]

theorem backward_orbit_weight_transfer (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)).backward_orbit_weight_1 Λ f s z = 𝔟.backward_orbit_weight_1 Λ f (γ • s) z := by
  simp only [SaturatedSiegelFamilyData.backward_orbit_weight_1]
  rw [depth_weight_action_invariant, specialization_smul]
end h_arg_11298

theorem pull_at (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [SaturatedSiegelFamilyData.at]
  rw [SaturatedSiegelFamilyData.period_pair_map_eq _ _ _ (one_point_factor_ne_zero _), ← ThresholdIndexedPath.frobenius_projective_coordinates, ThresholdIndexedPath.specialization_up_1]

theorem at_succ (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.coordinate_derivative_of_simple_root 1 s) := by
  rcases s with _ | a <;> rfl

theorem square_corner_bounds_of_form {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_invariants_and_degree Λ).2.1.2 h.1, fun s => by rw [pull_at]; exact h.2 _⟩

theorem square_corner_bound_shift {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ (fun s => x (Λ.coordinate_derivative_of_simple_root 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [at_succ]; exact h.2 _⟩

theorem backward_weight_smul (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).backward_orbit_weight_1 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.backward_orbit_weight_1 Λ f (Λ.up 1 s) z := by
  simp only [SaturatedSiegelFamilyData.backward_orbit_weight_1]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, SaturatedSiegelFamilyData.coordinate_derivation_estimates, ← ThresholdIndexedPath.specialization_up_1, mul_div_assoc]

theorem mul_div_degree_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [ThresholdIndexedPath.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem coefficient_bound_le_mul {x : IterateGrowthBounds Λ M} {y : IterateGrowthBounds Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, SquareCornerBounds Λ x.1 f 𝔟 ε → ∃ g 𝔠, SquareCornerBounds Λ y.1 g 𝔠 ε ∧ a * (𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g) ≤ b * (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f)) :
    a * y.coefficient_bound_of_algebraic_independence ≤ b * x.coefficient_bound_of_algebraic_independence := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold IterateGrowthBounds.coefficient_bound_of_algebraic_independence
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem index_le_of_coeff_not_dvd {x : IterateGrowthBounds Λ M} {y : IterateGrowthBounds Λ N}
    (h : ∀ ε f 𝔟, SquareCornerBounds Λ x.1 f 𝔟 ε → ∃ 𝔠, SquareCornerBounds Λ y.1 f 𝔠 ε ∧ 𝔠.coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence) : y.coefficient_bound_of_algebraic_independence ≤ x.coefficient_bound_of_algebraic_independence := by
  simpa using coefficient_bound_le_mul (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem generator_bound_mono_1 {c c' : IterateGrowthBounds Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(is_term_conditional_prod x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(is_term_conditional_prod x y))
    (h : ∀ f 𝔟 h, c (IterateGrowthBounds.gen Λ f 𝔟 h) ≤ c' (IterateGrowthBounds.gen Λ f 𝔟 h)) (x : IterateGrowthBounds Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := IterateGrowthBounds.exists_simultaneous_small_products x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (IterateGrowthBounds.gen Λ f 𝔞 ha) x
  rw [controlled_product_with_indicator_comm] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (IterateGrowthBounds.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem generator_weight_eq {F : IterateGrowthBounds Λ M → IterateGrowthBounds Λ N} (hF : Monotone F) (wed_100 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F (IterateGrowthBounds.gen Λ f 𝔟 h)) = k * 𝔟.backward_orbit_weight_1 Λ f s z) (x : IterateGrowthBounds Λ M) :
    IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F x) = k * IterateGrowthBounds.estimate_of_single_depth_weight s z x := by
  have l₁ : ∀ x y, IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F x) - IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F y) ≤ isi_100 z' * √(is_term_conditional_prod x y) := fun x y =>
    (IterateGrowthBounds.weight_sub_le_bilinear s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (controlled_product_le_of_monotone_val_preserving hF wed_100 x y)) (matrix_norm_nonneg _))
  have l₂ : ∀ x y : IterateGrowthBounds Λ M, k * IterateGrowthBounds.estimate_of_single_depth_weight s z x - k * IterateGrowthBounds.estimate_of_single_depth_weight s z y ≤ k * isi_100 z * √(is_term_conditional_prod x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (IterateGrowthBounds.weight_sub_le_bilinear s z x y) hk
  have e : ∀ f 𝔟 h, IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F (IterateGrowthBounds.gen Λ f 𝔟 h)) = k * IterateGrowthBounds.estimate_of_single_depth_weight s z (IterateGrowthBounds.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, IterateGrowthBounds.single_depth_weight_gen]
  have n₁ := matrix_norm_nonneg z'
  have n₂ := mul_nonneg hk (matrix_norm_nonneg z)
  exact le_antisymm (generator_bound_mono_1 n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (generator_bound_mono_1 n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section MeasurePreservingSubmoduleMap
variable (d : Fin_101.MeasurePreservingSubmoduleMap M N)

omit [Infinite K] in
theorem controlled_product_transfer_le (A B : M.Sub Unit) : is_term_conditional_prod (d.transfer_invariant_valuation_predicate Unit A) (d.transfer_invariant_valuation_predicate Unit B) ≤ is_term_conditional_prod A B :=
  controlled_product_le_of_monotone_val_preserving (d.transfer_invariant_valuation_predicate Unit).monotone (d.rank_transport_eq Unit) A B

omit [Infinite K] in
private theorem specialization_injective_1 (f : ℕ) : Function.Injective (Λ.coordinate_derivative_of_simple_root f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendsto_valuation_cofinite {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (f : ℕ) :
    Tendsto (fun s => is_term_conditional_prod ((𝔟.siegel_value_le_of_polynomial_map d).at Λ f s) (d.transfer_invariant_valuation_predicate Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.controlled_indicator_product_1 d h).2.2.2.comp (specialization_injective_1 f).tendsto_cofinite

theorem indicator_weight_tendsto_zero (x : IterateGrowthBounds Λ M) :
    ∃ c : IterateGrowthBounds Λ N, Tendsto (fun s => is_term_conditional_prod (c.1 s) (d.transfer_invariant_valuation_predicate Unit (x.1 s))) cofinite (𝓝 0) := by
  refine IterateGrowthBounds.exists_generic_evaluation fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨IterateGrowthBounds.gen Λ f (𝔟.siegel_value_le_of_polynomial_map d) (𝔟.controlled_indicator_product_1 d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_valuation_cofinite (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := controlled_product_transfer_le d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [controlled_product_with_indicator_comm] at h₂
  calc is_term_conditional_prod ((𝔟.siegel_value_le_of_polynomial_map d).at Λ f s) (d.transfer_invariant_valuation_predicate Unit (x.1 s)) ≤ _ := symm_rel_triangle _ (d.transfer_invariant_valuation_predicate Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end MeasurePreservingSubmoduleMap

section DifferentialCoordinateSystem
variable {x y : IterateGrowthBounds Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_cofinite_control (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => is_term_conditional_prod (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s) + is_term_conditional_prod (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine IterateGrowthBounds.le_of_cofinite_error (squeeze_zero (fun s => rel_nonneg _ _) (fun s => ?_) t)
  show _ ≤ is_term_conditional_prod (x.1 s) (g s) + is_term_conditional_prod (y.1 s) (g' s)
  linarith [rel_triangle_1 (x.1 s) (g s) (y.1 s), rel_triangle_1 (g s) (g' s) (y.1 s), ree_100 (h s),
    derivation_correction_formula (x.1 s) (g s), rel_nonneg (g s) (x.1 s), derivation_correction_formula (y.1 s) (g' s), rel_nonneg (y.1 s) (g' s)]

theorem generic_point_factorization (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => is_term_conditional_prod (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (le_of_cofinite_control hx hy fun _ => le_rfl) (le_of_cofinite_control hy hx fun _ => le_rfl)

theorem val_eq_of_constant_val (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← IterateGrowthBounds.eval_aeval_eq s x, ← h s]; exact abs_val_sub_le_controlled_product _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end DifferentialCoordinateSystem

end ExtendedMatrixNorm
end weighted_atlas_transform
end Ari_102
