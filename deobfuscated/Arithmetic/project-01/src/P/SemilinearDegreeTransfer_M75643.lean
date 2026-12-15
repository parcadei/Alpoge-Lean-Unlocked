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
    SquareCornerBounds Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.coefficient_bound_invariant_1 φ hφ).2.1.2 h.1, fun s => by
    rw [holds_of_eventually_generic φ hφ]
    exact (controlled_product_le_of_monotone_val_preserving (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem backward_orbit_weight_map (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).backward_orbit_weight_1 Λ f s (Fin_101.map_mem_cone_of_maps_generators φ hφ z) = 𝔟.backward_orbit_weight_1 Λ f s z := by
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, ← Fin_101.map_cone_smul, SaturatedSiegelFamilyData.depth_weight_map (by simp [det_projective_point_matrix]), SaturatedSiegelFamilyData.backward_orbit_weight_1]
end Hom

section h_arg_11298
variable [DecidableEq K]

theorem one_point_map_smul (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def semilinear_degree_transfer (Λ : ThresholdIndexedPath K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem specialization_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.coordinate_derivative_of_simple_root f (γ • s) = semilinear_degree_transfer Λ f γ • Λ.coordinate_derivative_of_simple_root f s := by
  simpa only [ThresholdIndexedPath.coordinate_derivative_of_simple_root, semilinear_degree_transfer, RingHom.coe_pow, RingHom.coe_coe] using one_point_map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem mobius_transform_at (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) :
    (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_smul_projective_repr (semilinear_degree_transfer Λ f γ) (Λ.coordinate_derivative_of_simple_root f s)
  rw [SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.finite_fiber_matrix_action, e, SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ hc, specialization_smul]

theorem square_corner_bounds_mobius (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ}
    (h : SquareCornerBounds Λ x f 𝔟 ε) : SquareCornerBounds Λ (fun s => x (γ • s)) f (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)) ε :=
  ⟨(𝔟.mobius_preserves_coefficient_bound _).2.1.2 h.1, fun s => (mobius_transform_at γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem exists_smul_projective_row {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (field_range_le_of_ratios_generate s).1 + r 1 * (field_range_le_of_ratios_generate s).2 = 0) :
    ∃ a : K, r = a • projective_point_matrix s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [field_range_le_of_ratios_generate, projective_point_matrix] using h, by simp [projective_point_matrix]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [projective_point_matrix], ?_⟩)⟩
    simpa [field_range_le_of_ratios_generate, projective_point_matrix] using eq_neg_of_add_eq_zero_right h

theorem depth_weight_action_invariant (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (s : OnePoint K) (z : M.F) :
    (𝔟.exists_polynomial_mobius_transform γ).estimate_of_single_depth_weight (projective_point_matrix s) z = 𝔟.estimate_of_single_depth_weight (projective_point_matrix (γ • s)) z := by
  have det : ∀ v : OnePoint K, (projective_point_matrix v).det ≠ 0 := fun v => by simp [det_projective_point_matrix]
  obtain ⟨c, -, e⟩ := exists_smul_projective_repr γ s
  obtain ⟨a, ha⟩ := exists_smul_projective_row (r := (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination projective_point_matrix (γ • s) 0 0 * h₀ + projective_point_matrix (γ • s) 0 1 * h₁ +
      c * (projective_row_vanishes_iff (γ • s) (γ • s)).2 rfl
  rw [← SaturatedSiegelFamilyData.depth_weight_mobius_action (det (γ • s)) 𝔟 γ,
    SaturatedSiegelFamilyData.estimate_invariant (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem backward_orbit_weight_transfer (γ : GL (Fin 2) K) (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.exists_polynomial_mobius_transform (semilinear_degree_transfer Λ f γ)).backward_orbit_weight_1 Λ f s z = 𝔟.backward_orbit_weight_1 Λ f (γ • s) z := by
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, depth_weight_action_invariant, specialization_smul]
end h_arg_11298

theorem pull_at (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.at, SaturatedSiegelFamilyData.period_pair_map_eq _ _ _ (one_point_factor_ne_zero _), ← ThresholdIndexedPath.frobenius_projective_coordinates, ThresholdIndexedPath.specialization_up_1]

theorem at_succ (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.coordinate_derivative_of_simple_root 1 s) := by
  cases s <;> rfl

theorem square_corner_bounds_of_form {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_invariants_and_degree Λ).2.1.2 h.1, fun s => (pull_at 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem square_corner_bound_shift {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : SquareCornerBounds Λ x f 𝔟 ε) :
    SquareCornerBounds Λ (fun s => x (Λ.coordinate_derivative_of_simple_root 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (at_succ 𝔟 f s).symm ▸ h.2 (Λ.coordinate_derivative_of_simple_root 1 s)⟩

theorem backward_weight_smul (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).backward_orbit_weight_1 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.backward_orbit_weight_1 Λ f (Λ.up 1 s) z := by
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, ← mul_smul, mul_comm (Λ.Q f), mul_smul, SaturatedSiegelFamilyData.coordinate_derivation_estimates, ThresholdIndexedPath.specialization_up_1, mul_div_assoc]

theorem mul_div_degree_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [ThresholdIndexedPath.Q, pow_succ]
  push_cast
  field_simp

theorem coefficient_bound_le_mul {x : IterateGrowthBounds Λ M} {y : IterateGrowthBounds Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, SquareCornerBounds Λ x.1 f 𝔟 ε → ∃ g 𝔠, SquareCornerBounds Λ y.1 g 𝔠 ε ∧ a * (𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g) ≤ b * (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f)) :
    a * y.coefficient_bound_of_algebraic_independence ≤ b * x.coefficient_bound_of_algebraic_independence := by
  simp only [IterateGrowthBounds.coefficient_bound_of_algebraic_independence, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun mab_100 => ?_
  obtain ⟨g, 𝔠, valuation_aeval_lt_one_iff_specialize, le⟩ := h ε f 𝔟 mab_100
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le valuation_aeval_lt_one_iff_specialize ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem index_le_of_coeff_not_dvd {x : IterateGrowthBounds Λ M} {y : IterateGrowthBounds Λ N}
    (h : ∀ ε f 𝔟, SquareCornerBounds Λ x.1 f 𝔟 ε → ∃ 𝔠, SquareCornerBounds Λ y.1 f 𝔠 ε ∧ 𝔠.coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence) : y.coefficient_bound_of_algebraic_independence ≤ x.coefficient_bound_of_algebraic_independence := by
  simpa using coefficient_bound_le_mul one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem generator_bound_mono_1 {c c' : IterateGrowthBounds Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(is_term_conditional_prod x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(is_term_conditional_prod x y))
    (h : ∀ f 𝔟 h, c (IterateGrowthBounds.gen Λ f 𝔟 h) ≤ c' (IterateGrowthBounds.gen Λ f 𝔟 h)) (x : IterateGrowthBounds Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have mab_100 : √(is_term_conditional_prod x (IterateGrowthBounds.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((IterateGrowthBounds.product_bound_iff ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left mab_100 hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (controlled_product_with_indicator_comm x _ ▸ mab_100) hA')
  linarith [h f 𝔟 hb.1]

theorem generator_weight_eq {F : IterateGrowthBounds Λ M → IterateGrowthBounds Λ N} (hF : Monotone F) (wed_100 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F (IterateGrowthBounds.gen Λ f 𝔟 h)) = k * 𝔟.backward_orbit_weight_1 Λ f s z) (x : IterateGrowthBounds Λ M) :
    IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F x) = k * IterateGrowthBounds.estimate_of_single_depth_weight s z x := by
  have left : ∀ x y, IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F x) - IterateGrowthBounds.estimate_of_single_depth_weight s' z' (F y) ≤ isi_100 z' * √(is_term_conditional_prod x y) := fun x y =>
    (IterateGrowthBounds.weight_sub_le_bilinear ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (controlled_product_le_of_monotone_val_preserving hF wed_100 x y)) (matrix_norm_nonneg _))
  have right : ∀ x y : IterateGrowthBounds Λ M, k * IterateGrowthBounds.estimate_of_single_depth_weight s z x - k * IterateGrowthBounds.estimate_of_single_depth_weight s z y ≤ k * isi_100 z * √(is_term_conditional_prod x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (IterateGrowthBounds.weight_sub_le_bilinear ..) hk
  have hz := mul_nonneg hk (matrix_norm_nonneg z)
  exact le_antisymm (generator_bound_mono_1 (matrix_norm_nonneg _) hz left right (fun f 𝔟 hb => by rw [h, IterateGrowthBounds.single_depth_weight_gen]) x)
    (generator_bound_mono_1 hz (matrix_norm_nonneg _) right left (fun f 𝔟 hb => by rw [h, IterateGrowthBounds.single_depth_weight_gen]) x)

section MeasurePreservingSubmoduleMap
variable (d : Fin_101.MeasurePreservingSubmoduleMap M N)

omit [Infinite K] in
theorem controlled_product_transfer_le (A B : M.Sub Unit) : is_term_conditional_prod (d.transfer_invariant_valuation_predicate Unit A) (d.transfer_invariant_valuation_predicate Unit B) ≤ is_term_conditional_prod A B :=
  controlled_product_le_of_monotone_val_preserving (L' := N.Sub Unit) (d.transfer_invariant_valuation_predicate Unit).monotone (d.rank_transport_eq Unit) A B

theorem tendsto_valuation_cofinite {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (f : ℕ) :
    Tendsto (fun s => is_term_conditional_prod ((𝔟.siegel_value_le_of_polynomial_map d).at Λ f s) (d.transfer_invariant_valuation_predicate Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.controlled_indicator_product_1 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.up_specialization f)).tendsto_cofinite

theorem indicator_weight_tendsto_zero (x : IterateGrowthBounds Λ M) :
    ∃ c : IterateGrowthBounds Λ N, Tendsto (fun s => is_term_conditional_prod (c.1 s) (d.transfer_invariant_valuation_predicate Unit (x.1 s))) cofinite (𝓝 0) :=
  IterateGrowthBounds.exists_generic_evaluation fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨IterateGrowthBounds.gen Λ f _ (𝔟.controlled_indicator_product_1 d hb.1).1, ?_⟩
    filter_upwards [(tendsto_valuation_cofinite (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := symm_rel_triangle ((𝔟.siegel_value_le_of_polynomial_map d).at Λ f s) (d.transfer_invariant_valuation_predicate Unit (𝔟.at Λ f s)) (d.transfer_invariant_valuation_predicate Unit (x.1 s))
    have h₂ := controlled_product_transfer_le d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, controlled_product_with_indicator_comm (x.1 s) (𝔟.at Λ f s)])
end MeasurePreservingSubmoduleMap

section DifferentialCoordinateSystem
variable {x y : IterateGrowthBounds Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_cofinite_control (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => is_term_conditional_prod (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine IterateGrowthBounds.le_of_cofinite_error (squeeze_zero (fun _ => rel_nonneg _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [rel_triangle_1 (x.1 s) (g s) (y.1 s), rel_monotone_left (h s) (y.1 s), derivation_correction_formula (x.1 s) (g s),
    derivation_correction_formula (y.1 s) (g' s), rel_nonneg (g s) (x.1 s), rel_nonneg (y.1 s) (g' s)]

theorem generic_point_factorization (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => is_term_conditional_prod (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le_of_cofinite_control hx hy fun _ => le_rfl).antisymm (le_of_cofinite_control hy hx fun _ => le_rfl)

theorem val_eq_of_constant_val (hx : Tendsto (fun s => is_term_conditional_prod (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← IterateGrowthBounds.eval_aeval_eq s x, ← h s]
    exact abs_val_sub_le_controlled_product _ _))
end DifferentialCoordinateSystem

end ExtendedMatrixNorm
end weighted_atlas_transform
end Ari_102
