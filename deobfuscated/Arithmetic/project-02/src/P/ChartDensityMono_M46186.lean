import P.AdmissibleSubobjectAction_M14858
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace MatrixValuation_5

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem chart_density_change_basis (hN : ValuedSubspaceAxioms Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : valued_family_condition b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    compact_chart_density_gluing Ω μ (fun i => ∑ j, M i j • y j) = b M.det * compact_chart_density_gluing Ω μ y := by
  choose Y hY using fun i => valued_family_condition.mem_span_of_valuation_tests (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.log_derivative_eq_derivative_mul_inv_prod μ m φ (M * Matrix.of Y) hφ, h1, hN.log_derivative_eq_derivative_mul_inv_prod μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem chart_density_mono_1 (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : compact_chart_density_gluing Ω μ y ≤ compact_chart_density_gluing Ω μ' y := by
  unfold compact_chart_density_gluing
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem chart_density_le_one (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : compact_chart_density_gluing Ω μ y ≤ 1 := by
  unfold compact_chart_density_gluing
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end MatrixValuation_5

theorem residue_linear_independence_2 : modular_independence_hypothesis := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c eventually_det_norm_controls_sum
  obtain ⟨-, h_arg_13784, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, h_le_5601, h_loc_20566⟩, -⟩ := (hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, ratio_multiplier_zero] at h_loc_20566; linarith
  have hN := hA.norm Ω F F b.1
  have hon : valued_family_condition b.1 (C.ν 2 b) fun i => c i • q i := eventually_det_norm_controls_sum.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.map_zero_1] at h1
    exact zero_ne_one h1
  have h_monic_15 : ∀ i, q i ∈ C.X.R 2 0 := fun i => eventually_det_norm_controls_sum.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have lie_weight_generator : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_monic_15 i)
    · rw [← eventually_det_norm_controls_sum.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← lie_weight_generator, finrank_span_eq_card hon.integral_extension_map, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, pairing_sub_left, h_arg_10719⟩ := h_arg_13784.1 b
  have h_le_2091 : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← pairing_sub_left, finrank_span_eq_card h_arg_10719.integral_extension_map, Fintype.card_fin]
  subst h_le_2091
  set e := fun i => c i • q i with he
  set k := fun i => if eta_100 (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have matrix_comparison_of_local_data : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have h_loc_21313 : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, h_le_5601]
  set d := fun i => k i * (c i)⁻¹ with hd
  have has_matrix_derivative_at_ratio : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (matrix_comparison_of_local_data i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have h_loc_10235 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have h_loc_4937 : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_mem_404 : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (h_loc_4937 i)
  have h_mem_521 : ∀ i, q' i ∈ C.X.R 2 0 := fun i => lie_weight_generator ▸ h_mem_404 i
  have h_mem_1549 : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [pairing_sub_left]; exact h_mem_521 i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have h_loc_18012 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (has_matrix_derivative_at_ratio i)
  have h_loc_1669 : ∀ i, eta_100 (b.1 (d i)) = (if eta_100 (b.1 (c i)) = 0 then 0 else b.exists_adjoin_coeffs_of_valuation_cover C.N) - eta_100 (b.1 (c i)) := by
    intro i
    have h_loc_1268 : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (matrix_comparison_of_local_data i)
    show eta_100 (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, val_131 h_loc_1268 (inv_ne_zero (hbc i)), val_102]
    simp only [hk]
    split_ifs
    · rw [map_one, multiplier_one]; ring
    · rw [h_loc_20566]; ring
  have h_le_6260 : ∀ i, 0 ≤ eta_100 (b.1 (d i)) := fun i => by
    rw [h_loc_1669]; have h1 := eventually_det_norm_controls_sum.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have h_loc_17100 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := h_le_6260 i
    simp only [eta_100, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have h_loc_11213 : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨h_mem_521 i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, h_loc_21313 i⟩
        rw [h_loc_10235, Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, hfix, eventually_det_norm_controls_sum.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (h_loc_4937 i), hon.apply i, mul_one]
        exact h_loc_17100 i
    unfold witt_homogeneous_certificate.hat affine_relation_bifiltration_transfer
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    valued_family_condition.mem_span_of_valuation_tests (e := e) (exists_valuation_adapted_coordinates (C.X.R 2 0) i) (by rw [lie_weight_generator]; exact adapted_coordinate_mem _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with h_arg_5284
  have hbase : exists_valuation_adapted_coordinates (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (has_matrix_derivative_at_ratio j), mul_one]
  have h_le_85 : compact_chart_density_gluing Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.log_derivative_eq_derivative_mul_inv_prod _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < compact_chart_density_gluing Ω (C.ν 2 b) q' := by
    rw [h_le_85]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (h_loc_18012 i)
  have hmono := MatrixValuation_5.chart_density_mono_1 (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) h_mem_521 fun v wed_100 => (hle b v wed_100).1
  have h_lt_1150 : 0 < compact_chart_density_gluing Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have h_le_3549 : compact_chart_density_gluing Ω (C.hat 2 b) q' ≤ 1 := MatrixValuation_5.chart_density_le_one _ q' h_loc_11213
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0).card : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, MatrixValuation_5.chart_density_change_basis hN (C.ν 2 b) e q' hon h_mem_404 M, MatrixValuation_5.chart_density_change_basis hN (C.hat 2 b) f q' h_arg_10719 h_mem_1549 M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [val_131 hM hpos.ne', val_131 hM h_lt_1150.ne']
  have h1 : 0 ≤ eta_100 (compact_chart_density_gluing Ω (C.hat 2 b) q') := by
    have := fin_104 h_lt_1150 h_le_3549; rwa [multiplier_one] at this
  have h2 : eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0).card : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover C.N := by
    rw [h_le_85, log_prod_1 _ _ fun i _ => h_loc_18012 i]
    calc ∑ i, eta_100 (b.1 (d i)) ≤ ∑ i, (if eta_100 (b.1 (c i)) = 0 then 0 else b.exists_adjoin_coeffs_of_valuation_cover C.N) :=
          Finset.sum_le_sum fun i _ => by rw [h_loc_1669]; linarith [(eventually_det_norm_controls_sum.size i).1]
      _ = ∑ i ∈ univ.filter fun j => eta_100 (b.1 (c j)) ≠ 0, b.exists_adjoin_coeffs_of_valuation_cover C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : eta_100 (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
