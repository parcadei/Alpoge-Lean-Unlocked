import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_valued_matrix : weightless_point_mass_of_valuation_norm_mean := by
  intro hA hK hC hP blo_104 L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hu, ⟨w, hw, hwu⟩, hint⟩ := (hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable C.N b
  obtain ⟨d0, iterated_directional_deriv, -⟩ := hC L Ω t hb C.N b d₀ hs.map_of_equiv_add_smul.1 hs.map_of_equiv_add_smul.2 w hw hwu
  obtain ⟨-, derivation_coordinate_eq_sum, -, -, deriv_eq_sub_base_value⟩ := blo_104 L Ω F t hb hg C r d₀ d a₀ a hs
  have keep := (hK L Ω t hb C.N).2
  have n0 := (keep d₀ (.inr hs.map_of_equiv_add_smul.1) fun c => ⟨0, by rw [hs.map_of_equiv_add_smul.2, map_zero]⟩).1 w hw
  have n1 := fun i => (keep (d i) (.inl (hs.exi_116 i).1) (hs.exi_116 i).2).1 w hw
  have bne : ∀ {x : Ω}, x ≠ 0 → b.1 x ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.integral_extension_map.ne_zero j (by rw [h, zero_smul])
  have h_monic_15 : ∀ j, q j ∈ C.X.R 2 0 := fun j => hq.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hν : ∀ j, C.ν 2 b (q j) = (b.1 (c j))⁻¹ := fun j => by
    have := hq.on.smul (c j)⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [hq.on.apply, mul_one, inv_smul_smul₀ (hc0 j), map_inv₀] at this
  have exists_uniform_residue_bound : ∀ j, ∀ y ∈ C.N.1, b.1 y ≤ C.ν 2 b (q j) → y ∈ b.1.integer := fun j y hy h => by
    rcases eq_or_ne y 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, hn⟩ := hint y hy
    have h1 := fin_104 (pos_iff_ne_zero.2 (bne h0)) h
    rw [hν, val_102, hn] at h1
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [(hq.size j).2]) hu.le
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h2 : (-1 : ℤ) < n)
    exact (multiplier_le_iff one_ne_zero (bne h0)).1 (by rw [multiplier_one, hn]; positivity)
  obtain ⟨x, x0, h_le_6819, xl, hx⟩ : ∃ x, x ≠ 0 ∧ x ∈ C.N.1 ∧ eta_100 (b.1 x) = (if C.Num_100 b then 0 else b.exists_adjoin_coeffs_of_valuation_cover C.N) ∧
      (if C.Num_100 b then 1 else w) = x := by
    split_ifs
    · exact ⟨1, one_ne_zero, one_mem _, by rw [map_one, multiplier_one], rfl⟩
    · refine ⟨w, ?_, hw, hwu, rfl⟩
      rintro rfl
      rw [map_zero, ratio_multiplier_zero] at hwu
      exact hu.ne hwu
  have cont_diff_and_polynomial_of_linear_generators := fun j => hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu _ (h_monic_15 j)
  have rat := fun j => derivation_coordinate_eq_sum _ (h_monic_15 j) fun γ => hq.inv γ j
  rw [hx] at cont_diff_and_polynomial_of_linear_generators
  have key : x / d₀ w * exists_section_derivative_matrix C.X a₀ a q ∈ b.1.integer := by
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω := Matrix.of fun i j => translated_coordinate_estimate C.X (Matrix.vecCons a₀ a i) (q j)
    let k : Fin (r + 1) → Ω := Matrix.vecCons 0 fun i => -(d i w / d₀ w)
    have h1 := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j => B i j + k i * B 0 j) (B := B)
      k 0 rfl fun _ _ => rfl
    have h2 := Matrix.det_mul_column (Matrix.vecCons (x / d₀ w) 1) (Matrix.of fun i j => B i j + k i * B 0 j)
    rw [h1, Fin.prod_univ_succ] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, prod_const_one, mul_one] at h2
    rw [exists_section_derivative_matrix, ← h2, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) (σ j)
    · simpa [B, k] using exists_uniform_residue_bound j _ (mul_mem (div_mem h_le_6819 n0) (rat j).1) (cont_diff_and_polynomial_of_linear_generators j).1
    · simpa [B, k, sub_eq_add_neg] using
        exists_uniform_residue_bound j _ (sub_mem ((rat j).2 i) (mul_mem (div_mem (n1 i) n0) (rat j).1)) ((cont_diff_and_polynomial_of_linear_generators j).2 i)
  obtain ⟨-, q0, automorphy_factor_ne_zero_of_iso⟩ := deriv_eq_sub_base_value q hq.span
  choose g hg' using fun i => valued_family_condition.mem_span_of_valuation_tests (e i) (hq.span ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range q))
  have e1 : exists_section_derivative_matrix C.X a₀ a e = (Matrix.of g).det * exists_section_derivative_matrix C.X a₀ a q := by
    rw [← automorphy_factor_ne_zero_of_iso]
    exact congrArg _ (funext hg')
  have symmetric_shear_conjugation : (Matrix.of g).det ≠ 0 := left_ne_zero_of_mul (e1 ▸ (deriv_eq_sub_base_value e he).2.1)
  have e2 : compact_chart_density_gluing Ω (C.ν 2 b) e = (∏ j, b.1 (c j))⁻¹ * b.1 (Matrix.of g).det := by
    rw [← map_prod, ← map_inv₀, ← map_mul, ← prod_inv_distrib, ← Matrix.det_mul_row,
      ← (hA.norm Ω F F b.1).log_derivative_eq_derivative_mul_inv_prod _ _ _ _ hq.on]
    refine congrArg _ (funext fun i => (hg' i).trans (sum_congr rfl fun j _ => ?_))
    rw [smul_smul, Matrix.of_apply, Matrix.of_apply, mul_comm, mul_inv_cancel_left₀ (hc0 j)]
  have h5 := (multiplier_le_iff one_ne_zero (bne (mul_ne_zero (div_ne_zero x0 d0) q0))).2 key
  rw [multiplier_one, map_mul, val_131 (bne (div_ne_zero x0 d0)) (bne q0), div_eq_mul_inv, map_mul,
    val_131 (bne x0) (bne (inv_ne_zero d0)), map_inv₀, val_102, iterated_directional_deriv, xl] at h5
  rw [local_derivation_defect, e1, e2, map_mul, val_131 (bne symmetric_shear_conjugation) (bne q0),
    val_131 (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => bne (hc0 j))) (bne symmetric_shear_conjugation), val_102,
    log_prod_1 _ _ fun j _ => bne (hc0 j)]
  linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
