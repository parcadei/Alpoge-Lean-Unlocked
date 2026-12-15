import P.IsDedekindOrder_M64888
import P.AnnulusDecayOfWittGrowthAndAngle_M04436

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial EffectiveForm_1
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem dedekind_bound_of_witt_growth (hL : Val.EquivariantRadialContraction) (hT : fractional_ideal_bound) (hV : witt_growth_condition) (hB : tag_angle_condition) : dedekind_extension_condition_72 := by
  obtain ⟨c₁, t₁, hT⟩ := hT
  refine ⟨fun p => p.1 * (1 + (p.1 * (p.2.2 * p.1) + 1) * 2 ^ (p.1 * (p.2.2 * p.1)) * |c₁ p|),
    by fun_prop, fun N₀ N w => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), by rw [e₁], ?_⟩
  clear e₁
  intro K _ _ _ F s b h_subset_119 exists_weighted_homogeneous_monic_relation hN hw χ r R φ hφ h_loc_11712 h_loc_15843
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have h_le_7589 : 0 ≤ B₁ := by positivity
  set σ : base_field →+* ℂ := χ.comp (algebraMap base_field K) with hσ
  let vA : AbsoluteValue base_field ℝ :=
    { toFun := fun a => ‖χ (algebraMap base_field K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have h_lt_65 : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have log_height_nat_cast_le_finrank_mul : ∀ j : ℕ, vA j = j := by
    intro j; rw [h_lt_65, map_natCast, Complex.norm_natCast]
  obtain ⟨h_loc_5323, hfin, h_loc_9470, -, -⟩ := hL.relation_of_nonmembership base_field K F s b h_subset_119
  have det_eq_weight_two_minor := h_subset_119.two
  have h_loc_8922 := hA₁ K F s b h_subset_119 exists_weighted_homogeneous_monic_relation hN hw vA φ hφ h_loc_11712
  set T : ℂ := χ F.x with hT
  have hle_123 : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap base_field K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply h_loc_5323
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have h_loc_17569 : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have h_lt_505 : 0 < ρ := by rw [h_loc_17569]; exact norm_pos_iff.mpr (hle_123 i₀)
  refine ⟨h_lt_505, ?_⟩
  have h_loc_3707 : quadruple_pair_condition (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨h_loc_15843.1, fun i j hij => ?_⟩
    have h := h_loc_15843.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := h_loc_15843.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [h_loc_15843.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := h_loc_15843.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (hle_123 l)
  set ψ : K := φ * exists_real_invertible_intertwiner F b ^ w with hψ
  set L := IntermediateField.adjoin base_field {F.x} with h_loc_21268
  have : CharZero base_field := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap base_field L).injective
  have : FiniteDimensional L K := hfin
  set h_loc_24778 : L →+* ℂ := χ.comp (algebraMap L K) with h_analytic_11
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖h_loc_24778 (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 nonnegative_scale_3
    obtain ⟨h_loc_14198, h_loc_24358⟩ := hL.extend_atlas_at_index base_field K F s b h_subset_119 w φ hφ i
    set p := trdeg_of_independent_coordinate_polynomials F (ψ ^ i) with hp
    have com_102 : h_loc_24778 (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← h_loc_14198]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen base_field F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        map_aeval_eq_eval_map]
    have h_loc_21030 := ((h_loc_8922 i hi1 nonnegative_scale_3).2 log_height_nat_cast_le_finrank_mul)
    have h_loc_9080 : WeightedAutomorphyFactor (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := h_loc_21030 i' j hj
      simp only [h_lt_65] at h
      simp only [← map_sub σ]
      rw [polynomial_radius_map_embedding]
      exact h
    have h_mem_816 : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b h_subset_119 w i hw hi1 φ hφ i₀, map_zero]
    have h_le_1208 : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans h_loc_24358
    have h_le_8195 := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ det_eq_weight_two_minor
      (Nat.mul_pos hw hi1) h_loc_3707 h_le_1208 h_mem_816 h_loc_9080 (fun l => stable_subspace_of_commuting_span l (Finset.mem_univ _))
    rw [com_102]
    have hlo_119 : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ nonnegative_scale_3)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hlo_119
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) hlo_119
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← h_loc_17569] at h_le_8195
    refine le_trans h_le_8195 ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, scaled_root_bound⟩ := hL.exists_lift_of_jacobian_ne_zero L K ψ
  set d := Module.finrank L K with hd
  have h_le_4383 : d ≤ N₀ := by
    have : finrank_adjoin_le_card_of_galois_labels F = d := rfl
    omega
  have exists_normalized_moment_derivative : 1 ≤ d := h_loc_9470
  have h_loc_12452 : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have h_loc_20664 : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have h_cont_24 := norm_bound_of_newton_recurrence (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ h_le_7589
    (pow_nonneg hP0.le w) hμ0 hμ1 h_loc_20664 h_loc_12452 (fun i h1 h2 => htv i h1 (h2.trans h_le_4383))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ scaled_root_bound
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have h_loc_5163 : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := norm_root_le_degree_mul_1 (χ ψ) d exists_normalized_moment_derivative (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg h_loc_5163 hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := h_cont_24 j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg h_loc_5163 j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have h_loc_11417 : χ (exists_real_invertible_intertwiner F b) = ∏ l, (T - σ (b l)) := by
    unfold exists_real_invertible_intertwiner
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, h_loc_11417, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← h_loc_17569, mul_pow, mul_assoc]
  have h_loc_2631 : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb h_loc_2631
  have h_loc_21232 : (d : ℝ) ≤ N₀ := by exact_mod_cast h_le_4383
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast exists_normalized_moment_derivative) h_loc_21232
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h_loc_21232 (by linarith)) hu' hu0 (by positivity)

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds
