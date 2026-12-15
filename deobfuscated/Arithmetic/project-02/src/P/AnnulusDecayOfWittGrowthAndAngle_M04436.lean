import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem norm_bound_of_newton_recurrence (e t : ℕ → ℂ) (n : ℕ) (B Q μ : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (he0 : e 0 = 1)
    (he : ∀ j : ℕ, (j : ℂ) * e j = -∑ i ∈ Finset.range j, e i * t (j - i))
    (ht : ∀ i, 1 ≤ i → i ≤ n → ‖t i‖ ≤ B * Q ^ i * μ) :
    ∀ j, 1 ≤ j → j ≤ n → ‖e j‖ ≤ ((1 + B) * Q) ^ j * μ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjn
  have continuous_matrix_eq : 1 ≤ 1 + B := by linarith
  have h_loc_5163 : 0 ≤ (1 + B) * Q := mul_nonneg (by linarith) hQ
  have h_loc_18716 : ∀ i < j, ‖e i‖ ≤ ((1 + B) * Q) ^ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [he0]
    · calc ‖e i‖ ≤ ((1 + B) * Q) ^ i * μ := ih i hi hpos (by omega)
        _ ≤ ((1 + B) * Q) ^ i * 1 := mul_le_mul_of_nonneg_left hμ1 (pow_nonneg h_loc_5163 i)
        _ = _ := mul_one _
  have h_loc_5629 : ∀ i ∈ Finset.range j, ‖e i * t (j - i)‖ ≤ ((1 + B) * Q) ^ j * μ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul]
    have h1 := h_loc_18716 i hi
    have h2 := ht (j - i) (by omega) (by omega)
    have ten_101 : (1 + B) ^ i * B ≤ (1 + B) ^ j := by
      calc (1 + B) ^ i * B ≤ (1 + B) ^ i * (1 + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) i)
        _ = (1 + B) ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ (1 + B) ^ j := pow_le_pow_right₀ continuous_matrix_eq (by omega)
    have h_ne_zero_1135 : Q ^ i * Q ^ (j - i) = Q ^ j := by rw [← pow_add]; congr 1; omega
    have h_le_7731 : 0 ≤ Q ^ j := pow_nonneg hQ j
    calc ‖e i‖ * ‖t (j - i)‖ ≤ ((1 + B) * Q) ^ i * (B * Q ^ (j - i) * μ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg h_loc_5163 i)
      _ = ((1 + B) ^ i * B) * (Q ^ i * Q ^ (j - i)) * μ := by rw [mul_pow]; ring
      _ ≤ (1 + B) ^ j * Q ^ j * μ := by
          rw [h_ne_zero_1135]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ten_101 h_le_7731) hμ0
      _ = ((1 + B) * Q) ^ j * μ := by rw [mul_pow]
  have hsum : ‖∑ i ∈ Finset.range j, e i * t (j - i)‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ‖e i * t (j - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range j, ((1 + B) * Q) ^ j * μ := Finset.sum_le_sum h_loc_5629
      _ = j * (((1 + B) * Q) ^ j * μ) := by simp
  have hj : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : (j : ℝ) * ‖e j‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    have h := congrArg norm (he j)
    rw [norm_mul, norm_neg, Complex.norm_natCast] at h
    rw [h]; exact hsum
  exact le_of_mul_le_mul_left key hj

theorem norm_root_le_degree_mul_1 (z : ℂ) (d : ℕ) (hd : 1 ≤ d) (c : ℕ → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ j, 1 ≤ j → j ≤ d → ‖c j‖ ≤ b ^ j)
    (hz : z ^ d = ∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))) : ‖z‖ ≤ d * b := by
  by_contra hlt
  rw [not_le] at hlt
  have h_loc_9470 : (0 : ℝ) < d := by exact_mod_cast hd
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlt
  have hbz : b < ‖z‖ / d := by rw [lt_div_iff₀ h_loc_9470]; linarith [mul_comm (d : ℝ) b]
  have h_loc_5629 : ∀ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ < ‖z‖ ^ d / d := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    have h1 : ‖c (j + 1)‖ ≤ b ^ (j + 1) := hc (j + 1) (by omega) (by omega)
    have h2 : b ^ (j + 1) < (‖z‖ / d) ^ (j + 1) := pow_lt_pow_left₀ hbz hb (by omega)
    have h3 : (‖z‖ / d) ^ (j + 1) ≤ ‖z‖ ^ (j + 1) / d := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (by positivity) h_loc_9470
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
    have h_diff_64 : ‖z‖ ^ (j + 1) * ‖z‖ ^ (d - (j + 1)) = ‖z‖ ^ d := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < ‖z‖ ^ (d - (j + 1)) := by positivity
    calc ‖c (j + 1)‖ * ‖z‖ ^ (d - (j + 1))
        < ‖z‖ ^ (j + 1) / d * ‖z‖ ^ (d - (j + 1)) := by
          apply mul_lt_mul_of_pos_right _ hpos
          linarith
      _ = ‖z‖ ^ d / d := by rw [div_mul_eq_mul_div, h_diff_64]
  have eva_108 : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have h_loc_12698 : ‖z‖ ^ d < ‖z‖ ^ d := by
    calc ‖z‖ ^ d = ‖∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))‖ := by
          rw [← norm_pow, hz]
      _ ≤ ∑ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ := norm_sum_le _ _
      _ < ∑ j ∈ Finset.range d, ‖z‖ ^ d / d := Finset.sum_lt_sum_of_nonempty eva_108 h_loc_5629
      _ = ‖z‖ ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  exact lt_irrefl _ h_loc_12698

theorem polynomial_radius_map_embedding (σ : base_field →+* ℂ) (p : base_field[X]) (c : base_field) (ρ : ℝ) :
    pow_dvd_of_mem_sup_span (fun z : ℂ => ‖z‖) (p.map σ) (σ c) ρ = pow_dvd_of_mem_sup_span (fun a => ‖σ a‖) p c ρ := by
  unfold pow_dvd_of_mem_sup_span
  congr 1; funext j
  rw [← map_taylor, coeff_map]

theorem map_aeval_eq_eval_map {K : Type} [Field K] [Algebra base_field K] (χ : K →+* ℂ) (x : K)
    (p : base_field[X]) : χ (aeval x p) = (p.map (χ.comp (algebraMap base_field K))).eval (χ x) := by
  rw [aeval_def, hom_eval₂, eval_map]

theorem annulus_decay_of_witt_growth_and_angle : absolute_height_of_witt_growth := by
  intro hL hT hV hB N₀ N w
  obtain ⟨A₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), ?_⟩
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

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
