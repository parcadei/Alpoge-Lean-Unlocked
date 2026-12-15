module

public import P.SumEquivPairs_M52609

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlocks

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets


theorem uniform_parameter_dist_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.InvariantPairApproximation sc q s) (J' : w.InvariantPairApproximation sc q' s') {W : characteristic_locus → ZMod q'}
    (hW : siegel_uniformization_1 W) : dist (J.toEquivariantApproximation.toInv_100.Y fun o => ((W o).val : ZMod q)) (J'.toEquivariantApproximation.toInv_100.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.pair_approximation_comparison w J' hW hW ?_
  have : (fun ω => exists_uniform_adjoint_residual_bound W ω ≠ exists_uniform_adjoint_residual_bound W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.tau_pos
  simp [thi_100]
  positivity

theorem weighted_sqrt_error_le_linear (P I : ℕ) (hP : 1 ≤ P) {e t eval_append_rename_right : ℝ} (he : 0 ≤ e) (ht : 0 < t) (torsion_points_modular_matrix_property : 54 * e ≤ eval_append_rename_right) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (eval_append_rename_right + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with h_loc_5588
  set s := Real.sqrt (I : ℝ) with h_arg_579
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have det_eq_weight_two_minor : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [h_loc_5588]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have h_mem_2399 : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [h_arg_579]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [h_arg_579]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have h_le_2686 : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have h_loc_5346 : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have h_le_6153 : 30 / t = 30 * u := by rw [hu]; ring
  rw [h_loc_5346, h4, h_le_6153]
  have shifted_commutator_sandwich_eq_zero : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have mul_106 : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right h_mem_2399 (by positivity)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right h_le_2686 hu0.le
  have scaled_product_le_scaled_sq : 34 * u ≤ 34 * P * u := by nlinarith
  have connected_invariant_open_comparison : (2 * P + I) * (54 * e) ≤ (2 * P + I) * eval_append_rename_right := mul_le_mul_of_nonneg_left torsion_points_modular_matrix_property (by positivity)
  have card_orthogonal_set_le : 0 ≤ e * P := by positivity
  have differential_generating_system_seven : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrt_weighted_sum_sq_le {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem error_le_neg_mul_error_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  have pol_110 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) pol_110
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have h_le_2079 : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_loc_16402 : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 h_le_2079) pol_110
  have h_le_8034 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_16402
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) h_loc_18580.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := h_loc_16402
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h_le_8034 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add h_loc_18580 (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos h_loc_18580 _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_loc_18580, hmul]; linarith
  linarith


theorem invariant_siegel_family_ext_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem eq_zero_of_centered_parameter {w : com_125.FlatUltrafilterModel} {Γ : Type} [Subsingleton Γ] {Z : characteristic_locus → Γ} {y : w.A.M.F}
    (hf : bou_100 Z y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y = 0 := by
  have hinv : admissible_point y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : mem_polar_cone_1 y := mem_polar_cone_of_action_eq_zero hm
  have h1 : matrix_family_bilinear_form y y ≤ 0 := hN y hinv
  rw [pairing_self_eq_norm_sq] at h1
  have h2 : isi_100 y = 0 := by nlinarith [matrix_norm_nonneg y]
  exact gauge_eq_zero_iff.mp h2

theorem endpoint_order_residue_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] [IsEmpty Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α))
    (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1) :
    SquareCornerBounds (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi)
             (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100)))
        (box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 30 / t)) := by
  classical
  set lift_period_matrix : ∀ α, Inv_100 w (ZMod (Q α)) := fun α => (h_loc_9413 α).toEquivariantApproximation.toInv_100 with h_ne_zero_1153
  have h_loc_24984 : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card h_arg_11590 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have h_loc_20222 : ∀ v : ℤ, ∀ X : Box Q, e.finite_polynomial_system_estimate v X = X := by
    intro v X; funext α
    exact e.box_update_apply_of_inactive v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 lift_period_matrix)) = fun _ => Inv_100.wei_100 lift_period_matrix := by
    funext v
    apply invariant_siegel_family_ext_1
    funext X
    show (Inv_100.wei_100 lift_period_matrix).Y (fun o => e.finite_polynomial_system_estimate (ν v) (X o)) = (Inv_100.wei_100 lift_period_matrix).Y X
    simp only [h_loc_20222]
  rw [hz]
  intro X' hX'
  have h_loc_16446 : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [h_loc_16446, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card h_arg_11590) with hI | hI
  ·
    have h_le_6533 : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h_le_6533
    have coordinate_height_bound_one := eq_zero_of_centered_parameter (Z := X')
      ((exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => Inv_100.wei_100 lift_period_matrix)).fix X' hX')
      ((exi_108 (e.ex a wi) (e.extended_padic_condition ha wi) (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => Inv_100.wei_100 lift_period_matrix)).mean X' hX')
    have hz2 := eq_zero_of_centered_parameter (Z := X')
      ((box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).fix X' hX')
      ((box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).mean X' hX')
    rw [coordinate_height_bound_one, hz2, dist_self, h_le_6533]; simp
  · have matrix_comparison_of_local_data : 0 < k := by omega
    have exc_101 : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have h_le_6537 : (0 : ℝ) < t := by exact_mod_cast exc_101
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_thirtieth_power]) sc.cubic_splitting_bound
    have h_loc_9674 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have h_loc_1031 : wit_102 (Inv_100.wei_100 lift_period_matrix) (R / t) (Fintype.card σ * sc.e) :=
      FiniteEnumeration_2.padic_approximation_estimate           h_loc_9413 (⇑(Equiv.refl (Box Q))) (FiniteIndexData.uniform_fibers_of_equiv _) exc_101 h_loc_9674
    have h_loc_14615 : lattice_point_condition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := exists_ad_nilpotent_eigenvector_of_row_pairings v
        intro h
        apply this
        simp only at h
        linarith
    have hX : siegel_uniformization_1 (fun o => e.ex a wi (X' o)) := uniformization_comp_1 (e.extended_padic_condition ha wi) X' hX'
    have h1 := constant_square_corner_bounds          hν h_loc_14615 matrix_comparison_of_local_data exc_101 (Inv_100.wei_100 lift_period_matrix) h_loc_1031 _ hX
    have h2 : dist ((Inv_100.wei_100 lift_period_matrix).Y fun o => e.ex a wi (X' o))
        ((box_index_data e ha (fun α   => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card h_arg_11590) := by
      rw [weighted_box_projection e lift_period_matrix _ hX, box_lift_estimate e ha _ _ X' hX']
      have hme_110 : siegel_uniformization_1 fun o => split_box_coordinates e a Q (X' o) :=
        uniformization_comp_1                 (FiniteIndexData.uniform_fibers_of_equiv (shifted_box_fiber_equiv e a Q)) X' hX'
      have hU : siegel_uniformization_1 fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) :=
        uniformization_comp_1                 (FiniteIndexData.uniform_fibers_of_equiv (box_fiber_equiv e Q)) _ hX
      obtain ⟨h_arg_13115, h_loc_4218⟩ := joint_iff_marginals_and_independence.mp hme_110
      obtain ⟨hUc, -⟩ := joint_iff_marginals_and_independence.mp hU
      set DifferentialGeneratingSystem := induced_siegel_family e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100) with h_le_5518
      have hx : ∀ β, bou_100 (fun o => split_box_coordinates e a Q (X' o) β)
          ((combine_invariant_families_1 e lift_period_matrix β).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) β) ∧
          ((combine_invariant_families_1 e lift_period_matrix β).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) β).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((combine_invariant_families_1 e lift_period_matrix (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (combine_invariant_families_1 e lift_period_matrix (.inr i)).mean _ (hUc _)⟩
          show rel_index_bound_and_finite_cover e Q (e.ex a wi (X' ω)) (.inr i) = rel_index_bound_and_finite_cover e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : split_box_coordinates e a Q (X' ω) (.inr i) = split_box_coordinates e a Q (X' ω') (.inr i) := h
          rw [residue_coordinate_inr, residue_coordinate_inr, h']
      have hx' : ∀ β, bou_100 (fun o => split_box_coordinates e a Q (X' o) β) ((DifferentialGeneratingSystem β).Y fun o => split_box_coordinates e a Q (X' o) β) ∧
          ((DifferentialGeneratingSystem β).Y fun o => split_box_coordinates e a Q (X' o) β).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
        fun β => ⟨(DifferentialGeneratingSystem β).fix _ (h_arg_13115 β), (DifferentialGeneratingSystem β).mean _ (h_arg_13115 β)⟩
      obtain ⟨hd, -, -⟩ := com_125.bounded_coordinate_family_estimate w.A h_loc_4218 hx hx'
      have h_loc_5629 : ∀ β, dist ((combine_invariant_families_1 e lift_period_matrix β).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) β)
          ((DifferentialGeneratingSystem β).Y fun o => split_box_coordinates e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i)) := by
            simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction]
          have hW : siegel_uniformization_1 fun o => (split_box_coordinates e a Q (X' o) (.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i)))) := h_arg_13115 (.inr i)
          have exists_normalized_moment_derivative := uniform_parameter_dist_bound hq (hst i) (h_loc_9413 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have h_loc_24996 : (fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((split_box_coordinates e a Q (X' o) (.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => residue_coordinate_inr e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (combine_invariant_families_1 e lift_period_matrix (.inr i)).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inr i))
            (y := (DifferentialGeneratingSystem (.inr i)).Y fun o => split_box_coordinates e a Q (X' o) (.inr i))
          have hle : dist ((combine_invariant_families_1 e lift_period_matrix (.inr i)).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inr i))
              ((DifferentialGeneratingSystem (.inr i)).Y fun o => split_box_coordinates e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((h_loc_9413 (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y fun o => split_box_coordinates e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [h_loc_24996]
            exact exists_normalized_moment_derivative
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((Inv_100.wei_100 (combine_invariant_families_1 e lift_period_matrix)).Y fun o => rel_index_bound_and_finite_cover e Q (e.ex a wi (X' o)))
          ((Inv_100.wei_100 DifferentialGeneratingSystem).Y fun o => split_box_coordinates e a Q (X' o)) ^ 2 ≤ Fintype.card h_arg_11590 * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ h_arg_11590, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => h_loc_5629 β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card h_arg_11590) := by
        have := sc.ramification_index_pos; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card h_arg_11590) =
        Real.sqrt (Fintype.card h_arg_11590 * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.ramification_index_pos; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card h_arg_11590 := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card h_arg_11590) ≤ Fintype.card h_arg_11590 := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card h_arg_11590))
      have h_loc_21736 : 1 ≤ Real.sqrt (Fintype.card h_arg_11590) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
    calc dist _ _ ≤ dist ((has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => Inv_100.wei_100 lift_period_matrix).Y fun o => e.ex a wi (X' o))
            ((Inv_100.wei_100 lift_period_matrix).Y fun o => e.ex a wi (X' o)) +
          dist ((Inv_100.wei_100 lift_period_matrix).Y fun o => e.ex a wi (X' o))
            ((box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card h_arg_11590) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card h_arg_11590 : ℝ)
        have shifted_commutator_sandwich_eq_zero : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have mul_106 : n * (54 * sc.e) ≤ n * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right h_le_6537]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end ExtendedRiemannHypothesis_1.ModularBlocks
