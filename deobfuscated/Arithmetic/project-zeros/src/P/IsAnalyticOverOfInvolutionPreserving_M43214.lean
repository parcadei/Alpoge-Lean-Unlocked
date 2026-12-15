module

public import P.NoetherianSetSystem_M91757
public import P.ExistsSimultaneousValuationDecompositi_M04182
public import P.ExistsFractionOfAdjoinEq_M79079
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

private lemma bilinear_transform_two_apply {S : Type*} [CommRing S] {r : ℕ} (Z : Fin (r + 1) → S) (i : Fin (r + 1)) :
    bilinear_map_mem_of_compatible 2 Z i = Z i.rev := by
  have h2 : faithful_killing_representation 2 = none := rfl
  simp [bilinear_map_mem_of_compatible, generator_matrix, h2, Matrix.mulVec, dotProduct]

private def is_analytic_over_of_involution_preserving {r : ℕ} (z : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ := fun i => z i.rev

private lemma linear_forms_involutive {r : ℕ} (z : Fin (r + 1) → ℤ) : is_analytic_over_of_involution_preserving (is_analytic_over_of_involution_preserving z) = z := by
  funext i; simp [is_analytic_over_of_involution_preserving]

private lemma gaussian_quadratic_form_eq {r : ℕ} (s : ℝ) (y : Fin (r + 1) → ℤ) :
    exists_simultaneous_valuation_decomposition (exists_fraction_of_adjoin_eq r 2 le_rfl) s (is_analytic_over_of_involution_preserving y) = Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * s ^ 2)) := by
  have hsum : ∑ k, (exists_fraction_of_adjoin_eq r 2 le_rfl *ᵥ fun l => ((is_analytic_over_of_involution_preserving y l : ℤ) : ℝ)) k ^ 2 =
      ApproximateQuadraticForm r (fun l => (y l : ℝ)) := by
    rw [← sum_sq_inverse_mul_vec r 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := inverse_matrix_mul_vec_cast r 2 (le_refl (r + 1)) (fun l => (y l : ℝ)) k
    simp only [Fin.castLE_refl] at h
    rw [← h]
    congr 2
    funext l
    rw [bilinear_transform_two_apply]
    rfl
  unfold exists_simultaneous_valuation_decomposition
  rw [hsum]

private lemma sd_pos {r : ℕ} (l : Fin (r + 1)) : 0 < sd r 2 l :=
  lt_of_lt_of_le (by positivity) (third_pow_le_sd r 2 l)

private lemma div_abs_eq_mul_sd {r : ℕ} (s : ℝ) (l : Fin (r + 1)) :
    s / |exists_fraction_of_adjoin_eq r 2 le_rfl l l| = s * sd r 2 l := by
  have h := diagonal_entry_eq_inv r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h, abs_of_pos (by have := sd_pos l; positivity)]
  field_simp

private lemma diagonal_generator_ne_zero {r : ℕ} (l : Fin (r + 1)) : exists_fraction_of_adjoin_eq r 2 le_rfl l l ≠ 0 := by
  have h := diagonal_entry_eq_inv r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h]
  have := sd_pos l
  positivity

private lemma gaussian_sum_le_product {r : ℕ} {s : ℝ} (hs : 0 < s) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ y ∈ t, Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * s ^ 2)) ≤
      ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) := by
  have hinj : Set.InjOn (is_analytic_over_of_involution_preserving (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← linear_forms_involutive a, h, linear_forms_involutive]
  have h := lower_triangular_gaussian_bound (exists_fraction_of_adjoin_eq r 2 le_rfl) (fun k l exists_compatible_local_transform => fraction_eq_zero_of_lt r 2 le_rfl exists_compatible_local_transform) diagonal_generator_ne_zero hs
    (t.image is_analytic_over_of_involution_preserving)
  rw [Finset.sum_image hinj] at h
  simp only [gaussian_quadratic_form_eq, div_abs_eq_mul_sd] at h
  exact h

private lemma exists_gaussian_sum_ge_product {r : ℕ} {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l : Fin (r + 1), 1 ≤ s * sd r 2 l * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin (r + 1) → ℤ), ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) - 1) ≤
      ∑ y ∈ t, Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * s ^ 2)) + δ := by
  obtain ⟨t, ht⟩ := exists_finite_gaussian_approximation (exists_fraction_of_adjoin_eq r 2 le_rfl) (fun k l exists_compatible_local_transform => fraction_eq_zero_of_lt r 2 le_rfl exists_compatible_local_transform)
    diagonal_generator_ne_zero hs (fun l => by rw [div_abs_eq_mul_sd]; exact h1 l) hδ
  refine ⟨t.image is_analytic_over_of_involution_preserving, ?_⟩
  have hinj : Set.InjOn (is_analytic_over_of_involution_preserving (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← linear_forms_involutive a, h, linear_forms_involutive]
  rw [Finset.sum_image hinj]
  simp only [div_abs_eq_mul_sd] at ht
  convert ht using 3 with z _
  rw [← gaussian_quadratic_form_eq, linear_forms_involutive]

private lemma exp_sum_quadratic_eq_prod {r κ : ℕ} (s : ℝ) (Y : Fin κ → Fin (r + 1) → ℤ) :
    Real.exp (-NoetherianSetSystem r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      ∏ k, Real.exp (-ApproximateQuadraticForm r (fun l => (Y k l : ℝ)) / (2 * s ^ 2)) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [NoetherianSetSystem, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]

private lemma sum_by_antidiagonals {r κ : ℕ} (s : ℝ) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ Y ∈ Fintype.piFinset (fun _ : Fin κ => t), Real.exp (-NoetherianSetSystem r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      (∑ y ∈ t, Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * s ^ 2))) ^ κ := by
  classical
  simp only [exp_sum_quadratic_eq_prod]
  rw [← Finset.prod_univ_sum (fun _ : Fin κ => t)
    (fun _ y => Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * s ^ 2)))]
  simp

private lemma log_sub_two_div_le_log_pred {σ : ℝ} (hσ : 2 ≤ σ) : Real.log σ - 2 / σ ≤ Real.log (σ - 1) := by
  have h_le_6533 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hσ1 h_le_6533)
  rw [Real.log_div hσ1.ne' h_le_6533.ne', inv_div] at h
  have h2 : -(2 / σ) ≤ 1 - σ / (σ - 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : 1 - σ * (σ - 1)⁻¹ = -(σ - 1)⁻¹ := by field_simp; ring
    rw [e1, neg_le_neg_iff, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ1 h_le_6533]
    linarith
  linarith

theorem exists_nonempty_lattice_system {r κ : ℕ} (hκ : 1 ≤ κ) {R : ℝ} (hR : 0 < R)
    (hσ : ∀ l : Fin (r + 1),
      14 * (((r + 1) * κ : ℕ) : ℝ) ≤ R * sd r 2 l * Real.sqrt (2 * Real.pi)) :
    ∃ E : Finset (Fin κ → Fin (r + 1) → ℤ), E.Nonempty ∧
      (∀ y ∈ E, NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) < 8 * (((r + 1) * κ : ℕ) : ℝ) * R ^ 2) ∧
      (∑ y ∈ E, NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card ≤
        Real.log E.card - κ * ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) +
          Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 2 := by
  classical
  set n : ℕ := (r + 1) * κ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR : (n : ℝ) = ((r : ℝ) + 1) * κ := by rw [hn]; push_cast; ring
  set σ : Fin (r + 1) → ℝ := fun l => R * sd r 2 l * Real.sqrt (2 * Real.pi) with h_arg_14565
  have h_loc_5199 : ∀ l, 14 * (n : ℝ) ≤ σ l := hσ
  have h_le_1324 : ∀ l, 14 ≤ σ l := fun l => by linarith [h_loc_5199 l]
  set P : ℝ := ∏ l, (σ l - 1) with hP
  have h_lt_117 : 0 < P := Finset.prod_pos fun l _ => by linarith [h_le_1324 l]
  have h_lt_659 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  obtain ⟨t, ht⟩ := exists_gaussian_sum_ge_product (r := r) hR (fun l => by linarith [h_le_1324 l])
    (δ := P / (4 * κ)) (by positivity)
  set A := ∑ y ∈ t, Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * R ^ 2)) with hA
  set B := ∑ y ∈ t, Real.exp (-ApproximateQuadraticForm r (fun l => (y l : ℝ)) / (2 * (Real.sqrt 2 * R) ^ 2)) with hB
  set T := Fintype.piFinset (fun _ : Fin κ => t) with hT
  set q : (Fin κ → Fin (r + 1) → ℤ) → ℝ := fun Y => NoetherianSetSystem r κ (fun k l => (Y k l : ℝ)) / (2 * R ^ 2)
    with hq
  have tan_101 : ∀ Y, 0 ≤ q Y := fun Y => by
    have := noetherian_set_system_nonneg r κ (fun k l => (Y k l : ℝ)); positivity
  have h_loc_24232 : ∑ Y ∈ T, Real.exp (-q Y) = A ^ κ := by
    rw [← sum_by_antidiagonals]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hq, neg_div]
  have h_loc_16756 : ∑ Y ∈ T, Real.exp (-q Y / 2) = B ^ κ := by
    rw [← sum_by_antidiagonals]
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [hq]; ring
  have h_le_1774 : 3 / 4 * P ^ κ ≤ A ^ κ := by
    have h_mem_166 : P * (1 + -(1 / (4 * κ))) ≤ A := by
      have : P * (1 + -(1 / (4 * κ))) = P - P / (4 * κ) := by field_simp; ring
      rw [this]; linarith
    have hb := one_add_mul_le_pow (a := -(1 / (4 * (κ : ℝ))))
      (by have : 1 / (4 * (κ : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith) κ
    have hk : (1 : ℝ) + κ * -(1 / (4 * κ)) = 3 / 4 := by field_simp; ring
    rw [hk] at hb
    have h0 : 0 ≤ P * (1 + -(1 / (4 * κ))) := by
      have : 1 / (4 * (κ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc 3 / 4 * P ^ κ ≤ (1 + -(1 / (4 * κ))) ^ κ * P ^ κ :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (P * (1 + -(1 / (4 * κ)))) ^ κ := by rw [mul_pow]; ring
      _ ≤ A ^ κ := pow_le_pow_left₀ h0 h_mem_166 κ
  have h_le_2440 : B ^ κ ≤ (9 / 5 : ℝ) ^ n * P ^ κ := by
    have h_loc_22652 := gaussian_sum_le_product (r := r) (by positivity : 0 < Real.sqrt 2 * R) t
    have hfac : ∀ l, Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1 ≤
        9 / 5 * (σ l - 1) := fun l => by
      have det_eq_weight_two_minor : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h_loc_16296 : 0 ≤ σ l := by linarith [h_le_1324 l]
      have : Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) = Real.sqrt 2 * σ l := by
        simp only [h_arg_14565]; ring
      rw [this]; nlinarith [h_le_1324 l]
    have height_bound_prod : ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) ≤
        (9 / 5 : ℝ) ^ (r + 1) * P := by
      calc ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1)
          ≤ ∏ l : Fin (r + 1), (9 / 5 * (σ l - 1)) :=
            Finset.prod_le_prod₀ (fun l _ => by
              have := sd_pos l; positivity) (fun l _ => hfac l)
        _ = (9 / 5 : ℝ) ^ (r + 1) * P := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc B ^ κ ≤ ((9 / 5 : ℝ) ^ (r + 1) * P) ^ κ := pow_le_pow_left₀ hB0 (h_loc_22652.trans height_bound_prod) κ
      _ = (9 / 5 : ℝ) ^ n * P ^ κ := by rw [mul_pow, ← pow_mul]
  have intertwine_transformed_operator : (9 / 5 : ℝ) * Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2), h2]
    nlinarith
  have htail : ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y) ≤ 1 / 4 * P ^ κ := by
    calc ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y)
        ≤ ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-2 * n) * Real.exp (-q Y / 2) := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hY' := (Finset.mem_filter.mp hY).2
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∑ Y ∈ T, Real.exp (-2 * n) * Real.exp (-q Y / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = Real.exp (-2 * n) * B ^ κ := by rw [← Finset.mul_sum, h_loc_16756]
      _ ≤ Real.exp (-2 * n) * ((9 / 5 : ℝ) ^ n * P ^ κ) :=
          mul_le_mul_of_nonneg_left h_le_2440 (Real.exp_pos _).le
      _ = ((9 / 5 : ℝ) * Real.exp (-2)) ^ n * P ^ κ := by
          rw [mul_pow, show (-2 * (n : ℝ)) = n * (-2) by ring, Real.exp_nat_mul]; ring
      _ ≤ (1 / 4) ^ n * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) intertwine_transformed_operator n) (by positivity)
      _ ≤ 1 / 4 * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num)
            (by omega)) (by positivity)
  set U := T.filter (fun Y => q Y < 4 * (n : ℝ)) with hU
  have hW : P ^ κ / 2 ≤ ∑ Y ∈ U, Real.exp (-q Y) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not T (fun Y => q Y < 4 * (n : ℝ))
      (fun Y => Real.exp (-q Y))
    rw [h_loc_24232] at hsplit
    linarith
  have h_loc_13875 : 0 < ∑ Y ∈ U, Real.exp (-q Y) := lt_of_lt_of_le (by positivity) hW
  have hM : (((4 * n : ℕ)) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  obtain ⟨E, h_le_374, h_ne_zero_894, h_loc_21451⟩ := exists_subset_mean_le_log_card U q (4 * n) (by omega) (fun Y _ => tan_101 Y)
    (fun Y hY => by rw [hM]; exact (Finset.mem_filter.mp hY).2) h_loc_13875
  refine ⟨E, h_ne_zero_894, fun Y hY => ?_, ?_⟩
  · have h := (Finset.mem_filter.mp (h_le_374 hY)).2
    simp only [hq] at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  ·
    have h_le_1078 : κ * ∑ l, Real.log (σ l) - 1 / 7 - Real.log 2 ≤
        Real.log (∑ Y ∈ U, Real.exp (-q Y)) := by
      have h1 : Real.log (P ^ κ / 2) ≤ Real.log (∑ Y ∈ U, Real.exp (-q Y)) :=
        Real.log_le_log (by positivity) hW
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
        hP, Real.log_prod (fun l _ => by linarith [h_le_1324 l])] at h1
      have h2 : ∑ l, (Real.log (σ l) - 2 / σ l) ≤ ∑ l, Real.log (σ l - 1) :=
        Finset.sum_le_sum fun l _ => log_sub_two_div_le_log_pred (by linarith [h_le_1324 l])
      have h3 : (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l ≤ 1 / 7 := by
        have h4 : ∑ l : Fin (r + 1), 2 / σ l ≤ ∑ _l : Fin (r + 1), 2 / (14 * (n : ℝ)) :=
          Finset.sum_le_sum fun l _ =>
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (h_loc_5199 l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
        have h5 : (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) = 1 / 7 := by
          rw [hnR]; push_cast; field_simp; ring
        calc (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l
            ≤ (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left h4 h_lt_659.le
          _ = 1 / 7 := h5
      rw [Finset.sum_sub_distrib] at h2
      nlinarith
    have exc_100 := Real.log_two_lt_d9
    rw [hM] at h_loc_21451
    have : Real.log (4 * (n : ℝ)) = Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) := rfl
    simp only [h_arg_14565] at h_le_1078
    linarith

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags
