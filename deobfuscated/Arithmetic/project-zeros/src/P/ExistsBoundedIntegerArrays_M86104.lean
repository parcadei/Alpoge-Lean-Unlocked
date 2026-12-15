module
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.ExistsUniformApproximationExponent_M63189
import P.LinearFractionNatDegreeLeOne_M46889
import P.NoetherianSetSystem_M91757
import P.SdPos_M27174
import P.IsAnalyticOverOfInvolutionPreserving_M43214

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

theorem exists_bounded_integer_arrays : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (h_loc_12532 : ℝ), E.Nonempty ∧
      h_loc_12532 ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_loc_12532) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, exists_bounded_projective_scaling v * ∑ i : Fin r,
            Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (rational_matrix_point_condition r : ℝ) * recursive_weight_bound + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, analytic_geometry, hQ⟩ := quadratic_form_norm_comparison
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : rational_matrix_point_condition 0 = 0 := by
        unfold rational_matrix_point_condition
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have h_le_7366 : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have h_le_2494 : 1 ≤ C0 ^ r := one_le_pow₀ analytic_geometry
  have h_le_932 : 0 ≤ C0 ^ r := zero_le_one.trans h_le_2494
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h_le_8226 : 1 ≤ P := h_le_2494.trans hP1
  set R : ℝ := 15 * d * P with hR
  have h_lt_205 : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have h_loc_24654 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := third_pow_le_sd r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (BoundaryClosedFlags.sd_pos_1 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, h_loc_24654, h_le_2494, exists_normalized_moment_derivative]
  obtain ⟨E, h_ne_zero_894, h_le_784, h_arg_7120⟩ := BoundaryClosedFlags.exists_nonempty_lattice_system hκ h_lt_205 (fun l => hσ 2 l)
  rw [← hd] at h_le_784 h_arg_7120
  have h_le_1527 : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg h_lt_205.le (by nlinarith only [exists_normalized_moment_derivative, h_le_932])
  refine ⟨E, R * (8 * d * C0 ^ r), h_ne_zero_894, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := h_le_784 y hy
    have h_loc_21069 : ∀ x : Fin (r + 1) → ℝ, 0 ≤ ApproximateQuadraticForm r x := fun x => by
      rw [← sum_sq_inverse_mul_vec r 0 x]; positivity
    have hk : ApproximateQuadraticForm r (fun l => (y k l : ℝ)) ≤ BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) := by
      unfold BoundaryClosedFlags.NoetherianSetSystem
      exact Finset.single_le_sum (f := fun k => ApproximateQuadraticForm r (fun l => (y k l : ℝ)))
        (fun k _ => h_loc_21069 _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have h_loc_9582 : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [exists_normalized_moment_derivative, h_le_2494]
    have h_loc_102 : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [h_loc_9582]
    have hlo_156 : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) h_le_932
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := hlo_156
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left h_loc_102 (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg h_le_1527)
  intro N _
  haveI : Nonempty E := h_ne_zero_894.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have lie_103 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hlo_118 : R ≠ 0 := h_lt_205.ne'
  have h_loc_19003 : 0 < (N : ℝ) * R := mul_pos (by linarith) h_lt_205
  have h1 := BoundaryClosedFlags.bilinear_array_entropy_bound (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => lift_residue_array (N := N) ω.1.1 ω.2) h_loc_19003
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (lift_residue_array (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (lift_residue_array (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [lift_residue_array, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have h_loc_21966 : BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (lift_residue_array (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * BoundaryClosedFlags.NoetherianSetSystem r κ (y + u) := by
      rw [hT, BoundaryClosedFlags.quadratic_form_smul_3]
    obtain ⟨X, hX2, hXe⟩ := BoundaryClosedFlags.quadratic_form_add_expansion_1 r κ y u
    have hy0 := BoundaryClosedFlags.noetherian_set_system_nonneg r κ y
    have hu0 := BoundaryClosedFlags.noetherian_set_system_nonneg r κ u
    have hyb : BoundaryClosedFlags.NoetherianSetSystem r κ y < 8 * d * R ^ 2 := h_le_784 _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have h_loc_20506 : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) h_loc_20506.le
      have h_loc_21736 : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one h_loc_20506]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, h_loc_21736]
    have residue_matrix_finset_property : ∀ k, ApproximateQuadraticForm r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs h_le_932]
    have valuation_polynomial_data : BoundaryClosedFlags.NoetherianSetSystem r κ u ≤ P * d := by
      calc BoundaryClosedFlags.NoetherianSetSystem r κ u = ∑ k, ApproximateQuadraticForm r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => residue_matrix_finset_property k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_le_7366]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have h_loc_18133 : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h_le_8226]) h_le_8226
    have h_le_389 : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [h_le_8226])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left h_loc_18133 (sq_nonneg d), h0]
    have h_le_5875 : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ BoundaryClosedFlags.NoetherianSetSystem r κ y * BoundaryClosedFlags.NoetherianSetSystem r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le valuation_polynomial_data hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [exists_normalized_moment_derivative])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have h_le_8419 : X ≤ R ^ 2 / 5 := by
      nlinarith only [h_le_5875, mul_le_mul_of_nonneg_left h_le_389 (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have h_loc_3070 : BoundaryClosedFlags.NoetherianSetSystem r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [h_le_8226]) (by linarith only [exists_normalized_moment_derivative])
      nlinarith only [valuation_polynomial_data, h_le_389, mul_le_mul_of_nonneg_left exists_normalized_moment_derivative h0, sq_nonneg R]
    have h_loc_4634 : 0 < 2 * R ^ 2 := by positivity
    rw [h_loc_21966, hXe]
    rw [show (N : ℝ) ^ 2 * (BoundaryClosedFlags.NoetherianSetSystem r κ y + 2 * X + BoundaryClosedFlags.NoetherianSetSystem r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (BoundaryClosedFlags.NoetherianSetSystem r κ y + 2 * X + BoundaryClosedFlags.NoetherianSetSystem r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ h_loc_4634.ne', div_le_div_iff_of_pos_right h_loc_4634]
    linarith only [h_le_8419, h_loc_3070, sq_nonneg R]
  have h_loc_22474 : (0 : ℝ) < E.card := by exact_mod_cast h_ne_zero_894.card_pos
  have h_loc_9729 : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have h_loc_3950 : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (lift_residue_array (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have h_loc_14243 : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => BoundaryClosedFlags.NoetherianSetSystem r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := h_loc_14243
      _ = _ := by field_simp
  have h_loc_14562 : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have module_condition_of_valuation_and_aut := BoundaryClosedFlags.sd_pos_1 r v l
    have det_eq_weight_two_minor : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos h_lt_205 module_condition_of_valuation_and_aut) det_eq_weight_two_minor
    have h1 := BoundaryClosedFlags.log_mul_add_one_le hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos h_lt_205 module_condition_of_valuation_and_aut).ne' det_eq_weight_two_minor.ne', Real.log_mul hlo_118 module_condition_of_valuation_and_aut.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (rational_matrix_point_condition r : ℝ) * recursive_weight_bound) := by
    calc _ ≤ ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings v l) (h_loc_14562 l))
            (BoundaryClosedFlags.projective_scaling_pos v).le
      _ = (∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [weighted_log_sum_bound_2 r 2]
          simp only [BoundaryClosedFlags.sum_reverse_range_eq_triangular]
          rw [← Finset.sum_mul, BoundaryClosedFlags.sum_projective_weights_1]
          ring
  have h_loc_16342 : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have det_eq_weight_two_minor : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have module_condition_of_valuation_and_aut := BoundaryClosedFlags.sd_pos_1 r 2 l
      rw [Real.log_mul (mul_pos h_lt_205 module_condition_of_valuation_and_aut).ne' det_eq_weight_two_minor.ne', Real.log_mul hlo_118 module_condition_of_valuation_and_aut.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h_loc_16342] at h_arg_7120
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      Ari_102.complex_function_condition_2.thi_100 (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold Ari_102.complex_function_condition_2.thi_100
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [Ari_102.complex_function_condition_2.entropy_uniform hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul h_loc_22474.ne' (pow_ne_zero _ (pow_ne_zero _ lie_103)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h_le_6141 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have h_loc_8506 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [h_le_7366]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left h_loc_3950 hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 h_loc_8506
  have root_pairing_trichotomy_2 := mul_le_mul_of_nonneg_left h_arg_7120 hr0
  rw [hc0] at A2
  linarith only [A1, A2, root_pairing_trichotomy_2, h_le_6141, hr0]

end ExtendedRiemannHypothesis_1.Filter
