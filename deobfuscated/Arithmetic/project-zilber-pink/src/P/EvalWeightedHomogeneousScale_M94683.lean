module

public import P.ExistsPeriodEndomorphism_M01150
import P.MemCoordinateProductIff_M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} {y z : A.M.F} {R₀ R₁ e : ℕ}

def residue_basis_lifts_of_injective_matrix (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def eval_weighted_homogeneous_scale (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem residue_basis_bound {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : rational_matrix_height_bound (residue_basis_lifts_of_injective_matrix x R₀ e j) 1 := by
  intro k i
  simp only [residue_basis_lifts_of_injective_matrix, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem map_residue_basis_le (hy : weighted_atlas_transform.is_bounded_integral_filtration y R₀) (x : ℚ) (j : ℕ) :
    (exists_nonzero_coeff_expansion y R₀ e).map (residue_basis_lifts_of_injective_matrix x R₀ e j) ≤ odd_block_subobject y R₀ := by
  refine map_le_of_entrywise_le fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [residue_basis_lifts_of_injective_matrix, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem eval_weight_factorization {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    exists_eval_sub_eq_sum a c q e j i =
      eval_weighted_homogeneous_scale c (c / a) R₀ e j * (rational_row_matrix (c / a) R₀ * residue_basis_lifts_of_injective_matrix (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [binomial_matrix_entry h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [residue_basis_lifts_of_injective_matrix, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [rational_row_matrix, residue_basis_lifts_of_injective_matrix, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, eval_weighted_homogeneous_scale, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem log_eval_weight {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (eval_weighted_homogeneous_scale c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [eval_weighted_homogeneous_scale]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : SubspaceDegree A) {Γ : A.M.Sub (Fin e)}

theorem subgroup_image_bound {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.GeneratedSublattice Γ)
    (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R₀) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (le : Γ ≤ exists_nonzero_coeff_expansion y R₀ e)
    (top : Γ.map (exists_eval_sub_eq_sum (a : ℚ) c (2 * R₁) e) ⊔ weighted_atlas_transform.exists_common_integral_basis z R₁ = ⊤) {m : ℝ}
    (h_loc_12558 : d.rational_matrix_weight_1 (odd_block_subobject y R₀) (rational_row_matrix (c / a) R₀) ≤ y.mul_volume_ball_le_lintegral_of_circle_average * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.rational_matrix_weight_1 (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) (fromCols (exists_eval_sub_eq_sum (a : ℚ) c (2 * R₁) e) (q • 1)) -
        Fin_101.eta_100 (weighted_atlas_transform.exists_common_integral_basis z R₁) * Real.log q ≤
      ∑ j, prime_coordinate_weight_1 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) * Real.log (c / a)) -
        d.leading_derivative_estimate z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) +
        3 * scaled_observable_preserves_invariant_tensors ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have aev_102 (j : Fin (2 * R₁)) : 0 < eval_weighted_homogeneous_scale c (c / a) R₀ e j := by
    unfold eval_weighted_homogeneous_scale
    positivity
  obtain ⟨q, hq, hn⟩ := exists_period_endomorphism (rational_row_matrix (c / a) R₀) aev_102
  refine ⟨q, hq, ?_⟩
  have h_loc_5334 := generated_odd_block exists_map_of_commuting_action R₀
  have ht := map_odd_block_eq_top hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.GeneratedSublattice (z.step (R₁ - j)) := finite_of_separating_valuations.2 _
  have exists_complementary_rank_minor := generated_sublattice_matrix_estimate d hΓ h_loc_5334 ht hU (q := q) (ne_of_gt <| aev_102 ·) (residue_basis_bound hx1 ·)
    (fun _ => (map_monomial_1 _ le).trans (map_residue_basis_le hy _ _))
    (eval_weight_factorization (by positivity) (by positivity) he)
    (by rw [map_sum_index_from_cols, map_unit_smul hq.ne'.isUnit, int_102.Sub.map_one_1]; exact top)
  simp only [Fintype.card_fin] at exists_complementary_rank_minor
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at exists_complementary_rank_minor
  rw [SubspaceDegree.leading_derivative_estimate]
  set S₀ := odd_block_subobject y R₀
  set t := rational_row_matrix (c / a) R₀
  have eve_101 : ∀ j : Fin (2 * R₁),
      d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ (z.step (R₁ - j))) (fromCols (eval_weighted_homogeneous_scale c (c / a) R₀ e j • t) (q • 1)) ≤
      prime_coordinate_weight_1 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) * Real.log (c / a)) -
        (d.finite_support_mul_log_norm S₀ t (z.step (R₁ - j)) - Fin_101.eta_100 (z.step (R₁ - j)) * (y.mul_volume_ball_le_lintegral_of_circle_average * Real.log (c / a))) +
        Fin_101.eta_100 (z.step (R₁ - j)) * Real.log q + (m + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) := fun j => by
    have h := scaled_columns_weight_le d h_loc_5334 ht (hU j) (aev_102 j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_eval_weight ha hc] at h
    rw [prime_coordinate_weight_1]
    linear_combination h + h_loc_12558
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => eve_101 j
  rw [sum_int_ioc_eq_sum_range_reverse R₁ fun s : ℝ =>
    d.finite_support_mul_log_norm S₀ t (z.step s) - Fin_101.eta_100 (z.step s) * (y.mul_volume_ball_le_lintegral_of_circle_average * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [weighted_atlas_transform.exists_common_integral_basis, weighted_atlas_transform.rank_direct_sum_eq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end IntegralMatrices
end Ari_102
