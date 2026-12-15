import P.NullOfIndexLe_M20350
import P.ExistsAdjoinCoeffsOfValuationCover_M09223

noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 w_arith w_arith.E MvPolynomial

private theorem card_augmented_index_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (tower_index ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (homogeneous_extension_parameter_space κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ polynomial_degree_bound_12 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have h_loc_20446 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have h_le_515 : k ≤ k * k := Nat.le_mul_self k
  have h_le_8543 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [polynomial_degree_bound_12, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem tower_polynomial_bound_of_card_le (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : finite_atlas_condition (tower_index ι φ s) (homogeneous_extension_parameter_space κ φ s) φ n s (polynomial_degree_bound_12 k) J₀ Q) :
    DifferentialHypotheses ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_9014
  obtain ⟨-, -, -, -, -, h_le_515, hk⟩ := tower_index_card_bounds hι hκ hφ hn hnk hs
  have hC : ConstantTuple_1.packing_polynomial_bounds s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans blo_104
  have h_loc_7132 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have h_loc_16021 : (J₀ : ℝ) ≤ polynomial_index_bound_2 k * J := by
    have h : (1 : ℝ) ≤ polynomial_index_bound_2 k := by unfold polynomial_index_bound_2; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans blo_104).trans (le_mul_of_one_le_left h_loc_7132.le h)
  obtain ⟨hτ', mat_106, first_period_eq, h_loc_3483⟩ := polynomial_family_height_estimate hι hκ hφ hn hnk hs h_loc_7132 hC hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF (polynomial_index_bound_2 k * J) (tower_generator_index s)
    (fun j f => eval z (u j f)) g (tower_coordinate_data n k τ u) (weighted_coefficient k γ) (integer_polynomial_evaluation s z u M)
    h_loc_16021 hτ' mat_106 first_period_eq h_loc_3483
  obtain ⟨p, hp, h_arg_894, hkp, h_loc_5765⟩ := szp_100 (tower_coordinates n k q J z u)
    (auxiliary_index_weight n k q J τ z u) (weighted_coordinate_polynomial n k τ ρ u)
    (fun l => polynomial_family_parameter_extension hι hκ hφ hn hnk hs hJ' le_rfl hC hq rat_norm_inv_two_le_one l)
    (fun i => polynomial_family_auxiliary_estimate hι hκ hφ hn hnk hs hJ' le_rfl hC hq rat_norm_inv_two_le_one i)
    (fun j hj f => eval_coordinate_generator z u hj f)
  refine ⟨p, hp, fun hd => h_arg_894 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    h_le_515.trans hkp, ?_⟩
  exact polynomial_family_evaluation_bound hι hκ hφ hn hnk hs h_loc_7132 hC p (fun h => h_arg_894 (dvd_mul_of_dvd_left h _))
    h_loc_5765

theorem weighted_order_bound_holds : weighted_order_bound.finite_log_condition_1 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', h_le_5654⟩ := card_augmented_index_le (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    tower_index_card_bounds (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (polynomial_degree_bound_12 k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (polynomial_degree_bound_12 k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (tower_polynomial_bound_of_card_le ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) h_le_5654 hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end ExplicitBounds_1.polynomial_lifting_property
