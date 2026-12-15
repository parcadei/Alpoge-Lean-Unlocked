import P.NumberFieldPolynomialCondition_M01500
import P.MvPolynomialSystemCondition_M49028
import P.AugmentedCoordinateLevelWeightBounds_M29261

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

private theorem map_augmented_coordinates {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (augmented_coordinates_1 z U V l)) = augmented_coordinates_1 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_extend_polynomial_family {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extend_polynomial_family ρ u m i)) = extend_polynomial_family (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extend_polynomial_family, map_rename]
  · simp [extend_polynomial_family]

private theorem is_unit_of_prod_is_unit {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem polynomial_condition_of_height_bounds (hP : homogeneous_base_change_condition) (hN : number_field_logarithmic_bounds) (h_loc_18029 : augmented_coordinate_level_weight_bounds) (h_loc_7240 : polynomial_product_condition_2)
    (hSt : polynomial_invariance_condition) (hK : polynomial_system_specialization_condition) : polynomial_height_bound_of_degree_bound := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs blo_104
  intro z ρ u g τ γ M hz hρ hu hM h_loc_9014
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_loc_16021, h_le_2507, hB', h_le_3510, polynomial_continuity_10⟩ := hN F B k J hk blo_104
  have h_mem_2091 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ log_residue_norm (z (u j)) ≤ log_residue_norm U ∧
      lie_hom_of_commutator U ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧ lie_hom_of_commutator V ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
      lie_hom_of_commutator m ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ∧ log_residue_norm m ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m h_arg_5561 using h_mem_2091
  have h_le_8571 : k ≤ polynomial_complexity_step k := by unfold polynomial_complexity_step; nlinarith
  have h_le_492 : 3 * k ≤ polynomial_complexity_step k := by unfold polynomial_complexity_step; nlinarith
  have h_le_1564 : Fintype.card (level_index_type ι s) ≤ polynomial_complexity_step k := by
    simp only [level_index_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_le_7361 : Fintype.card (level_index_1 κ s) ≤ polynomial_complexity_step k := by
    simp only [level_index_1, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (polynomial_complexity_step k) ≤ degree_bound_of_function B k := by
    unfold degree_bound_of_function polynomial_complexity_step
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_le_of_size_bound := h_loc_18029 F ι s J z u τ U V h_loc_16021 polynomial_continuity_10 hz fun j => ⟨(h_arg_5561 j).2.2.2.2.1, (h_arg_5561 j).2.2.2.2.2.1⟩
  have exists_bounded_automorphy_factor_1 := h_loc_7240 F ι κ s k (degree_bound_of_function B k) (B (polynomial_complexity_step k)) J z ρ u U V m hk hQ h_loc_16021 hρ fun j =>
    ⟨(h_arg_5561 j).1, (mul_le_mul_of_nonneg_left (h_arg_5561 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_arg_9578⟩ := hSt F ι s k J z u g γ M U V m hk hs h_loc_16021 h_le_3510
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_loc_9014
    fun j => ⟨(h_arg_5561 j).2.1, (h_arg_5561 j).2.2.1, (h_arg_5561 j).2.2.2.1, (h_arg_5561 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_loc_5765⟩ := hB F (level_index_type ι s) (level_index_1 κ s) n s (polynomial_complexity_step k) (2 * J) h_le_1564 h_le_7361 hn
    (hnk.trans h_le_8571) (hs.trans h_le_8571) h_le_2507 (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_le_of_size_bound exists_bounded_automorphy_factor_1 hst hM' h_arg_9578
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_le_8571 hkp, ?_⟩
  rw [map_augmented_coordinates, map_extend_polynomial_family] at h_loc_5765
  refine hK p ι κ n s k (polynomial_complexity_step k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_le_492 ?_ (fun j hj => (hu j hj).1) h_loc_5765
  have height_bound_prod : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_of_prod_is_unit _ height_bound_prod

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
