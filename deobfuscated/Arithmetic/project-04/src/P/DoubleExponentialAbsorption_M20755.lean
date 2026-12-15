import P.PrimeResidueProperty_M71246
import P.RecursiveWeightEstimate_M95958
import P.StrongUniformity_M79720

namespace w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

open Corollaries_1 Corollaries_1.SubspaceDegree w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition Module NumberField

theorem double_exponential_absorption {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 10 ≤ a) (h4 : 4 ≤ a) :
    1000 * 2 ^ 2 ^ a + (2 ^ 2 ^ b) ^ 600 + 20 ≤ 2 ^ 2 ^ c := by
  have h1 : (2 ^ 2 ^ b) ^ 600 ≤ 2 ^ 2 ^ a := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos hb))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h4)
  have h3 : 2 ^ 2 ^ a * 2 ^ 2 ^ a ≤ 2 ^ 2 ^ c := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ha)
  have h5 := Nat.mul_le_mul_right (2 ^ 2 ^ a) h2
  omega

theorem log_size_root_comparison {d : ℕ} (hd : 1 ≤ d) :
    degreeBound_1 modular_degree_bound d + 20 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have h1 : 6 * (60 * d ^ 2) = 360 * d ^ 2 := by ring
  have h2 : 2 ^ (d + 2) ≤ 2 ^ (360 * d ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : 0 < 2 ^ d := Nat.two_pow_pos d
  unfold degreeBound_1 modular_degree_bound iterated_exponential_degree_cutoff
  rw [h1]
  rw [pow_add] at h2
  refine double_exponential_absorption ?_ (by omega) (by omega)
  rw [pow_add]
  omega

theorem strong_uniformity_of_degree_bound (h : weierstrass_bound_spec (degreeBound_1 modular_degree_bound)) : StrongUniformity_2 := by
  intro F _ _ W p hΔ h_loc_15807 hp hB
  have hlt := (log_size_root_comparison finrank_pos).trans_lt hB
  by_cases hD : (p : ℤ) ∣ discr F
  · obtain ⟨e, he, hg⟩ := h F W p hΔ h_loc_15807 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
    exact ⟨e, he, fun g dif_105 => hg ⟨g, dif_105.resolve_right (not_not.2 hD)⟩⟩
  · obtain ⟨e, he, hg⟩ := elliptic_bound_add_twenty h F W p hΔ h_loc_15807 hp hlt hD
    exact ⟨e, he, fun g _ => hg g⟩

theorem admissible_vector_of_uniform_bound
    (h : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N m : ℕ),
      finrank ℚ K ≤ m → weierstrass_curve_condition_1 W → residue_matrix_condition_6.curve_level_condition W N → (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 *
        (2 * 180 * (residue_matrix_condition_6.is_admissible_complex_vector (rational_height_bound_2 (6 * m)) 1 (finrank ℚ K) : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * 180 : ℝ)) :
    elliptic_bound_condition modular_degree_bound := by
  intro F _ _ W T m hΔ h_loc_15807 hm hT
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have h1 := h F W (addOrderOf T) m hm h_loc_15807 ⟨T, rfl, hT⟩
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (explicit_estimate_le_modular_degree_bound hm)
  generalize residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2 = k at h1 ⊢
  exact_mod_cast h1

end w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition
