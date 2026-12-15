module
public import P.FixesPointIffRepresentative_M98743
public import P.IntegralPrimePowerDivModularValue_M03446
import P.ModularTorsionValueSmul_M34984
import P.UpperHalfPlaneValueNeZero_M43155
import P.LatticeAddOrSubOfWpEq_M67596
import P.ModularDiscriminantRhoEqZero_M94054

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma reduce_matrix_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma modular_mul_vec_ne_zero (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← reduce_matrix_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma reduce_neg_mul_vec (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma reduce_one_mul_vec (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma torsion_value_transform {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ special_linear_representatives c)
    (a : Fin 2 → ZMod p) :
    modular_torsion_value p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point c) =
      automorphy_factor U (upper_half_plane_point c) ^ 2 * modular_torsion_value p a (upper_half_plane_point c) := by
  have h := modular_torsion_value_smul p U a (upper_half_plane_point c)
  rwa [(fixes_point_iff_representative c U).2 hU] at h

private lemma torsion_integrality_at_modular_point (h_loc_3705 : number_field_dedekind_condition) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ special_linear_representatives c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : modular_discriminant (upper_half_plane_point c) ∈ prime_complex_subring p) {U : SL(2, ℤ)}
    (hU : U ∈ special_linear_representatives c) (hU' : -U ∈ special_linear_representatives c) :
    modular_torsion_value p b (upper_half_plane_point c) ≠
        modular_torsion_value p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point c) ∧
      ∃ m : ℕ, IsIntegral (prime_complex_subring p) ((p : ℂ) ^ m /
        residue_pair_modular_value p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point c)) := by
  have h₀ := modular_mul_vec_ne_zero p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← reduce_neg_mul_vec]
    exact hab _ hU'
  exact ⟨torsion_value_ne_of_ne_sign p _ _ hb h₀ h₁ h₂ _,
    integral_prime_power_div_modular_value h_loc_3705 hb h₀ h₁ h₂ hj⟩

private lemma residue_pair_value_ne_zero_1 {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : modular_torsion_value p b τ ≠ modular_torsion_value p a τ) : residue_pair_modular_value p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (upper_half_plane_value_ne_zero_1 τ))

private lemma integrality_implies_separation {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (h_ne_zero_699 : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (prime_complex_subring p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (prime_complex_subring p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 h_ne_zero_699
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (prime_complex_subring p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := prime_complex_subring p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW h_ne_zero_699]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma torsion_separation_at_origin (h_loc_3705 : number_field_dedekind_condition) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ special_linear_representatives 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    modular_torsion_coordinate 2 p b (upper_half_plane_point 0) ≠ modular_torsion_coordinate 2 p a (upper_half_plane_point 0) ∧
      ∃ m : ℕ, IsIntegral (prime_complex_subring p) ((6 * p : ℂ) ^ m /
        (modular_torsion_coordinate 2 p b (upper_half_plane_point 0) - modular_torsion_coordinate 2 p a (upper_half_plane_point 0))) := by
  have hj : modular_discriminant (upper_half_plane_point 0) ∈ prime_complex_subring p := by
    rw [upper_half_plane_point_zero, modular_discriminant_rho_eq_zero]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ special_linear_representatives 0 := one_mem_special_linear_representatives 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ special_linear_representatives 0 := by simp [special_linear_representatives]
  have hR : S * T ∈ special_linear_representatives 0 := by simp [special_linear_representatives]
  have hR' : -(S * T) ∈ special_linear_representatives 0 := by simp [special_linear_representatives]
  have hQ : T⁻¹ * S ∈ special_linear_representatives 0 := by simp [special_linear_representatives]
  have hQ' : -(T⁻¹ * S) ∈ special_linear_representatives 0 := by simp [special_linear_representatives]
  obtain ⟨ω, h_loc_21728⟩ : ∃ ω : ℂ, (upper_half_plane_point 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← h_loc_21728, upper_half_plane_point_zero]
    exact UpperHalfPlane.ρ_sq
  have hfR : automorphy_factor (S * T) (upper_half_plane_point 0) = ω + 1 := by
    simp [automorphy_factor, ModularGroup.coe_S, ModularGroup.coe_T, h_loc_21728]
  have h_mem_1557 : automorphy_factor (T⁻¹ * S) (upper_half_plane_point 0) = ω := by
    simp [automorphy_factor, ModularGroup.coe_S, h_loc_21728]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have h_loc_17721 : ω - 1 ≠ 0 := by
    intro h
    have has_fderiv_at_im_of_has_deriv_at := (upper_half_plane_point 0).im_pos
    rw [← UpperHalfPlane.coe_im, h_loc_21728, sub_eq_zero.1 h] at has_fderiv_at_im_of_has_deriv_at
    simp at has_fderiv_at_im_of_has_deriv_at
  have hlo_110 : upper_half_plane_function (upper_half_plane_point 0) = 0 := by
    have h := (upper_half_plane_transformation (T⁻¹ * S) (upper_half_plane_point 0)).1
    rw [(fixes_point_iff_representative 0 _).2 hQ, h_mem_1557] at h
    have h' : (ω - 1) * upper_half_plane_function (upper_half_plane_point 0) = 0 := by
      linear_combination (-1 : ℂ) * h - upper_half_plane_function (upper_half_plane_point 0) * h4
    exact (mul_eq_zero.1 h').resolve_left h_loc_17721
  have hC : upper_half_plane_function_1 (upper_half_plane_point 0) ^ 2 = -(1728 * upper_half_plane_value (upper_half_plane_point 0)) := by
    simp only [upper_half_plane_value, hlo_110]
    ring
  have hΔ := upper_half_plane_value_ne_zero_1 (upper_half_plane_point 0)
  have hx1 := torsion_value_transform (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := torsion_value_transform (p := p) hQ a
  rw [h_mem_1557] at hx2
  obtain ⟨hne1, n1, hn1⟩ := torsion_integrality_at_modular_point h_loc_3705 ha hb hab hj h1 hm1
  obtain ⟨hne2, power_growth_estimate_of_le_pow, hn2⟩ := torsion_integrality_at_modular_point h_loc_3705 ha hb hab hj hR hR'
  obtain ⟨h_loc_8920, polynomial_bound_by_sixth_power, hn3⟩ := torsion_integrality_at_modular_point h_loc_3705 ha hb hab hj hQ hQ'
  rw [reduce_one_mul_vec] at hne1 hn1
  have hW : IsIntegral (prime_complex_subring p) ((p : ℂ) ^ (n1 + power_growth_estimate_of_le_pow + polynomial_bound_by_sixth_power) /
      (residue_pair_modular_value p b a (upper_half_plane_point 0) *
        residue_pair_modular_value p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point 0) *
        residue_pair_modular_value p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have h_ne_zero_699 := mul_ne_zero (mul_ne_zero (residue_pair_value_ne_zero_1 hne1)
    (residue_pair_value_ne_zero_1 hne2)) (residue_pair_value_ne_zero_1 h_loc_8920)
  have hD : (modular_torsion_coordinate 2 p b (upper_half_plane_point 0) - modular_torsion_coordinate 2 p a (upper_half_plane_point 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (residue_pair_modular_value p b a (upper_half_plane_point 0) *
        residue_pair_modular_value p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point 0) *
        residue_pair_modular_value p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point 0)) := by
    simp only [modular_torsion_coordinate, residue_pair_modular_value, hx1, hx2]
    generalize modular_torsion_value p a (upper_half_plane_point 0) = X
    generalize modular_torsion_value p b (upper_half_plane_point 0) = Y
    generalize upper_half_plane_function_1 (upper_half_plane_point 0) = C at hC ⊢
    generalize upper_half_plane_value (upper_half_plane_point 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact integrality_implies_separation (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) h_ne_zero_699 hW

private lemma torsion_separation_at_nonzero (h_loc_3705 : number_field_dedekind_condition) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ special_linear_representatives c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    modular_torsion_coordinate 1 p b (upper_half_plane_point c) ≠ modular_torsion_coordinate 1 p a (upper_half_plane_point c) ∧
      ∃ m : ℕ, IsIntegral (prime_complex_subring p) ((6 * p : ℂ) ^ m /
        (modular_torsion_coordinate 1 p b (upper_half_plane_point c) - modular_torsion_coordinate 1 p a (upper_half_plane_point c))) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : upper_half_plane_point c = UpperHalfPlane.I := by simp [upper_half_plane_point, hc]
  have hj : modular_discriminant (upper_half_plane_point c) ∈ prime_complex_subring p := by
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, modular_discriminant_at_i]
    exact_mod_cast natCast_mem (prime_complex_subring p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ special_linear_representatives c := one_mem_special_linear_representatives c
  have hm1 : (-1 : SL(2, ℤ)) ∈ special_linear_representatives c := by simp [special_linear_representatives, hc]
  have hS : S ∈ special_linear_representatives c := by simp [special_linear_representatives, hc]
  have hS' : -S ∈ special_linear_representatives c := by simp [special_linear_representatives, hc]
  have bracket_cartan_lowering : automorphy_factor S (upper_half_plane_point c) = Complex.I := by
    simp [automorphy_factor, ModularGroup.coe_S, exists_ad_nilpotent_eigenvector_of_row_pairings]
  have h_loc_10120 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have h_loc_21023 : upper_half_plane_function_1 (upper_half_plane_point c) = 0 := by
    have h := (upper_half_plane_transformation S (upper_half_plane_point c)).2.1
    rw [(fixes_point_iff_representative c _).2 hS, bracket_cartan_lowering, h_loc_10120] at h
    linear_combination h / 2
  have hC : upper_half_plane_function (upper_half_plane_point c) ^ 3 = 1728 * upper_half_plane_value (upper_half_plane_point c) := by
    simp only [upper_half_plane_value, h_loc_21023]
    ring
  have hΔ := upper_half_plane_value_ne_zero_1 (upper_half_plane_point c)
  have hx1 := torsion_value_transform (p := p) hS a
  rw [bracket_cartan_lowering, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := torsion_integrality_at_modular_point h_loc_3705 ha hb hab hj h1 hm1
  obtain ⟨hne2, power_growth_estimate_of_le_pow, hn2⟩ := torsion_integrality_at_modular_point h_loc_3705 ha hb hab hj hS hS'
  rw [reduce_one_mul_vec] at hne1 hn1
  have hW : IsIntegral (prime_complex_subring p) ((p : ℂ) ^ (n1 + power_growth_estimate_of_le_pow) /
      (residue_pair_modular_value p b a (upper_half_plane_point c) *
        residue_pair_modular_value p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have h_ne_zero_699 := mul_ne_zero (residue_pair_value_ne_zero_1 hne1) (residue_pair_value_ne_zero_1 hne2)
  have hD : (modular_torsion_coordinate 1 p b (upper_half_plane_point c) - modular_torsion_coordinate 1 p a (upper_half_plane_point c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (residue_pair_modular_value p b a (upper_half_plane_point c) *
        residue_pair_modular_value p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upper_half_plane_point c)) := by
    simp only [modular_torsion_coordinate, residue_pair_modular_value, hx1]
    generalize modular_torsion_value p a (upper_half_plane_point c) = X
    generalize modular_torsion_value p b (upper_half_plane_point c) = Y
    generalize upper_half_plane_function (upper_half_plane_point c) = C at hC ⊢
    generalize upper_half_plane_value (upper_half_plane_point c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact integrality_implies_separation (3 ^ 24) (by norm_num) hD (by norm_num) h_ne_zero_699 hW

theorem modular_torsion_coordinates_ne (h_loc_3705 : number_field_dedekind_condition) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ special_linear_representatives c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    modular_torsion_coordinate (ternary_index c) p b (upper_half_plane_point c) ≠ modular_torsion_coordinate (ternary_index c) p a (upper_half_plane_point c) ∧
      ∃ m : ℕ, IsIntegral (prime_complex_subring p) ((6 * p : ℂ) ^ m /
        (modular_torsion_coordinate (ternary_index c) p b (upper_half_plane_point c) -
          modular_torsion_coordinate (ternary_index c) p a (upper_half_plane_point c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show ternary_index 0 = 2 from rfl]
    exact torsion_separation_at_origin h_loc_3705 ha hb hab
  · rw [show ternary_index c = 1 by simp [ternary_index, hc]]
    exact torsion_separation_at_nonzero h_loc_3705 hc ha hb hab

end Corollaries_1
