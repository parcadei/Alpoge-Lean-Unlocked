module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix

private lemma singular_commuting_matrix_eq_zero {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨trace_bound_of_entry_bounds, hns⟩ := blo_104
  rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
  rw [Matrix.det_fin_two] at hd
  have h_loc_5449 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have h_loc_5274 : J 1 1 = -J 0 0 := by linear_combination trace_bound_of_entry_bounds
  have h_le_4032 : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [h_loc_5449, h_loc_5274, h0]
    ring
  have frame_sub_ne_zero := congrFun (congrFun hc 1) 0
  have symplectic_entry_eq_dot_product := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at frame_sub_ne_zero symplectic_entry_eq_dot_product
  rw [h_loc_5274] at frame_sub_ne_zero
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [h_loc_5449, h_loc_5274]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * frame_sub_ne_zero + (J 1 0 * N 1 0) * symplectic_entry_eq_dot_product
  have h_loc_17221 : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [h_loc_17221] at hsq frame_sub_ne_zero symplectic_entry_eq_dot_product
  have h_loc_20314 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left h_le_4032
  have h_loc_6422 : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination symplectic_entry_eq_dot_product
    exact (mul_eq_zero.mp this).resolve_left h_le_4032
  have h_loc_12143 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination frame_sub_ne_zero + J 1 0 * h_loc_20314
    exact (mul_eq_zero.mp this).resolve_left h_le_4032
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_loc_20314, h_loc_6422, h_loc_17221, h_loc_12143]

private lemma commuting_prime_torsion_eq_one {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have hle_103 : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have ten_101 : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have dif_105 : (g - 1).det = 0 := by
    have := congrArg Matrix.det ten_101
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (singular_commuting_matrix_eq_zero blo_104 hle_103 dif_105)

private lemma anticommuting_prime_torsion_commutes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem prime_residue_property_12 : matrix_eq_one_of_pow_eq_one_and_signed_commute := by
  intro p _ hp2 J g blo_104 h_loc_14347 hg
  rcases h_loc_14347 with hc | ha
  · exact commuting_prime_torsion_eq_one blo_104 hc hg
  · have hc := anticommuting_prime_torsion_commutes hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have h_le_5412 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have h_le_4400 : J.det ≠ 0 := by simpa using blo_104.2 0
    have h_loc_19718 : g.det = 0 := by
      have := congrArg Matrix.det h_le_5412
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h_le_4400
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, h_loc_19718, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end w_arith.Variants_1.is_surjective_mod_prime
