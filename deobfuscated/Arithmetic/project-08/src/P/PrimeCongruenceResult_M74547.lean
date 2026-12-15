module
public import P.IsotropicVectorsModOddPrime_M54281

public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

namespace special_linear_fiber_first_column_injective

variable {p : ℕ} [Fact p.Prime]

theorem exists_sign_weierstrass_uniformization {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem adjugate_twisted_commutation {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have hme_112 : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [hme_112, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem adjugate_mul_twisted_commutation {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (h_loc_16765 : A * J = s • (J * A)) (h_loc_13168 : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, h_loc_13168, Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_twisted_commutation hs hA h_loc_16765,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem unipotent_twisted_commutation (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (trace_bound_of_entry_bounds : J.trace = 0) (dif_105 : J.det ≠ 0) (symplectic_entry_eq_dot_product : H 0 0 = 1) (frame_sub_ne_zero : H 1 0 = 0)
    (h_loc_8636 : H 1 1 = 1) (h_le_8722 : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at trace_bound_of_entry_bounds
  rw [det_fin_two] at dif_105
  have h_loc_8982 := congrFun (congrFun h_le_8722 0) 0
  have h_loc_16789 := congrFun (congrFun h_le_8722 0) 1
  have h_loc_3422 := congrFun (congrFun h_le_8722 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636] at h_loc_8982 h_loc_16789 h_loc_3422
  by_contra ht
  apply dif_105
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination h_loc_8982
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -h_loc_16789 + H 0 1 * trace_bound_of_entry_bounds
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination h_loc_3422
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination h_loc_8982 - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end special_linear_fiber_first_column_injective

open special_linear_fiber_first_column_injective in
theorem prime_congruence_result : special_linear_fiber_first_column_injective := by
  intro p _ hp J trace_bound_of_entry_bounds dif_105 g hg g' hg' h_loc_19828 hlo_156
  obtain ⟨s, hs, h_loc_14347⟩ := exists_sign_weierstrass_uniformization hg
  obtain ⟨s', hs', h_le_6774⟩ := exists_sign_weierstrass_uniformization hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have h_le_8722 := adjugate_mul_twisted_commutation hs hA h_loc_14347 h_le_6774
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have symplectic_entry_eq_dot_product : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * hlo_156 - g.1 1 1 * h_loc_19828
  have frame_sub_ne_zero : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * h_loc_19828 - g.1 0 0 * hlo_156
  have h_loc_8636 : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * h_loc_19828 - g'.1 0 1 * hlo_156
  have h_loc_17818 := unipotent_twisted_commutation hp hσ trace_bound_of_entry_bounds dif_105 symplectic_entry_eq_dot_product frame_sub_ne_zero h_loc_8636 h_le_8722
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplectic_entry_eq_dot_product, h_loc_17818, frame_sub_ne_zero, h_loc_8636]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end w_arith.Variants_1.is_surjective_mod_prime
