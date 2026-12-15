module
public import P.IsHomogeneousSpecialization_M56130

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial

namespace is_homogeneous_specialization

theorem coeff_taylor_eq_of_nat_degree_le {R : Type*} [CommRing R] {p : R[X]} {n : ℕ} (r : R)
    (hp : p.natDegree ≤ n) : (taylor r p).coeff n = p.coeff n := by
  rcases hp.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · have := leadingCoeff_taylor (f := p) (r := r)
    rwa [leadingCoeff, leadingCoeff, natDegree_taylor] at this

theorem resultant_taylor_1 {R : Type*} [CommRing R] (f g : R[X]) (r : R) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at h
  rw [resultant_add_left_deg _ _ _ _ _ (natDegree_taylor f r).le,
    resultant_add_right_deg _ _ _ _ _ (natDegree_taylor g r).le, h,
    resultant_add_left_deg _ _ _ _ _ le_rfl, resultant_add_right_deg _ _ _ _ _ le_rfl,
    coeff_taylor_eq_of_nat_degree_le r le_rfl, coeff_taylor_eq_of_nat_degree_le r (Nat.le_add_right _ _)]

variable {k : Type} [Field k] {g : ℕ}

theorem nat_degree_directional_polynomial_le (v : Fin g → k) {H : MvPolynomial (Fin g) k} {n : ℕ} (hH : H.totalDegree ≤ n) :
    (directional_polynomial v H).natDegree ≤ n := by
  rw [directional_polynomial, MvPolynomial.aeval_def, MvPolynomial.eval₂]
  apply (natDegree_sum_le _ _).trans
  apply Finset.sup_le
  intro d hd
  simp only [Function.comp_apply, Polynomial.algebraMap_apply]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have hsum : ∑ i ∈ d.support, d i * 1 ≤ n := by
    simp only [mul_one]
    exact le_trans (Finset.le_sup (f := fun s : Fin g →₀ ℕ => ∑ i ∈ s.support, s i) hd) hH
  refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem directional_polynomial_translation (v w : Fin g → k) (H : MvPolynomial (Fin g) k) :
    (directional_polynomial v H).map (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (w i)).toRingHom =
      directional_polynomial v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [directional_polynomial]
  | add p q hp hq =>
    simp only [directional_polynomial, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [directional_polynomial, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    simp only [map_add, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
    exact add_right_comm _ _ _

theorem directional_polynomial_translate_eq_taylor (v : Fin g → k) (c : k) (H : MvPolynomial (Fin g) k) :
    directional_polynomial v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((c • v) i)) H) =
      taylor (MvPolynomial.C c) (directional_polynomial v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [directional_polynomial]
  | add p q hp hq =>
    simp only [directional_polynomial, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [directional_polynomial, map_mul] at hp ⊢
    rw [hp, taylor_mul]
    congr 1
    simp only [map_add, map_mul, taylor_mul, taylor_X, taylor_C, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Pi.smul_apply, smul_eq_mul]
    ring

end is_homogeneous_specialization

open is_homogeneous_specialization in
theorem homogeneous_specialization : is_homogeneous_specialization := by
  intro k _ g n v H₁ H₂ h₁ h₂
  have is_unit_of_matrix_base_change : ∀ w : Fin g → k, MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i))
      (directional_polynomial_pair n v H₁ H₂) = resultant
        (directional_polynomial v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₁))
        (directional_polynomial v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₂)) n n := by
    intro w
    rw [← directional_polynomial_translation, ← directional_polynomial_translation, resultant_map_map]
    rfl
  refine ⟨fun c => ?_, fun w hw₁ hw₂ => ?_⟩
  · rw [invariant_under_translation, is_unit_of_matrix_base_change, directional_polynomial_translate_eq_taylor, directional_polynomial_translate_eq_taylor]
    exact resultant_taylor_1 _ _ _ (nat_degree_directional_polynomial_le v h₁.totalDegree_le)
      (nat_degree_directional_polynomial_le v h₂.totalDegree_le)
  · rw [invariant_under_translation, is_unit_of_matrix_base_change]
    rw [invariant_under_translation] at hw₁ hw₂
    rw [hw₁, hw₂]
    rfl

end w_arith.tower_pairing_criterion
