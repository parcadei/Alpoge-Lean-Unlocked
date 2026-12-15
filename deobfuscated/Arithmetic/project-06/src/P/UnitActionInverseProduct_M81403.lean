import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

namespace is_unit_mod_prime

theorem filtration_tendsto_smul {p : ℕ} {L : Type} [CompleteValuedLattice L] {e f : ℕ → lattice_automorphism_subgroup L} {x : ℕ → Mri_100 L} {y z : Mri_100 L}
    (h : filtration_converges_at_prime p (fun D => e D • x D) y) (h' : filtration_converges_at_prime p (fun D => f D • y) z) :
    filtration_converges_at_prime p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) * WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : witt_vector_ring p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : padic_matrix_set_transform p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem transform_neg_one (D : ℕ) : transform_padic_unit D (-1 : (padic_matrix_set_transform p)ˣ) = -1 :=
  Units.ext (by simp [transform_padic_unit])

variable {W : prime_measure_space_2 p} {n : ℕ}

theorem unit_action_inverse_product (L : ZMod (p ^ n) → Sig_100 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (residue_unit L D w (pam_100 D (u : padic_matrix_set_transform p))) =
      unit_action_hom ((L 0).tor p D (transform_padic_unit D u⁻¹)) * unit_action_hom ((L (w * 2⁻¹)).tor p D (transform_padic_unit D (-1))) *
        unit_action_hom ((L 0).tor p D (transform_padic_unit D (-1))) * unit_action_hom ((L 0).tor p D (transform_padic_unit D u)) := by
  have h : pam_100 D (u : padic_matrix_set_transform p) ≠ 0 := (transform_padic_unit D u).ne_zero
  have hu : Units.mk0 (pam_100 D (u : padic_matrix_set_transform p)) h = transform_padic_unit D u := Units.ext rfl
  have hi : transform_padic_unit D u⁻¹ = (transform_padic_unit D u)⁻¹ := map_inv (Units.map _) u
  unfold residue_unit
  simp only [h, ↓reduceDIte]
  rw [hu, distinguished_exponent_value, hi, transform_neg_one]
  simp only [map_mul, map_inv, mul_assoc]

end is_unit_mod_prime

open is_unit_mod_prime in
theorem unit_mod_prime : is_unit_mod_prime := by
  intro p _ _ W n ζ ξ V L hp h_loc_17530 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : pam_100 D (0 : padic_matrix_set_transform p) = 0 := map_zero _
    beta_reduce
    simp only [root, residue_unit_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  · set u := Units.mk0 t ht
    have step := filtration_tendsto_smul (filtration_tendsto_smul (filtration_tendsto_smul (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : padic_matrix_set_transform p) from rfl, unit_action_inverse_product, mul_smul, mul_smul, mul_smul]
    · have hframe : IntegralDifferentialBasis (residue_basis_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_ring p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [residue_basis_matrix] at h1
      refine h_loc_17530.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [residue_basis_matrix]
      · simp only [residue_basis_matrix, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, teichmuller_neg_one hp]
        rw [show (u : padic_matrix_set_transform p) = t from rfl]
        have h_loc_10516 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : witt_vector_ring p) ^ n ∣ (w.val : witt_vector_ring p) - 2 * ((w * 2⁻¹).val : witt_vector_ring p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (witt_vector_ring p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_loc_10516

end w_arith.AllDegreesForm_1.ExactFibreBounds
