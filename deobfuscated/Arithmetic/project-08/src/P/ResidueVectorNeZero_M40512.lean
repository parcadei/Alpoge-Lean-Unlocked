module
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Matrix

namespace isotropic_vectors_mod_odd_prime

variable {p : ℕ} [Fact p.Prime]

def residue_triple (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem two_ne_zero_mod_prime (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem isotropic_vector_dot_self {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    residue_triple a b t ⬝ᵥ residue_triple a b t = 0 := by
  simp only [residue_triple, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem incompatible_isotropic_equations {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem residue_vector_ne_zero (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    residue_triple a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [residue_triple] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [residue_triple] using congrFun h 2
  have h_loc_6888 : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact incompatible_isotropic_equations hab ((mul_eq_zero.mp h_loc_6888).resolve_left (two_ne_zero_mod_prime hp)) h2

theorem isotropic_vectors_not_proportional (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (h_loc_16547 : t ≠ t') (c : ZMod p) : residue_triple a b t' ≠ c • residue_triple a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [residue_triple] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [residue_triple] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [residue_triple] using congrFun h 2
  have htwo := two_ne_zero_mod_prime hp
  have hm : a + b * t' = c * (a + b * t) := by
    have h_loc_6888 : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h_loc_6888).resolve_left htwo)
  have commute_adjoin_of_commute_pow : c * (a + b * t) = 0 := by
    have h_lt_1297 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have h_loc_10989 : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp h_lt_1297).resolve_right (sub_ne_zero.mpr h_loc_16547.symm)
    exact (mul_eq_zero.mp h_loc_10989).resolve_left htwo
  rcases mul_eq_zero.mp commute_adjoin_of_commute_pow with hc | hm0
  · exact residue_vector_ne_zero hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, commute_adjoin_of_commute_pow]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have analytic_polynomial_condition_of_special_linear : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr h_loc_16547.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * analytic_polynomial_condition_of_special_linear
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * analytic_polynomial_condition_of_special_linear
    exact neg_ne_zero.mpr one_ne_zero h

end isotropic_vectors_mod_odd_prime

theorem prime_congruence_property_1 : isotropic_vectors_mod_odd_prime := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨isotropic_vectors_mod_odd_prime.residue_triple a b,
    fun t => ⟨isotropic_vectors_mod_odd_prime.residue_vector_ne_zero hp hab t, isotropic_vectors_mod_odd_prime.isotropic_vector_dot_self hab t⟩,
    fun t t' c h_loc_16547 => isotropic_vectors_mod_odd_prime.isotropic_vectors_not_proportional hp hab h_loc_16547 c⟩

end w_arith.Variants_1.is_surjective_mod_prime
