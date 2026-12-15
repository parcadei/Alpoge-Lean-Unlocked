module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

local instance (priority := 2000) h_arg_4167 (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem map_polynomial_substitution {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem square_dvd_taylor_remainder {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem aeval_expand_1 {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem aeval_pow_prime {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem prime_dvd_expand_sub_pow (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem prime_mul_frobenius_quotient (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * bivariate_transform p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [bivariate_transform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (prime_dvd_expand_sub_pow p Φ m)]

theorem universal_coordinate_identity (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (preserves_product_and_polynomial p)) g) = aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem ghost_component_zero (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem ghost_component_one (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem generator_coeff_one (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (exists_universal_support_polynomial p not_independent_of_single_generator K i).coeff 0 = X (commuting_span_involution_bound i 0) ∧ (exists_universal_support_polynomial p not_independent_of_single_generator K i).coeff 1 = X (commuting_span_involution_bound i 1) := by
  constructor <;> simp [exists_universal_support_polynomial, commuting_span_involution_bound, not_independent_of_single_generator]

theorem map_universal_witt_polynomial_1 (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : Pol_101 K not_independent_of_single_generator →+* Pol_101 L not_independent_of_single_generator) (exists_universal_support_polynomial p not_independent_of_single_generator K i) = exists_universal_support_polynomial p not_independent_of_single_generator L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem frobenius_local_relation (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (witt_polynomial_lift_3 p Φ).coeff 1 = lo p (pderiv 0 (local_pair_of_polynomial p Φ)) ^ p * X (commuting_span_involution_bound 0 1) +
      lo p (pderiv 1 (local_pair_of_polynomial p Φ)) ^ p * X (commuting_span_involution_bound 1 1) + lo p (local_relation_of_bivariate p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (preserves_product_and_polynomial p)) : Pol_101 ℤ not_independent_of_single_generator →+* Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator)
      (exists_universal_support_polynomial p not_independent_of_single_generator ℤ i)) = exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p) := by
    funext i
    exact map_universal_witt_polynomial_1 p _ i
  rw [show witt_polynomial_lift_3 p Φ = aeval (exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p)) Φ from rfl, ← huni, ← map_polynomial_substitution (WittVector.map (map (Int.castRingHom (preserves_product_and_polynomial p)) : Pol_101 ℤ not_independent_of_single_generator →+* Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator))
    (exists_universal_support_polynomial p not_independent_of_single_generator ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (exists_universal_support_polynomial p not_independent_of_single_generator ℤ) Φ).coeff 0 = aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator)) Φ := by
    rw [← ghost_component_zero p, map_polynomial_substitution]
    simp only [ghost_component_zero, (generator_coeff_one p _).1]
  have hg1 : (aeval (exists_universal_support_polynomial p not_independent_of_single_generator ℤ) Φ).coeff 0 ^ p + (p : Pol_101 ℤ not_independent_of_single_generator) * (aeval (exists_universal_support_polynomial p not_independent_of_single_generator ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator) ^ p) + (p : Pol_101 ℤ not_independent_of_single_generator) • fun i => X (commuting_span_involution_bound i 1)) Φ := by
    rw [← ghost_component_one p, map_polynomial_substitution]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [ghost_component_one, (generator_coeff_one p _).1, (generator_coeff_one p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := square_dvd_taylor_remainder (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator) ^ p) (fun i => X (commuting_span_involution_bound i 1))
    (p : Pol_101 ℤ not_independent_of_single_generator) Φ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := aeval_expand_1 p (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator)) Φ
  have hc := congrArg (aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator))) (prime_mul_frobenius_quotient p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : Pol_101 ℤ not_independent_of_single_generator) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (exists_universal_support_polynomial p not_independent_of_single_generator ℤ) Φ).coeff 1 = aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator)) (bivariate_transform p Φ) +
      (X (commuting_span_involution_bound 0 1) * aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator) ^ p) (pderiv 0 Φ) +
        X (commuting_span_involution_bound 1 1) * aeval (fun i => (X (commuting_span_involution_bound i 0) : Pol_101 ℤ not_independent_of_single_generator) ^ p) (pderiv 1 Φ)) + (p : Pol_101 ℤ not_independent_of_single_generator) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - parabolic_lie_automorphism_exp_of_nilpotent_ad - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, map_polynomial_substitution,
    map_X, map_pow]
  rw [local_relation_of_bivariate, universal_coordinate_identity, local_pair_of_polynomial, pderiv_map, pderiv_map, universal_coordinate_identity, universal_coordinate_identity, aeval_pow_prime p,
    aeval_pow_prime p]
  ring

theorem polynomial_condition_of_stronger_condition (h_arg_10062 : constant_coeff_eq_lo_condition) : auxiliary_vanishing_condition := by
  intro p _ Φ
  exact frobenius_local_relation p Φ

end w_arith.Roth_1.NaturalScalarFamilyCondition
