module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace finite_exceptional_fibers

def derivation_expansion_comparison (g f : BinaryPolynomial_1) : BinaryPolynomial_1 := deriv_coordinate_ratio g * derivative f - derivative g * deriv_coordinate_ratio f

def exists_cleared_numerator (f A₀ A₁ : BinaryPolynomial_1) : BinaryPolynomial_1 := A₀ * derivation_expansion_comparison A₁ f - A₁ * derivation_expansion_comparison A₀ f

abbrev map_coefficients_additive : ℚ[X] →+* E := (algebraMap BinaryPolynomial_1 E).comp C

theorem coeff_derivative_inner (G : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [deriv_coordinate_ratio, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem deriv_coordinate_constant (c : ℚ[X]) : deriv_coordinate_ratio (C c) = C (derivative c) := by
  ext1 n
  rw [coeff_derivative_inner, coeff_C, coeff_C]
  split_ifs <;> simp

theorem derivation_rat_cast {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def rational_derivation_of_leibniz {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, derivation_rat_cast, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem exists_integer_derivation_of_rational {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem derivation_eq_zero_of_algebraic_over_constants {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (rational_derivation_of_leibniz δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem derivation_aeval_aeval {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : BinaryPolynomial_1) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : BinaryPolynomial_1, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (deriv_coordinate_ratio g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (exists_cleared_numerator f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := derivation_eq_zero_of_algebraic_over_constants δ halg
  have hfd : aevalAeval x ρ (deriv_coordinate_ratio f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, derivation_rat_cast]
  have hlo_102 : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases wed_100 : aevalAeval x ρ A₀ = 0
    · simp [wed_100]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero wed_100))
  rw [hchain A₁, hchain A₀] at hlo_102
  apply hW
  simp only [exists_cleared_numerator, derivation_expansion_comparison, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * hlo_102 -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem aeval_map_coordinate {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap BinaryPolynomial_1 E).comp (C.comp C))) q).symm

theorem eval_eq_quadratic_remainder {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : BinaryPolynomial_1) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map map_coefficients_additive) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, aeval_map_coordinate]
    rfl

theorem value_direct_sum_ge_log_card {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : BinaryPolynomial_1) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (deriv_coordinate_ratio g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map map_coefficients_additive) = (deriv_coordinate_ratio g).map map_coefficients_additive := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, coeff_derivative_inner]
    exact hD _
  rw [eval_eq_quadratic_remainder, eval_eq_quadratic_remainder, eval_eq_quadratic_remainder, Differential.deriv_aeval_eq, hm, derivative_map]

theorem derivation_mul_derivative_identity (f : BinaryPolynomial_1) (A : Fin 2 → BinaryPolynomial_1) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (h_loc_2606 : ∀ g, D (ι g) * ι (derivative f) = ι (deriv_coordinate_ratio g * derivative f - derivative g * deriv_coordinate_ratio f))
    (h_loc_18474 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : exists_cleared_numerator f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := h_loc_2606 (A 0)
    have h2 := h_loc_2606 (A 1)
    simp only [exists_cleared_numerator, derivation_expansion_comparison, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap BinaryPolynomial_1 E (A 0) * h2 - algebraMap BinaryPolynomial_1 E (A 1) * h1 + h
  have wed_100 := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, wed_100, mul_zero]
  have hk := (h_loc_18474 _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem finite_common_prime_divisors (f Q : BinaryPolynomial_1) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map map_coefficients_additive ∧
      p ∣ Q.map map_coefficients_additive}.Finite := by
  classical
  have hinj : Function.Injective map_coefficients_additive := (IsFractionRing.injective BinaryPolynomial_1 E).comp C_injective
  have hQ' : Q.map map_coefficients_additive ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map map_coefficients_additive)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map map_coefficients_additive}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : map_coefficients_additive (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (map_coefficients_additive (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem aeval_aeval_mod_by_monic {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : BinaryPolynomial_1)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end finite_exceptional_fibers

open finite_exceptional_fibers in
theorem finite_exceptional_fibers_of_packing : finite_exceptional_fibers := by
  intro h_finite_24 h_arg_4040 _ h_loc_13036 f A hm hd hc hA valuation_test_element
  obtain ⟨D, -, h_loc_2606, h_loc_18474⟩ := h_finite_24 f hd hc
  have hW := derivation_mul_derivative_identity f A hd hA D h_loc_2606 h_loc_18474
  refine ((h_arg_4040 f).union ((h_loc_13036 f (A 0) hm hd (valuation_test_element 0)).union ((h_loc_13036 f (A 1) hm hd (valuation_test_element 1)).union
    (finite_common_prime_divisors f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map map_coefficients_additive).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, projection_intertwines_matrix, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨projection_intertwines_matrix⟩
  obtain ⟨δ, hδ⟩ := exists_integer_derivation_of_rational D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).mpr hy
    have h := h_loc_2606 (C c)
    rw [deriv_coordinate_constant, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have scaled_root_bound : ∀ g : BinaryPolynomial_1, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map map_coefficients_additive) := fun g => by rw [eval_eq_quadratic_remainder, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [scaled_root_bound, AdjoinRoot.mk_eq_zero]
    exact hpd
  have period_pairing_add_left_1 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, period_pairing_add_left_1, ?_⟩
  rw [aeval_aeval_mod_by_monic _ _ _ _ hg0, aeval_aeval_mod_by_monic _ _ _ _ hg0]
  refine derivation_aeval_aeval Differential.deriv _ _ f (A 0) (A 1) a period_pairing_add_left_1 (value_direct_sum_ge_log_card hD _) ?_
  rw [scaled_root_bound, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end w_arith.Deduction_1.RationalValues_1
