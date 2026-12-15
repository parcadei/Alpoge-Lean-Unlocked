import Mathlib
import P.BoundedCoefficientFamily_M44476
import P.ExistsColumnChoiceForDetProduct_M62630
import P.UniformizerConditionForAddValuation_M98656

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.PolynomialCoordinates_5

open Polynomial

theorem coeff_comp_scalar_mul_variable {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem simple_extension_subalgebra_condition {exists_integral_lift_of_integer CyclotomicBaseField : Type} [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field CyclotomicBaseField]
    [Algebra exists_integral_lift_of_integer CyclotomicBaseField] {σ : CyclotomicBaseField} (hK : FiniteDimensional (IntermediateField.adjoin exists_integral_lift_of_integer {σ}) CyclotomicBaseField)
    (A : Subalgebra exists_integral_lift_of_integer CyclotomicBaseField) (hA : A = Algebra.adjoin exists_integral_lift_of_integer {σ})
    {RationalSymplecticTransport : Type} [CommRing RationalSymplecticTransport] [IsDomain RationalSymplecticTransport] [UniqueFactorizationMonoid RationalSymplecticTransport]
    (ι : RationalSymplecticTransport →+* A) (hι : Function.Injective ι)
    (Z : Submonoid RationalSymplecticTransport) (int_109 : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : RationalSymplecticTransport, ι x = ι d * a)
    (P : RationalSymplecticTransport[X]) (hP : Irreducible P) (exists_weighted_homogeneous_monic_relation : 1 ≤ P.natDegree) (φ : CyclotomicBaseField)
    (hφ : aeval φ (P.map ι) = 0) (N : RationalSymplecticTransport)
    (hN : ∀ (v : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) σ v π →
      0 < v ((ι N : A) : CyclotomicBaseField) → 0 ≤ v φ) :
    ∃ x y d : RationalSymplecticTransport, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton exists_integral_lift_of_integer σ⟩ : A) : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin exists_integral_lift_of_integer {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have h_loc_22390 : ∀ d : RationalSymplecticTransport, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have h_loc_23001 : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : RationalSymplecticTransport[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, h_arg_9920, exists_normalized_moment_derivative, constraint_indicator_product, dimension_eq⟩ := hf
      obtain ⟨d2, h_arg_2386, has_deriv_at_linear_mul_difference, joint_observable_filtration, dimension_eq_1⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem h_arg_9920 h_arg_2386, mul_ne_zero exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, C d2 * constraint_indicator_product + C d1 * joint_observable_filtration, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, dimension_eq, dimension_eq_1, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, h_loc_13288, hd, x, hx⟩ := hlift a
      exact ⟨d, h_loc_13288, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have analytic_polynomial_condition_of_special_linear : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have h_ne_zero_569 : ι P.leadingCoeff ≠ 0 := h_loc_22390 _ analytic_polynomial_condition_of_special_linear
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, h_prime_4, hle⟩ := Ideal.exists_le_maximal _ hI
    have h_ne_zero_1037 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d h_loc_13288 hd hmem =>
      h_prime_4.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (int_109 d h_loc_13288 hd))
    have h_mem_726 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have h_mem_2191 : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, hlo_136⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have h_loc_25236 : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← hlo_136, Ideal.mem_span_singleton]
    have uniformizer_ne_zero_1 : π ≠ 0 := by
      rintro h0
      have := (h_loc_25236 _).1 h_mem_2191
      rw [h0, zero_dvd_iff] at this
      exact h_ne_zero_569 this
    have h_prime_18 : Prime π := (Ideal.span_singleton_prime uniformizer_ne_zero_1).1 (hlo_136 ▸ h_prime_4.isPrime)
    have h_mem_2378 : π ∈ 𝔭 := (h_loc_25236 π).2 dvd_rfl
    have h_loc_21698 : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have h_loc_7461 : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have h_loc_299 : IsIntegral A (((ι P.leadingCoeff : A) : CyclotomicBaseField) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [h_loc_7461, Algebra.smul_def] at this
    obtain ⟨j, c, h_loc_17325, he⟩ := WfDvdMonoid.max_power_factor h_ne_zero_569 h_prime_18.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact h_loc_17325 (dvd_zero π)
    have h_loc_25053 : c ∉ 𝔭 := fun h => h_loc_17325 ((h_loc_25236 c).1 h)
    have hθ : IsIntegral A ((c : CyclotomicBaseField) * φ) := by
      have h := uniformizer_condition_for_add_valuation hK (y := (c : CyclotomicBaseField) * φ) (by
        intro v π' wed_100
        have hAn : ∀ x : A, 0 ≤ v (x : CyclotomicBaseField) := fun x =>
          residue_matrix_condition_6.G.DedekindDomains_1.valuation_nonneg_of_mem_adjoin v σ wed_100.1 wed_100.2.1 (hA ▸ x.2)
        by_cases h_ne_zero_271 : 0 < v (π : CyclotomicBaseField)
        · have h_le_8635 : 0 < v ((ι N : A) : CyclotomicBaseField) := by
            obtain ⟨a, ha⟩ := (h_loc_25236 _).1 h_mem_726
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le h_ne_zero_271 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' wed_100 h_le_8635)
        · have height_cons_one_le_sum : v (π : CyclotomicBaseField) = 0 := le_antisymm (not_lt.1 h_ne_zero_271) (hAn π)
          have h1 := residue_matrix_condition_6.G.DedekindDomains_1.valuation_nonneg_of_integral v A (fun x hx => hAn ⟨x, hx⟩) h_loc_299
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, height_cons_one_le_sum, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have h_loc_6437 : aeval ((c : CyclotomicBaseField) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A CyclotomicBaseField) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ h_loc_6437
    have hm0 : minpoly A ((c : CyclotomicBaseField) * φ) ≠ 0 := minpoly.ne_zero hθ
    have h_le_2241 : 0 < (minpoly A ((c : CyclotomicBaseField) * φ)).natDegree := minpoly.natDegree_pos hθ
    have h_loc_6333 : (minpoly A ((c : CyclotomicBaseField) * φ)).Monic := minpoly.monic hθ
    have tan_101 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, h_loc_21698] at this
      omega
    have hsum : (minpoly A ((c : CyclotomicBaseField) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 tan_101, ← hq, natDegree_scaleRoots, h_loc_21698]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeff_comp_scalar_mul_variable, coeff_scaleRoots, coeff_C_mul, h_loc_21698]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h_loc_21698]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : CyclotomicBaseField) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have h_loc_23838 : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, h_arg_9920, exists_normalized_moment_derivative, M, hM⟩ := h_loc_23001 ((minpoly A ((c : CyclotomicBaseField) * φ)).comp (C c * X))
    obtain ⟨d2, h_arg_2386, has_deriv_at_linear_mul_difference, Q, hQ⟩ := h_loc_23001 (q.comp (C c * X))
    obtain ⟨d3, h_arg_11884, hlo_173, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : CyclotomicBaseField) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have h_loc_20271 : M.natDegree = (minpoly A ((c : CyclotomicBaseField) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (h_loc_22390 d1 exists_normalized_moment_derivative),
        natDegree_comp, h_loc_23838, mul_one]
    have h_le_3407 : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (h_loc_22390 d2 has_deriv_at_linear_mul_difference),
        natDegree_comp, h_loc_23838, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have h_loc_14663 : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ hlo_173))
          rw [natDegree_C] at this; omega
        · have first_period_eq : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at h_loc_20271; omega
          have := natDegree_le_of_dvd h' first_period_eq
          omega
      · have h_ne_zero_368 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeff_comp_scalar_mul_variable] at h5
          exact mul_ne_zero (h_loc_22390 d2 has_deriv_at_linear_mul_difference)
            (mul_ne_zero (leadingCoeff_ne_zero.2 tan_101) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h h_ne_zero_368
        omega
    have h_loc_1915 : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, h_loc_7461, eq_C_of_natDegree_eq_zero h_loc_14663, leadingCoeff_mul,
        h_loc_6333.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have h_mem_1068 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero h_loc_14663, coeff_mul_C, h_loc_1915, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ h_mem_2191
      rcases h_prime_4.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (h_prime_4.isPrime.mem_of_pow_mem _ h3) h_loc_25053
    obtain ⟨analytic_complexity_bound, h_arg_2792, h_loc_19758, family_projection_1, h_lt_505⟩ := hlift π
    have h_ne_zero_1262 : family_projection_1 ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_lt_505
      exact mul_ne_zero (h_loc_22390 analytic_complexity_bound h_loc_19758) uniformizer_ne_zero_1 h_lt_505.symm
    have h_mem_372 : ι family_projection_1 ∈ 𝔭 := by rw [h_lt_505]; exact Ideal.mul_mem_left _ _ h_mem_2378
    have h_loc_15341 : ∀ x : RationalSymplecticTransport, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : RationalSymplecticTransport, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) h_prime_4.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases h_prime_4.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, h_subset_79, h_arg_12270⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right h_subset_79 p, h_arg_12270⟩
    obtain ⟨ρ, hρ, h_arg_10741, h_arg_12270⟩ := h_loc_15341 family_projection_1 h_ne_zero_1262 h_mem_372
    have h_loc_6723 : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (h_loc_25236 _).1 (h_mem_1068 n)
      obtain ⟨exi_145, h_arg_901, hdn, definable_bounded_exists, hxn⟩ := hlift a
      have h1 : analytic_complexity_bound * exi_145 * P.coeff n = family_projection_1 * definable_bounded_exists := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, h_lt_505, hxn]; ring
      have h2 : ρ ∣ (analytic_complexity_bound * exi_145) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left h_arg_10741 definable_bounded_exists
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply h_ne_zero_1037 (analytic_complexity_bound * exi_145) (Z.mul_mem h_arg_2792 h_arg_901) (mul_ne_zero h_loc_19758 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ h_arg_12270
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 h_loc_6723
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, h_arg_8529, hdu, nilpotent_ad_exp, hxu⟩ := hlift u
  obtain ⟨iterated_directional_deriv, h_arg_2431, h_loc_24226, finite_family_1, hxw⟩ := hlift w
  refine ⟨nilpotent_ad_exp * iterated_directional_deriv, finite_family_1 * du, du * iterated_directional_deriv, Z.mul_mem h_arg_8529 h_arg_2431, mul_ne_zero hdu h_loc_24226, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι iterated_directional_deriv) * huw

end residue_matrix_condition_6.X.PolynomialCoordinates_5
