import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace adjoint_spectral_condition_of_local

theorem bivariate_monomial_eq {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem finite_bound_of_embedding_weights (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def aeval_mem_span_of_quotient_span {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def exists_combined_theta_data {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem aeval_one_var_monomial {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [bivariate_monomial_eq]
  simp [Polynomial.algebraMap_eq]

theorem coeff_eq_aeval_homogeneous {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (exists_combined_theta_data Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (finite_bound_of_embedding_weights m))]
    have e : exists_combined_theta_data (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [bivariate_monomial_eq]
      simp [exists_combined_theta_data, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [aeval_one_var_monomial]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem theta_leading_coefficient {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    aeval_mem_span_of_quotient_span Q = (exists_combined_theta_data Q).coeff Q.totalDegree := (coeff_eq_aeval_homogeneous Q _).symm

theorem iterated_nat_degree_le_total_degree {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (exists_combined_theta_data Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_eq_aeval_homogeneous, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem nat_degree_aeval_le {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_one_var_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem nat_degree_top_le_total_degree {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aeval_mem_span_of_quotient_span Q).natDegree ≤ Q.totalDegree := by
  refine nat_degree_aeval_le _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [finite_bound_of_embedding_weights] at h
    omega
  · exact absurd rfl hm

theorem specialization_degree_le {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aeval_mem_span_of_quotient_span Q).natDegree ≤ degreeOf 1 Q := by
  refine nat_degree_aeval_le _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem specialization_degree_and_dvd {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (aeval_mem_span_of_quotient_span (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (aeval_mem_span_of_quotient_span Φ).natDegree = Φ.totalDegree ∧ aeval_mem_span_of_quotient_span Φ ∣ aeval_mem_span_of_quotient_span (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := nat_degree_top_le_total_degree Φ
  have h2 := nat_degree_top_le_total_degree G
  by_cases h0 : aeval_mem_span_of_quotient_span (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (exists_combined_theta_data (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (iterated_nat_degree_le_total_degree _) (Polynomial.le_natDegree_of_ne_zero (by rw [← theta_leading_coefficient]; exact h0))
  have h_loc_15388 : exists_combined_theta_data Φ ≠ 0 := fun h => h0 (by rw [theta_leading_coefficient, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : exists_combined_theta_data G ≠ 0 := fun h => h0 (by rw [theta_leading_coefficient, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul h_loc_15388 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := iterated_nat_degree_le_total_degree Φ
  have h4 := iterated_nat_degree_le_total_degree G
  have h_loc_1929 : (exists_combined_theta_data Φ).natDegree = Φ.totalDegree := by omega
  have h_loc_11510 : (exists_combined_theta_data G).natDegree = G.totalDegree := by omega
  have frame_equiv : aeval_mem_span_of_quotient_span Φ = (exists_combined_theta_data Φ).leadingCoeff := by rw [theta_leading_coefficient, Polynomial.leadingCoeff, h_loc_1929]
  have h_loc_16674 : aeval_mem_span_of_quotient_span G = (exists_combined_theta_data G).leadingCoeff := by rw [theta_leading_coefficient, Polynomial.leadingCoeff, h_loc_11510]
  have component_mul_projection_apply : aeval_mem_span_of_quotient_span (Φ * G) = (exists_combined_theta_data (Φ * G)).leadingCoeff := by
    rw [theta_leading_coefficient, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← frame_equiv, ← h_loc_16674] at component_mul_projection_apply
  have h_loc_3015 : aeval_mem_span_of_quotient_span Φ ≠ 0 := fun h => h0 (by rw [component_mul_projection_apply, h, zero_mul])
  have hne_106 : aeval_mem_span_of_quotient_span G ≠ 0 := fun h => h0 (by rw [component_mul_projection_apply, h, mul_zero])
  have hn' := Polynomial.natDegree_mul h_loc_3015 hne_106
  rw [← component_mul_projection_apply, hn, hd] at hn'
  exact ⟨by omega, ⟨aeval_mem_span_of_quotient_span G, component_mul_projection_apply⟩⟩

theorem total_degree_prod_le_card_mul {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem one_le_total_degree_of_irreducible_1 {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]

section
variable (P : MvPolynomial (Fin 2) ℂ) [hP : Fact (Irreducible P)]

theorem span_singleton_is_prime : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] span_singleton_is_prime

abbrev constantZero_1 := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev ComplexMatrixIdentities := FractionRing (constantZero_1 P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* ComplexMatrixIdentities P :=
  (algebraMap (constantZero_1 P) (ComplexMatrixIdentities P)).comp (Ideal.Quotient.mk _)

theorem exists_fraction_representation (g : ComplexMatrixIdentities P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := constantZero_1 P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (constantZero_1 P) (ComplexMatrixIdentities P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem curve_map_eq_zero_iff_dvd (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (constantZero_1 P) (ComplexMatrixIdentities P)).eq_iff' (map_zero _)

omit hP in
theorem embedding_constant (c : ℂ) : ι P (C c) = algebraMap ℂ (ComplexMatrixIdentities P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (constantZero_1 P) (ComplexMatrixIdentities P)]
  rfl

theorem simple_pole_generator_criterion : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [embedding_constant]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := exists_fraction_representation P g
  exact div_mem (h p) (h q)

theorem finite_dimensional_over_coordinate_field (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (ComplexMatrixIdentities P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have polynomial_growth_of_matrix_bounds : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (ComplexMatrixIdentities P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 polynomial_growth_of_matrix_bounds
  let constraint_indicator_product : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ComplexMatrixIdentities P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have dimension_eq : (constraint_indicator_product : MvPolynomial (Fin 2) ℂ →+* ComplexMatrixIdentities P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (embedding_constant P a).symm
    · intro i
      fin_cases i
      · simp only [constraint_indicator_product, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [constraint_indicator_product, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q : Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have : P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg : IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1 : constraint_indicator_product P = ι P P := by rw [← dimension_eq]; rfl
    have h2 : ι P P = 0 := (curve_map_eq_zero_iff_dvd P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact simple_pole_generator_criterion P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := ComplexMatrixIdentities P)).toLinearEquiv.finiteDimensional

omit hP in
theorem aeval_generators_eq_map (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ComplexMatrixIdentities P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [embedding_constant]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* ComplexMatrixIdentities P => φ p) this

theorem ofl_100 (z : ComplexMatrixIdentities P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (ComplexMatrixIdentities P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem degree_second_aeval_first_1 (p : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub : (p.coeff i • (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp

theorem first_coordinate_transcendental (hn : (aeval_mem_span_of_quotient_span P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, aeval_generators_eq_map, curve_map_eq_zero_iff_dvd] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have hne_106 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero hne_106
  rw [← hG, degree_second_aeval_first_1] at hd
  have := specialization_degree_le P
  omega

end

theorem total_degree_map_of_injective {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem homogeneous_component_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem top_component_map_complex (Ψ : MvPolynomial (Fin 2) ℤ) :
    aeval_mem_span_of_quotient_span (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [aeval_mem_span_of_quotient_span, total_degree_map_of_injective _ hinj, homogeneous_component_map, top]
  set constraint_indicator_product : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with dimension_eq
  set joint_observable_filtration : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with dimension_eq_1
  have h : constraint_indicator_product = joint_observable_filtration := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (constraint_indicator_product.comp C) (joint_observable_filtration.comp C)) a
    · intro i
      fin_cases i <;> simp [constraint_indicator_product, joint_observable_filtration]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def binary_quadratic_form (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem affine_form_degree_le_one {K : Type} [Field K] (a b c : ℤ) : (binary_quadratic_form K a b c).totalDegree ≤ 1 := by
  unfold binary_quadratic_form
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem coeff_zero_of_quadratic_constant {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : binary_quadratic_form K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have spe_100 := congrArg (eval ![(0 : K), 1]) h
  simp only [binary_quadratic_form, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 spe_100
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination spe_100 - e1)

theorem aeval_affine_form {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (binary_quadratic_form ℚ a b c) = (a : F) + b * x + c * y := by
  simp [binary_quadratic_form]

theorem map_affine_form (a b c : ℤ) : map (algebraMap ℚ ℂ) (binary_quadratic_form ℚ a b c) = binary_quadratic_form ℂ a b c := by
  simp [binary_quadratic_form]

theorem map_bounded_degree_polynomial (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem map_binary_specialization (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set constraint_indicator_product : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with dimension_eq
  set joint_observable_filtration : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with dimension_eq_1
  have h : constraint_indicator_product = joint_observable_filtration := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (constraint_indicator_product.comp C) (joint_observable_filtration.comp C)) r
    · intro i
      fin_cases i <;> simp [constraint_indicator_product, joint_observable_filtration]
  exact congrArg (fun g => g R) h

theorem dvd_of_aeval_eq_zero_1 {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
    (j : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0 : ℓ ∣ X 0 - j u) (h1 : ℓ ∣ X 1 - j v)
    (hP : aeval ![u, v] P = 0) : ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem exists_bounded_homogeneous_reduction (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      binary_quadratic_form ℚ a b c ∣ X 0 - j u ∧ binary_quadratic_form ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (binary_quadratic_form ℚ a b c) = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hb : b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e1 : C (b : ℚ) * C (b : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2 : Polynomial.C (b : ℚ) * Polynomial.C (b : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a : ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b : ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [binary_quadratic_form, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [binary_quadratic_form, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a : ℚ))) * e2
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e1 : C (c : ℚ) * C (c : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2 : Polynomial.C (c : ℚ) * Polynomial.C (c : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a : ℚ) / c) + Polynomial.C (-(b : ℚ) / c) * Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c : ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [binary_quadratic_form, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [binary_quadratic_form, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem complex_factor_of_irreducible_vanishing {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (exists_ad_nilpotent_eigenvector_of_row_pairings : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (wed_100 : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ binary_quadratic_form ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply wed_100
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : binary_quadratic_form ℂ a 0 0 = C (a : ℂ) := by simp [binary_quadratic_form]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have hlo_200 : binary_quadratic_form ℂ a b c ≠ 0 := fun h0 => hbc (coeff_zero_of_quadratic_constant (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have h_loc_3015 : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact hlo_200 hG'
  have h_ne_zero_454 : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact hlo_200 hG'
  have hd := totalDegree_mul_of_isDomain h_loc_3015 h_ne_zero_454
  rw [← hG'] at hd
  have exists_normalized_moment_derivative := affine_form_degree_le_one (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => h_loc_3015 ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, h_loc_19712⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply h_ne_zero_454; rw [h_loc_19712, map_zero]
  have h_loc_11775 : binary_quadratic_form ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', h_loc_19712, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := exists_bounded_homogeneous_reduction a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := h_loc_11775
    rw [hH, map_mul, ← map_affine_form, map_binary_specialization, hℓ, Polynomial.map_zero, zero_mul]
  rw [← map_bounded_degree_polynomial, map_binary_specialization] at hρ
  have h_loc_17569 : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := dvd_of_aeval_eq_zero_1 _ _ u v j h0 h1 h_loc_17569
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (coeff_zero_of_quadratic_constant a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply wed_100
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, exists_ad_nilpotent_eigenvector_of_row_pairings, map_mul, hr, aeval_C, aeval_affine_form] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem coordinate_relations_of_factor {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : field_coordinate_relations c f P) (hP : Φ * G = P) : field_coordinate_relations c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem exists_irreducible_factor_list {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have eva_108 : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero eva_108
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr : ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a * u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))

attribute [local instance] span_singleton_is_prime

theorem projective_coordinate_cover {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : projective_point_field_condition n f) (hcov : field_coordinate_relations c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), PlaneCurveAtInfinity n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have h_loc_3015 := hΦ.ne_zero
  have hne_106 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_le_6114 : (aeval_mem_span_of_quotient_span (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, top_component_map_complex, Polynomial.natDegree_map, total_degree_map_of_injective _ hinj]
    exact hF.inf.1
  obtain ⟨h_loc_23486, hdvd⟩ := specialization_degree_and_dvd Φ G h_loc_3015 hne_106 h_le_6114
  rw [hG, top_component_map_complex] at hdvd
  have hpos := one_le_total_degree_of_irreducible_1 Φ hΦ
  have h_le_2060 : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain h_loc_3015 hne_106
    rw [hG, total_degree_map_of_injective _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have trace_bound_of_entry_bounds := first_coordinate_transcendental Φ h_loc_23486 hpos
  refine ⟨ComplexMatrixIdentities Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, h_le_2060⟩, ?_, hF.exists_theta_mem_mul_with_smul_identity, ⟨hf, coordinate_relations_of_factor hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨h_loc_23486, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [polynomial_expression_bound_map_of_monomials, aeval_mem_span_of_quotient_span]
  · have hι : ∀ a b' c' : ℤ, ι Φ (binary_quadratic_form ℂ a b' c') =
        (a : ComplexMatrixIdentities Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [binary_quadratic_form]
    have wed_100 : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : ComplexMatrixIdentities Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, curve_map_eq_zero_iff_dvd] at h0
      exact complex_factor_of_irreducible_vanishing Ψ hF.minimal_relation_of_independent_eval x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, trace_bound_of_entry_bounds, finite_dimensional_over_coordinate_field Φ trace_bound_of_entry_bounds⟩, ofl_100 Φ⟩, trace_bound_of_entry_bounds, simple_pole_generator_criterion Φ,
      by rw [aeval_generators_eq_map, (curve_map_eq_zero_iff_dvd Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : ComplexMatrixIdentities Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [polynomial_expression_bound_map_of_monomials, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine wed_100 _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [polynomial_expression_bound_map_of_monomials, mul_one]
      rw [h, mul_zero]
    · have h4 := wed_100 (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [polynomial_expression_bound_map_of_monomials]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [polynomial_expression_bound_map_of_monomials] at h5
      push_cast
      linear_combination h5

end adjoint_spectral_condition_of_local

theorem adjoint_spectral_condition_of_local : MatrixSplittingConditions := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have h_inj_115 : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_loc_9102 : Ψ ≠ 0 := by
    rintro rfl
    exact hF.minimal_relation_of_independent_eval.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact h_loc_9102 (map_injective _ h_inj_115 (by rw [h, map_zero]))
  have h_loc_17362 : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    adjoint_spectral_condition_of_local.total_degree_map_of_injective _ h_inj_115
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := adjoint_spectral_condition_of_local.one_le_total_degree_of_irreducible_1 _ hF.minimal_relation_of_independent_eval
    rwa [adjoint_spectral_condition_of_local.total_degree_map_of_injective _ Int.cast_injective] at this
  have h_loc_9615 : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, h_arg_12231, h_arg_7190⟩ := adjoint_spectral_condition_of_local.exists_irreducible_factor_list _ hP0 h_loc_9615
  have height_bound_prod : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, h_arg_12231]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => h_arg_7190 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, height_bound_prod, fun j => ?_⟩
  · have hsum := adjoint_spectral_condition_of_local.total_degree_prod_le_card_mul (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [height_bound_prod, h_loc_17362] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => adjoint_spectral_condition_of_local.one_le_total_degree_of_irreducible_1 _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [height_bound_prod] at hG
    exact adjoint_spectral_condition_of_local.projective_coordinate_cover hF hf hcov hP0 (hmem j) hG.symm

end w_arith.LevelSeven_1.Field
