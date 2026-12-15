import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace number_field_polynomial_integral_matrix_witness

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem dvd_of_common_generic_zero {ι k K : Type*} [Field k] [Field K] [Algebra k K] {a : ι → K}
    {F p : MvPolynomial ι k} (hF : Irreducible F) (i : ι)
    (H : AlgebraicIndependent k fun x : {j | j ≠ i} ↦ a x) (hFa : aeval a F = 0)
    (hpa : aeval a p = 0) : F ∣ p := by
  classical
  have hc : a '' {i}ᶜ = Set.range (fun x : {j | j ≠ i} ↦ a x) := by ext; simp
  let d : {j // j ≠ i} ≃ {j | j ≠ i} := .subtypeEquivRight (by simp)
  let assemble_modular_levels := (renameEquiv k d).trans <|
    H.aevalEquiv.trans (Subalgebra.equivOfEq _ _ congr(Algebra.adjoin k $hc.symm))
  let E := ((renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k _)).trans
      (Polynomial.mapAlgEquiv assemble_modular_levels)
  have hE : ∀ q, toPolynomialAdjoinImageCompl q a i = E q := by
    intro q
    unfold toPolynomialAdjoinImageCompl
    simp only [E, AlgEquiv.trans_apply]
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.coe_mapAlgHom]
    refine congrFun (congrArg Polynomial.map ?_) _
    ext <;> simp [d, assemble_modular_levels]
  have : UniqueFactorizationMonoid (Algebra.adjoin k (a '' {i}ᶜ)) :=
    assemble_modular_levels.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hirr : Irreducible (E F) := hE F ▸ irreducible_toPolynomialAdjoinImageCompl hF i H
  have h_loc_19866 : Polynomial.aeval (a i) (E F) = 0 :=
    hE F ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hFa i
  have h_loc_66 : Polynomial.aeval (a i) (E p) = 0 :=
    hE p ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hpa i
  have exists_weighted_homogeneous_monic_relation : (E F).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at h_loc_19866
    have h1 : (E F).coeff 0 = 0 := Subtype.ext (by simpa using h_loc_19866)
    apply hirr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h1, map_zero]
  have hprim := hirr.isPrimitive exists_weighted_homogeneous_monic_relation
  have h_irred_41 : Irreducible ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have h_le_8202 : Polynomial.aeval (a i) ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact h_loc_19866
  have h_loc_21698 : Polynomial.aeval (a i) ((E p).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact h_loc_66
  obtain ⟨Q, hQ⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map
    ((Dvd.intro _ (minpoly.eq_of_irreducible h_irred_41 h_le_8202)).trans (minpoly.dvd _ (a i) h_loc_21698))
  refine ⟨E.symm Q, E.injective ?_⟩
  rw [map_mul, E.apply_symm_apply, ← hQ]

theorem exists_common_number_field {A B M : Type*} [CommRing A] [CommRing B] [Field M] [IsAlgClosed M]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B))
    (φ : A →+* M) : ∃ ψ : B →+* M, ∀ r, ψ (algebraMap A B r) = φ r := by
  classical
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
    (RingHom.ker φ) ⊥ (by
      intro r hr
      have h0 : algebraMap A B r = 0 := hr
      rw [hinj (h0.trans (map_zero _).symm)]
      exact zero_mem _)
  have := hQ
  let χ : A ⧸ Q.comap (algebraMap A B) →+* M := Ideal.Quotient.lift _ φ (fun r hr => by
    rw [← RingHom.mem_ker, ← hQP]; exact hr)
  have hχ : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ Q.under A
    rw [hQP]
    exact hz
  let _ : Algebra (A ⧸ Q.comap (algebraMap A B)) M := χ.toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) M :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hχ
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective)
  let g : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] M := IsAlgClosed.lift
  refine ⟨(g : B ⧸ Q →+* M).comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap A B r) =
      algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, RingHom.coe_coe, g.commutes]
  rfl

theorem field_tower_principle_transfer {L M : Type} {A : Type*} [Field L] [Field M] [IsAlgClosed M] [CommRing A]
    [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) (φ : A →+* M) (u : Fin 4 → A)
    (h : field_tower_principle_1 fun i => algebraMap A L (u i)) : field_tower_principle_1 fun i => φ (u i) := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, h_loc_9427, h1, h2⟩ := h
  have hi : ∀ (t : L) (m : ℕ) (r : A), 0 < m → t ^ m = algebraMap A L r →
      t ∈ integralClosure A L := fun t m r hm ht => IsIntegral.of_pow hm (by
        rw [ht]; exact isIntegral_algebraMap)
  have hinj : Function.Injective (algebraMap A (integralClosure A L)) := by
    intro r s hrs
    exact hA (congrArg (fun z : integralClosure A L => (z : L)) hrs)
  obtain ⟨ψ, hψ⟩ := exists_common_number_field hinj φ
  have key : ∀ (z : integralClosure A L) (m : ℕ) (r : A), (z : L) ^ m = algebraMap A L r →
      ψ z ^ m = φ r := by
    intro z m r hz
    rw [← hψ r, ← map_pow]
    congr 1
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hz)
  obtain ⟨zα, rfl⟩ : ∃ z : integralClosure A L, (z : L) = α :=
    ⟨⟨α, hi α 4 2 (by norm_num) (by rw [hα, map_ofNat])⟩, rfl⟩
  obtain ⟨projective_filtration_family, rfl⟩ : ∃ z : integralClosure A L, (z : L) = A₁ :=
    ⟨⟨A₁, hi A₁ 8 (u (σ 0)) (by norm_num) hA₁⟩, rfl⟩
  obtain ⟨projective_reduction_family, rfl⟩ : ∃ z : integralClosure A L, (z : L) = B₁ :=
    ⟨⟨B₁, hi B₁ 8 (u (σ 1)) (by norm_num) hB₁⟩, rfl⟩
  obtain ⟨not_mem_of_residue_relations, rfl⟩ : ∃ z : integralClosure A L, (z : L) = C₁ :=
    ⟨⟨C₁, hi C₁ 8 (-u (σ 2)) (by norm_num) (by rw [hC₁, map_neg])⟩, rfl⟩
  obtain ⟨h_le_963, rfl⟩ : ∃ z : integralClosure A L, (z : L) = E₁ :=
    ⟨⟨E₁, hi E₁ 8 (-u (σ 3)) (by norm_num) (by rw [h_loc_9427, map_neg])⟩, rfl⟩
  have r1 : projective_filtration_family ^ 2 + projective_reduction_family ^ 2 = zα * not_mem_of_residue_relations * h_le_963 := Subtype.ext (by push_cast; exact h1)
  have r2 : not_mem_of_residue_relations ^ 2 + h_le_963 ^ 2 = zα * projective_filtration_family * projective_reduction_family := Subtype.ext (by push_cast; exact h2)
  refine ⟨σ, ψ zα, ψ projective_filtration_family, ψ projective_reduction_family, ψ not_mem_of_residue_relations, ψ h_le_963, ?_, key projective_filtration_family 8 _ hA₁, key projective_reduction_family 8 _ hB₁, ?_, ?_, ?_, ?_⟩
  · rw [key zα 4 2 (by rw [hα, map_ofNat]), map_ofNat]
  · rw [key not_mem_of_residue_relations 8 (-u (σ 2)) (by rw [hC₁, map_neg]), map_neg]
  · rw [key h_le_963 8 (-u (σ 3)) (by rw [h_loc_9427, map_neg]), map_neg]
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r1
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r2

theorem field_tower_principle_smul {M : Type} [Field M] [IsAlgClosed M] (b : M) (u : Fin 4 → M) (h : field_tower_principle_1 u) :
    field_tower_principle_1 fun i => b * u i := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, h_loc_9427, h1, h2⟩ := h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 8)
  refine ⟨σ, α, β * A₁, β * B₁, β * C₁, β * E₁, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hβ, hA₁]
  · rw [mul_pow, hβ, hB₁]
  · rw [mul_pow, hβ, hC₁, mul_neg]
  · rw [mul_pow, hβ, h_loc_9427, mul_neg]
  · linear_combination β ^ 2 * h1
  · linear_combination β ^ 2 * h2

end number_field_polynomial_integral_matrix_witness

theorem number_field_polynomial_integral_matrix_witness : dyadic_derivation_condition := by
  intro F _ _ n Ψ c s b x y hfr L _ _ shifted_weierstrass_value period_pair_function hx hΨ h_mem_1067
  classical
  let a : Fin 2 → L := ![shifted_weierstrass_value, period_pair_function]
  have h_loc_3757 : aeval a (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hΨ
  have h_loc_5997 : aeval ![x, y] (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hfr.point.2.2
  have hind : AlgebraicIndependent ℚ fun j : {j : Fin 2 | j ≠ 1} ↦ a j := by
    have : Subsingleton {j : Fin 2 | j ≠ 1} := ⟨fun u v => by
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, wed_100⟩
      apply Subtype.ext
      fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl wed_100⟩
    rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 | j ≠ 1})]
    exact hx
  have exists_det_difference_representation : ∀ p : MvPolynomial (Fin 2) ℚ, aeval a p = 0 → aeval ![x, y] p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := number_field_polynomial_integral_matrix_witness.dvd_of_common_generic_zero hfr.minimal_relation_of_independent_eval 1 hind h_loc_3757 hp
    rw [map_mul, h_loc_5997, zero_mul]
  let pair_eq_code_of_equality : MvPolynomial (Fin 2) ℚ →+* (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range :=
    (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).rangeRestrict.toRingHom
  have hsurj : Function.Surjective pair_eq_code_of_equality := AlgHom.rangeRestrict_surjective _
  let eval_bind_1 : MvPolynomial (Fin 2) ℚ →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp
      (aeval ![x, y] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom
  have hle : RingHom.ker pair_eq_code_of_equality ≤ RingHom.ker eval_bind_1 := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0 : aeval a p = 0 := congrArg Subtype.val hp
    simp [eval_bind_1, exists_det_difference_representation p h0]
  let φ := pair_eq_code_of_equality.liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨eval_bind_1, hle⟩
  have hφ : ∀ p, φ (pair_eq_code_of_equality p) = eval_bind_1 p := fun p =>
    pair_eq_code_of_equality.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨eval_bind_1, hle⟩ p
  let pl : Fin 4 → MvPolynomial (Fin 2) ℚ := fun i =>
    C (c i 0 : ℚ) + C (c i 1 : ℚ) * X 0 + C (c i 2 : ℚ) * X 1
  have mat_106 : ∀ {R : Type} [Field R] [CharZero R] (u v : R) i,
      aeval ![u, v] (pl i) = polynomial_expression_bound_map_of_monomials c 1 u v i := by
    intro R _ _ u v i
    simp [pl, polynomial_expression_bound_map_of_monomials]
  have h_loc_24644 : field_tower_principle_1 fun i => algebraMap (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range L
      (pair_eq_code_of_equality (pl i)) := by
    convert h_mem_1067 using 2 with i
    exact mat_106 shifted_weierstrass_value period_pair_function i
  have hY := number_field_polynomial_integral_matrix_witness.field_tower_principle_smul (algebraMap F (AlgebraicClosure F) b) _
    (number_field_polynomial_integral_matrix_witness.field_tower_principle_transfer Subtype.val_injective φ (fun i => pair_eq_code_of_equality (pl i)) h_loc_24644)
  convert hY using 2 with i
  rw [hfr.point.2.1 i, map_mul, hφ]
  simp only [eval_bind_1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mat_106 x y i]

end w_arith.LevelSeven_1.Field
