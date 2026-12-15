import P.ModelLiftingPrinciples_M83199

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

open MvPolynomial IsLocalRing

private lemma aeval_smul_of_is_homogeneous {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : A) (x : σ → A) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private lemma value_map_of_derivation_compatibility {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CommonFormallyEtaleHypersurfaceChart A) : value_1 Δ (map f G) = f (value_1 Δ G) := by
  simp only [value_1, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma exists_finite_extension_evaluation {k L ι : Type} [Field k] [Field L] [Algebra k L] [Finite ι]
    (v : ι → L) (Q : MvPolynomial ι k) (hQ : aeval v Q ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (f : MvPolynomial ι k →ₐ[k] K), (∀ P, aeval v P = 0 → f P = 0) ∧ f Q ≠ 0 := by
  let w : Option ι → L := fun o => o.elim (aeval v Q)⁻¹ v
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (RingHom.ker (aeval w : MvPolynomial (Option ι) k →ₐ[k] L))
    (by rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]; simp)
  let _ := Ideal.Quotient.field M
  have : Algebra.FiniteType k (MvPolynomial (Option ι) k ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M)
      (Ideal.Quotient.mkₐ_surjective k M)
  have exists_det_difference_representation : ∀ P, aeval w P = 0 → Ideal.Quotient.mkₐ k M P = 0 := fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr hP))
  have hw : ∀ P : MvPolynomial ι k, aeval w (rename (Option.some : ι → Option ι) P) = aeval v P := fun P => by
    rw [aeval_rename]; congr 1
  refine ⟨_, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing k _,
    (Ideal.Quotient.mkₐ k M).comp (rename (R := k) (Option.some : ι → Option ι)), fun P hP => exists_det_difference_representation _ ((hw P).trans hP), fun h0 => ?_⟩
  have h1 := exists_det_difference_representation (X none * rename (Option.some : ι → Option ι) Q - 1) (by simp [hw, w, hQ])
  have h_loc_23187 : Ideal.Quotient.mkₐ k M (rename (Option.some : ι → Option ι) Q) = 0 := h0
  rw [map_sub, map_mul, h_loc_23187, mul_zero, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma exists_common_number_field {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra (ResidueField O) K] [Module.Finite (ResidueField O) K] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (ψ : R →+* K), Function.Surjective ψ ∧
      ψ.comp (algebraMap O R) = (algebraMap (ResidueField O) K).comp (residue O) ∧
      RingHom.ker ψ ≤ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ a : O, algebraMap O R a ∈ (maximalIdeal O ^ 2).map (algebraMap O R) →
        a ∈ maximalIdeal O ^ 2 := by
  have : Finite K := Module.finite_of_finite (ResidueField O)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ResidueField O) K
  have hint : IsIntegral (ResidueField O) θ := .of_finite _ θ
  obtain ⟨h, is_unit_of_matrix_base_change, exists_weighted_homogeneous_monic_relation, h_monic_17⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective residue_surjective _) (minpoly.monic hint)
  let ψ : AdjoinRoot h →+* K := AdjoinRoot.lift ((algebraMap _ K).comp (residue O)) θ (by
    rw [← Polynomial.eval₂_map, is_unit_of_matrix_base_change, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
  have hψ : ∀ q, ψ (AdjoinRoot.mk h q) = Polynomial.aeval θ (q.map (residue O)) := fun q => by
    rw [AdjoinRoot.lift_mk, Polynomial.aeval_def, Polynomial.eval₂_map]
  refine ⟨AdjoinRoot h, inferInstance, inferInstance, ψ, fun z => ?_, ?_, fun r hr => ?_, ?_⟩
  · have hz : z ∈ Algebra.adjoin (ResidueField O) {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective p
    exact ⟨AdjoinRoot.mk h q, hψ q⟩
  · ext a; simp [ψ, AdjoinRoot.algebraMap_eq]
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
    have hq : AdjoinRoot.mk h q = AdjoinRoot.mk h (q %ₘ h) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div q h]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [RingHom.mem_ker, hq, hψ] at hr
    have house_zero_2 : (q %ₘ h).map (residue O) = 0 := by
      by_contra eva_108
      have h1 := minpoly.degree_le_of_ne_zero (ResidueField O) θ eva_108 hr
      have h2 := (Polynomial.degree_map_le (f := residue O) (p := q %ₘ h)).trans_lt
        (Polynomial.degree_modByMonic_lt q h_monic_17)
      rw [Polynomial.degree_eq_natDegree h_monic_17.ne_zero, exists_weighted_homogeneous_monic_relation,
        ← Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    rw [hq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, house_zero_2, Polynomial.coeff_zero]
  · intro a ha
    let pb := AdjoinRoot.powerBasis' h_monic_17
    have hpos : 0 < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, exists_weighted_homogeneous_monic_relation]; exact minpoly.natDegree_pos hint
    let π : AdjoinRoot h →ₗ[O] O := (Finsupp.lapply ⟨0, hpos⟩).comp pb.basis.repr.toLinearMap
    have hπ : π (algebraMap O (AdjoinRoot h) a) = a := by
      have h1 : (1 : AdjoinRoot h) = pb.basis ⟨0, hpos⟩ := by simp [PowerBasis.coe_basis]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
      simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hle : (maximalIdeal O ^ 2) • (⊤ : Submodule O (AdjoinRoot h)) ≤
        Submodule.comap π (maximalIdeal O ^ 2) :=
      Submodule.smul_le.mpr fun r hr n _ => by
        rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
    have ha' : algebraMap O (AdjoinRoot h) a ∈ (maximalIdeal O ^ 2) • (⊤ : Submodule O _) := by
      rw [Ideal.smul_top_eq_map]; exact ha
    have := hle ha'
    rwa [Submodule.mem_comap, hπ] at this

theorem discriminant_of_integral_extension : integral_discriminant_condition := by
  intro h_loc_16225 δ Δ hδ hΔ O _ _ _ G hG com_102 L _ _ x y i hxi hyi h_ne_zero_1114 h_loc_14348 h_arg_12375
  by_contra hy
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ : ∃ com_109, y com_109 ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have h_ne_25 : com_109 ≠ i := fun h => matrix_comparison_of_local_data (h ▸ hyi)
  set G' : CommonFormallyEtaleHypersurfaceChart (ResidueField O) := map (residue O) G with hG'
  have h_loc_3896 : G'.IsHomogeneous δ := hG.map _
  let v : Fin 3 ⊕ Fin 3 → L := Sum.elim x y
  have wed_100 : ∀ P : MvPolynomial (Fin 3) (ResidueField O),
      aeval v (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) = aeval x P :=
    fun P => by rw [aeval_rename]; rfl
  obtain ⟨K, _, _, _, f, hf, h_mem_1557⟩ := exists_finite_extension_evaluation v
    (X (Sum.inl i) * X (Sum.inr com_109) : MvPolynomial (Fin 3 ⊕ Fin 3) (ResidueField O))
    (by simpa [v] using mul_ne_zero hxi matrix_comparison_of_local_data)
  let x' : Fin 3 → K := fun j => f (X (Sum.inl j))
  let y' : Fin 3 → K := fun j => f (X (Sum.inr j))
  have hx' : ∀ P, aeval x' P = f (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) := fun P => by
    conv_rhs => rw [aeval_unique f, aeval_rename]
    rfl
  have h_ne_zero_1035 : x' i ≠ 0 := fun h => h_mem_1557 (by simp [map_mul, x'] at h ⊢; exact Or.inl h)
  have h_ne_zero_428 : y' com_109 ≠ 0 := fun h => h_mem_1557 (by simp [map_mul, y'] at h ⊢; exact Or.inr h)
  have h_loc_3395 : y' i = 0 := hf _ (by simpa [v] using hyi)
  have continuous_matrix_eq : aeval x' G' = 0 := by rw [hx']; exact hf _ (by rw [wed_100]; exact h_ne_zero_1114)
  have differential_eq : ∀ j, aeval x' (pderiv j G') = 0 := fun j => by
    rw [hx']; exact hf _ (by rw [wed_100]; exact congrFun h_loc_14348 j)
  have lift_compatibility_1 : ∀ j ≠ i, ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k = 0 := fun j hj => by
    have := hf (∑ k, rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (pderiv k (pderiv j G')) * X (Sum.inr k))
      (by simpa [wed_100, v] using h_arg_12375 j hj)
    simpa [hx', y'] using this
  set c := (x' i)⁻¹
  set d := (y' com_109)⁻¹
  let x'' := c • x'
  let y'' := d • y'
  have h_loc_7033 : x'' i = 1 := by simp [x'', c, h_ne_zero_1035]
  have h_loc_12051 : y'' i = 0 := by simp [y'', h_loc_3395]
  have h_loc_11494 : y'' com_109 = 1 := by simp [y'', d, h_ne_zero_428]
  have hle_101 : aeval x'' G' = 0 := by simp [x'', aeval_smul_of_is_homogeneous h_loc_3896, continuous_matrix_eq]
  have hle_122 : ∀ j, aeval x'' (pderiv j G') = 0 := fun j => by
    simp [x'', aeval_smul_of_is_homogeneous h_loc_3896.pderiv, differential_eq j]
  have h_le_447 : ∀ j ≠ i, ∑ k, aeval x'' (pderiv k (pderiv j G')) * y'' k = 0 := fun j hj => by
    simp only [x'', y'', aeval_smul_of_is_homogeneous h_loc_3896.pderiv.pderiv, Pi.smul_apply, smul_eq_mul]
    calc ∑ k, c ^ (δ - 1 - 1) * aeval x' (pderiv k (pderiv j G')) * (d * y' k)
        = c ^ (δ - 1 - 1) * d * ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [lift_compatibility_1 j hj, mul_zero]
  obtain ⟨R, _, _, ψ, hsurj, hcomp, exists_det_difference_representation, h_loc_10773⟩ := exists_common_number_field (O := O) K
  have trace_bound_of_entry_bounds : ∀ (P : MvPolynomial (Fin 3) O) (z : Fin 3 → R),
      ψ (eval z (map (algebraMap O R) P)) = aeval (ψ ∘ z) (map (residue O) P) := fun P z => by
    rw [eval_map, hom_eval₂, hcomp, aeval_def, eval₂_map]; rfl
  let I := (maximalIdeal O).map (algebraMap O R)
  have hmem : ∀ t, ψ t = 0 → t ∈ I := fun t ht => exists_det_difference_representation (RingHom.mem_ker.mpr ht)
  let matrix_lattice_of_coprime_level : Fin 3 → R := fun j => if j = i then 1 else Function.surjInv hsurj (x'' j)
  let matrix_condition_of_principal_part : Fin 3 → R := fun j =>
    if j = i then 0 else if j = com_109 then 1 else Function.surjInv hsurj (y'' j)
  have hxt : ψ ∘ matrix_lattice_of_coprime_level = x'' := funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [matrix_lattice_of_coprime_level, h_loc_7033]
    · simp [matrix_lattice_of_coprime_level, hj, Function.surjInv_eq hsurj]
  have field_condition_of_dehomogenization_1 : ∀ k, ψ (matrix_condition_of_principal_part k) = y'' k := fun k => by
    by_cases hk : k = i
    · subst hk; simp [matrix_condition_of_principal_part, h_loc_12051]
    · by_cases hk' : k = com_109
      · subst hk'; simp [matrix_condition_of_principal_part, hk, h_loc_11494]
      · simp [matrix_condition_of_principal_part, hk, hk', Function.surjInv_eq hsurj]
  set growth_subalgebra : CommonFormallyEtaleHypersurfaceChart R := map (algebraMap O R) G
  have h_mem_391 : ∀ j, prime_factors_at_chart growth_subalgebra matrix_lattice_of_coprime_level j ∈ I := fun j => by
    apply hmem
    change ψ (eval matrix_lattice_of_coprime_level (pderiv j (map (algebraMap O R) G))) = 0
    rw [pderiv_map, trace_bound_of_entry_bounds, hxt, ← pderiv_map]
    exact hle_122 j
  have h_mem_387 : eval matrix_lattice_of_coprime_level growth_subalgebra ∈ I := hmem _ (by rw [trace_bound_of_entry_bounds, hxt]; exact hle_101)
  have h_ne_127 : ∀ j ≠ i, ∑ k, eval matrix_lattice_of_coprime_level (pderiv k (pderiv j growth_subalgebra)) * matrix_condition_of_principal_part k ∈ I := fun j hj => by
    apply hmem
    simp only [map_sum, map_mul, field_condition_of_dehomogenization_1, growth_subalgebra, pderiv_map, trace_bound_of_entry_bounds, hxt]
    simp only [← pderiv_map]
    exact h_le_447 j hj
  have hsq := (h_loc_16225 δ Δ hδ hΔ R growth_subalgebra matrix_lattice_of_coprime_level i I (hG.map _) (by simp [matrix_lattice_of_coprime_level]) h_mem_391).2 matrix_condition_of_principal_part com_109 h_mem_387
    (by simp [matrix_condition_of_principal_part]) (by simp [matrix_condition_of_principal_part, h_ne_25]) h_ne_127
  rw [value_map_of_derivation_compatibility] at hsq
  have h_le_1978 : algebraMap O R (value_1 Δ G) ∈ (maximalIdeal O ^ 2).map (algebraMap O R) := by
    rw [Ideal.map_pow]; exact hsq
  exact com_102 (h_loc_10773 _ h_le_1978)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
