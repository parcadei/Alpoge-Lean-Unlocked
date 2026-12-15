import P.ExistsLevelFixingNumberField_M39496

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift
open NumberField IsDedekindDomain WithZero SiegelGeometry.ArithmeticMatrixTheory

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
  (F : Type) [Field F] [NumberField F] [Algebra F L]
def exists_extension_matrix_data : ℕ := Nat.card {g : L ≃ₐ[ℚ] L // g ∈ GeneratedFunctionAlgebra u ∧ ∀ y : F, g (algebraMap F L y) = algebraMap F L y}
lemma aeval_mem_submodule_pow {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.valuation K x ≤ exp (-(n : ℤ)) := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)]
lemma valuation_algebra_map_pow_1 (x : 𝓞 F) : u.valuation L (algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) = (u.under (𝓞 F)).valuation F x ^ exists_extension_matrix_data u F :=
  valuation_bound_of_curve_expansion u F x
lemma up (e : ℕ) {I : Ideal (𝓞 F)} (h : (u.under (𝓞 F)).asIdeal ^ e ∣ I) :
    u.asIdeal ^ (e * exists_extension_matrix_data u F) ∣ I.map (algebraMap (𝓞 F) (𝓞 L)) := by
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, aeval_mem_submodule_pow, valuation_algebra_map_pow_1]
  refine (pow_le_pow_left' ((aeval_mem_submodule_pow _ x e).1 (Ideal.dvd_iff_le.1 h hx)) _).trans_eq ?_
  rw [← exp_nsmul]; congr 1; simp; ring
lemma exists_prime_le_of_derivative_det_not_mem (e : ℕ) {I : Ideal (𝓞 F)} (h : ¬ (u.under (𝓞 F)).asIdeal ^ (e + 1) ∣ I) :
    emultiplicity u.asIdeal (I.map (algebraMap (𝓞 F) (𝓞 L))) ≤ (e * exists_extension_matrix_data u F : ℕ) := by
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at h
  obtain ⟨x, hx, h⟩ := h
  rw [aeval_mem_submodule_pow, not_le] at h
  have x0 : (u.under (𝓞 F)).valuation F x ≠ 0 := (zero_le.trans_lt h).ne'
  rw [← exp_log x0, exp_lt_exp] at h
  refine Order.le_of_lt_add_one (lt_of_lt_of_eq (emultiplicity_lt_iff_not_dvd (k := e * exists_extension_matrix_data u F + 1).2 fun c => ?_) (by simp))
  have := (aeval_mem_submodule_pow u _ _).1 (Ideal.dvd_iff_le.1 c (Ideal.mem_map_of_mem _ hx))
  rw [valuation_algebra_map_pow_1, ← exp_log x0, ← exp_nsmul, exp_le_exp, nsmul_eq_mul] at this
  push_cast at this h
  nlinarith [mul_le_mul_of_nonneg_left (show -(e : ℤ) ≤ _ from by omega : -(e : ℤ) ≤ log ((u.under (𝓞 F)).valuation F x))
    (Int.natCast_nonneg (exists_extension_matrix_data u F))]
lemma mul_local_degree_le_card {p : ℕ} (hp : p.Prime) (e : ℕ) (h : (u.under (𝓞 F)).asIdeal ^ e ∣ Ideal.span {(p : 𝓞 F)}) :
    e * exists_extension_matrix_data u F ≤ Nat.card (GeneratedFunctionAlgebra u) := by
  have h1 := up u F e h
  have h2 : ¬ (u.under (𝓞 ℚ)).asIdeal ^ (1 + 1) ∣ Ideal.span {(p : 𝓞 ℚ)} := fun c => by
    have pr : Prime (p : 𝓞 ℚ) := by
      rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
      simpa using Nat.prime_iff_prime_int.1 hp
    have := ((Ideal.prime_span_singleton_iff.2 pr).squarefree _ (by rwa [pow_add, pow_one] at c))
    exact (u.under (𝓞 ℚ)).prime.not_unit this
  have h3 := exists_prime_le_of_derivative_det_not_mem u ℚ 1 h2
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h3
  have h4 := (le_emultiplicity_of_pow_dvd h1).trans h3
  have : exists_extension_matrix_data u ℚ = Nat.card (GeneratedFunctionAlgebra u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this] at h4
  exact_mod_cast h4
end

theorem scaled_ball_mean_le_integral (A : SiegelGeometry.F.zilber_pink_height_bound_13) : eliminant_differential_continuity_condition := by
  classical
  intro K _
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_level_fixing_number_field K
  refine ⟨Real.log 4 + Real.log N, fun κ _ ξ k _ T lam hk hT hW => ?_⟩
  obtain ⟨L, _, _, h_loc_10895⟩ := exists_finite_galois_overfield k
  have : NumberField L := NumberField.of_module_finite ℚ L
  have h_mem_1746 : ∀ i, ξ i ∈ k := fun i => hk ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have coordinate_bilinear_form : K ≤ k := hk ▸ le_sup_left
  have affine_combination_mem_target : ∀ t, t ∈ T ↔ t ∈ RationalAndLocalMatrixData K ξ ∧ t ≠ ξ := fun t => by rw [← Finset.mem_coe, hT]; rfl
  let F : T → Equ_100 := fun t => k ⊔ IntermediateField.adjoin ℚ (Set.range t.1)
  have transform_complex_function : ∀ t : T, ∀ i, t.1 i ∈ F t := fun t i => le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have ComplexMatrixIdentities : ∀ t, F t ≤ L := fun t => sup_le h_loc_10895 (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, -, e⟩ := ((affine_combination_mem_target t).1 t.2).1
    have := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L ⟨ξ i, h_loc_10895 (h_mem_1746 i)⟩
    have e' : t.1 i = _ := (congrFun e i).trans this.symm
    rw [e']; exact Subtype.prop _))
  letI ack_lower_bounds : Algebra k L := (IntermediateField.inclusion h_loc_10895).toRingHom.toAlgebra
  letI estimate_of_bounded_index : ∀ t, Algebra (F t) L := fun t => (IntermediateField.inclusion (ComplexMatrixIdentities t)).toRingHom.toAlgebra
  have h_loc_20774 : ∀ t, NumberField (F t) := fun t =>
    have := FiniteDimensional.of_injective (IntermediateField.inclusion (ComplexMatrixIdentities t)).toLinearMap 
      (IntermediateField.inclusion_injective (ComplexMatrixIdentities t))
    NumberField.of_module_finite ℚ _
  have fix : ∀ (g : L ≃ₐ[ℚ] L) (E : Equ_100) (s : κ → ℂ) (h : E ⊔ IntermediateField.adjoin ℚ (Set.range s) ≤ L),
      (∀ y : L, y.1 ∈ E → g y = y) → (∀ y : L, y.1 ∈ Set.range s → g y = y) →
      ∀ y : L, y.1 ∈ E ⊔ IntermediateField.adjoin ℚ (Set.range s) → g y = y := fun g E s h h1 h2 y hy => by
    have m : ∀ y : L, y.1 ∈ IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers g)) ↔ g y = y := fun y => by
      rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      exact ⟨fun c => c g (Subgroup.mem_zpowers g), fun c f hf =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 c hf⟩
    refine (m y).1 ((sup_le (fun x hx => (m ⟨x, h (le_sup_left (a := E) hx)⟩).2 (h1 _ hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => (m ⟨x, h (le_sup_right (a := E)
        (IntermediateField.subset_adjoin _ _ hx))⟩).2 (h2 _ hx)) : _ ≤ IntermediateField.lift _) hy)
  choose O hO using fun u : HeightOneSpectrum (𝓞 L) => exists_valuation_subring_comap (algebraMap L ℂ) (u.valuation L).valuationSubring
  have translation_integral_polynomial_condition : ∀ u : HeightOneSpectrum (𝓞 L), (u.valuation L).IsEquiv ((O u).comap (algebraMap L ℂ)).valuation :=
    fun u => hO u ▸ Valuation.isEquiv_valuation_valuationSubring _
  have lt : ∀ (u : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L), (O u).valuation ((x : L) : ℂ) < 1 ↔ x ∈ u.asIdeal := fun u x => by
    rw [← u.valuation_lt_one_iff_mem (K := L), (translation_integral_polynomial_condition u).lt_one_iff_lt_one, valuation_comap_lt_one_iff_map_lt_one]; rfl
  set D := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) with hD
  have padic_field_derivation : D ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  let U := (Ideal.finite_factors padic_field_derivation).toFinset
  let S : ∀ t : T, Finset (HeightOneSpectrum (𝓞 (F t))) := fun t =>
    (U.filter fun u => matrix_subspace_map_condition ξ t.1 (O u)).image fun u => u.under (𝓞 (F t))
  set d := Module.finrank ℚ k with hd
  set m := primorial d * N with hm
  have height_ratio_le : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le padic_field_derivation]
    intro IntegralFieldRealization h_le_7967
    by_cases h_loc_13041 : IntegralFieldRealization ∣ D
    swap
    · rw [emultiplicity_eq_zero.mpr h_loc_13041]; exact zero_le
    let u : HeightOneSpectrum (𝓞 L) := ⟨IntegralFieldRealization, (Ideal.prime_iff_isPrime h_le_7967.ne_zero).1 h_le_7967, h_le_7967.ne_zero⟩
    change emultiplicity u.asIdeal _ ≤ emultiplicity u.asIdeal _
    obtain ⟨p, hp, hpP, -⟩ := IntegralPlaces.P.exists_prime_dvd_ideal_abs_norm _ (u.under (𝓞 k)).prime
    by_cases pm : p ∣ m
    · obtain ⟨e, -, h1, h2⟩ := IntegralPlaces.P.prime_ideal_count_lt_power _ (u.under (𝓞 k)).prime p hp hpP
      refine (exists_prime_le_of_derivative_det_not_mem u k (e * d) fun c => h2 ((pow_dvd_pow _ (Nat.le_succ _)).trans c)).trans
        (le_emultiplicity_of_pow_dvd ((up u k _ ?_).mul_right _))
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd (h1.trans ?_) d
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast pm
    have dp : d < p := not_le.1 fun c => pm (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)) _)
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    have infinite_place_nat_cast_5 : (O u).valuation (N : ℂ) = 1 := by
      refine le_antisymm (((O u).valuation_le_one_iff _).2 (natCast_mem _ N)) (not_lt.1 fun c => ?_)
      have : (N : 𝓞 L) ∈ u.asIdeal := (lt u N).1 (by simpa using c)
      obtain ⟨x, y, e⟩ := (Nat.Coprime.cast (R := 𝓞 L) (hp.coprime_iff_not_dvd.2 fun c => pm (c.mul_left _)))
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ pu) (Ideal.mul_mem_left _ _ this)))
    obtain ⟨e, h1, h2⟩ := inertia_action_of_finite_order _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have affine_lie_morphism_of_torsion_fixed := lift (transformation_condition_of_mem A) L u (O u) (translation_integral_polynomial_condition u) hp.ne_zero vp
    have preserves_sum_symplectic_forms : ∀ g ∈ GeneratedFunctionAlgebra u, ∀ y : L, y.1 ∈ K → g y = y := fun g hg y hy => by
      obtain ⟨σ, s1, s2⟩ := affine_lie_morphism_of_torsion_fixed g hg
      exact Subtype.ext ((s2 y).symm.trans (hN _ σ infinite_place_nat_cast_5 s1 _ hy))
    let x : κ → L := fun i => ⟨ξ i, h_loc_10895 (h_mem_1746 i)⟩
    have bounded_analytic_chart_of_prime : ∀ g ∈ GeneratedFunctionAlgebra u, (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ h_loc_10895) (preserves_sum_symplectic_forms g hg) (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => matrix_subspace_map_condition ξ t.1 (O u)
    have lie_102 : Nat.card (GeneratedFunctionAlgebra u) ≤ exists_extension_matrix_data u k + ∑ t ∈ T', exists_extension_matrix_data u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ GeneratedFunctionAlgebra u) ⊆ (Finset.univ.filter fun g => g ∈ GeneratedFunctionAlgebra u ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => g ∈ GeneratedFunctionAlgebra u ∧ φ g = t.1 := fun g hg => by
        have hg := (Finset.mem_filter.1 hg).2
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := affine_lie_morphism_of_torsion_fixed g hg
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (affine_combination_mem_target _).2 ⟨⟨σ, hN _ σ infinite_place_nat_cast_5 s1, e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [exists_extension_matrix_data, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1, fun y =>
          bounded_analytic_chart_of_prime g h.1 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [exists_extension_matrix_data, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => g ∈ GeneratedFunctionAlgebra u ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, joint_relation_ideal, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, h_loc_384, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem joint_relation_ideal) h_loc_384
      have affine_relation_system_and : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (ComplexMatrixIdentities t) (bounded_analytic_chart_of_prime _ aI affine_relation_system_and) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := commutator_has_prime_power_order u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI joint_relation_ideal
      have w : _ = x i := fixes_base_of_prime_power_order k hp dp hn ⟨ξ i, h_mem_1746 i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, affine_relation_system_and] at w'
      rw [e]; exact w'
    have r := mul_local_degree_le_card u k hp _ h1
    refine (exists_prime_le_of_derivative_det_not_mem u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    refine (pow_dvd_pow _ (show _ ≤ ∑ t ∈ T', exists_extension_matrix_data u (F t) by rw [add_mul] at r; omega)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 h_loc_13041, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := mul_pos (primorial_pos d) is_compatible_lie_extension
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have map_zeta_ratio_inv_action : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have determinant_product_equations_of_fintype : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm height_ratio_le
  rw [map_mul, map_prod] at h1
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz map_zeta_ratio_inv_action) (Finset.prod_ne_zero_iff.2 fun t _ => by exact_mod_cast nz (determinant_product_equations_of_fintype t)))) h1))
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz map_zeta_ratio_inv_action) (Finset.prod_ne_zero_iff.2 fun t _ => nz (determinant_product_equations_of_fintype t)),
    Real.log_prod fun t _ => nz (determinant_product_equations_of_fintype t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := log_norm_extension_identity k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e2 := log_norm_extension_identity k L (Ideal.span {(m : 𝓞 k)} ^ d)
  rw [map_pow Ideal.absNorm, Ideal.absNorm_span_singleton, show (m : 𝓞 k) = algebraMap ℤ (𝓞 k) m by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, map_natCast, ← hd] at e2
  have spe_100 : ∀ t : T, Real.log (Ideal.absNorm ((∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)))) ≤
      lam t * Module.finrank ℚ L := fun t => by
    have w := hW t t.2 (F t) le_sup_left (transform_complex_function t) (S t) fun v wed_100 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 wed_100
      exact ⟨O u, (Finset.mem_filter.1 hu).2, fun a => lt u (algebraMap (𝓞 (F t)) (𝓞 L) a)⟩
    have e := log_norm_extension_identity (F t) L (∏ v ∈ S t, v.asIdeal)
    rw [map_prod Ideal.absNorm, Nat.cast_prod, Real.log_prod fun v _ => by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot] at e
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F t)))
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right w n0.le
  have finite_prime_condition_of_max_valuation_diff := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => spe_100 t
  rw [← Finset.sum_mul, Finset.sum_coe_sort T lam] at finite_prime_condition_of_max_valuation_diff
  have lm : Real.log m ≤ (Real.log 4 + Real.log N) * d := by
    have : (m : ℝ) ≤ 4 ^ d * N := by exact_mod_cast Nat.mul_le_mul_right N (primorial_le_four_pow d)
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    nlinarith [Real.log_natCast_nonneg N]
  rw [field_height_constant, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl finite_prime_condition_of_max_valuation_diff)) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift
