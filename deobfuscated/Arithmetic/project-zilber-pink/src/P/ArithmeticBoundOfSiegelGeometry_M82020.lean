import P.ScaledBallMeanLeIntegral_M45783
import P.MapAevalEqZeroOfKerLe_M05219

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.SubexponentialWeightedAction
open NumberField IsDedekindDomain WithZero SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift

lemma low {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
    (F : Type) [Field F] [NumberField F] [Algebra F L] {p : ℕ} (hp : p.Prime) (pu : (p : 𝓞 L) ∈ u.asIdeal) :
    ∃ f : ℕ, Nat.card (GeneratedFunctionAlgebra u) ≤ (f + 1) * exists_extension_matrix_data u F ∧ (u.under (𝓞 F)).asIdeal ^ f ∣ differentIdeal ℤ (𝓞 F) := by
  have field_absolute_value : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have fin := FiniteMultiplicity.of_prime_left (u.under (𝓞 F)).prime field_absolute_value
  have h1 := exists_prime_le_of_derivative_det_not_mem u F _ (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))
  have h2 := up u ℚ 1 (I := Ideal.span {(p : 𝓞 ℚ)}) (by
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_comap.2 (by simpa using pu))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h2
  have h3 := (le_emultiplicity_of_pow_dvd h2).trans h1
  have : exists_extension_matrix_data u ℚ = Nat.card (GeneratedFunctionAlgebra u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this, Nat.cast_le] at h3
  have : (Ideal.span {(p : ℤ)}).IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp)).isMaximal (by simpa using hp.ne_zero)
  refine ⟨_ - 1, h3.trans (Nat.mul_le_mul_right _ le_tsub_add), pow_sub_one_dvd_differentIdeal (p := Ideal.span {(p : ℤ)}) ℤ _ _
    (by simpa using hp.ne_zero) ?_⟩
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact pow_multiplicity_dvd _ _

theorem arithmetic_bound_of_siegel_geometry (A : SiegelGeometry.F.zilber_pink_height_bound_13) : field_height_constant_le_finrank_sq_add_sum := by
  classical
  refine ⟨Real.log 4, fun K k _ _ κ _ ξ T lam hk hT hW => ?_⟩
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
  letI h_loc_19056 : Algebra K L := (IntermediateField.inclusion (coordinate_bilinear_form.trans h_loc_10895)).toRingHom.toAlgebra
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
  set m := primorial d with hm
  have height_ratio_le : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) * ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L))) := by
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
    have dp : d < p := not_le.1 fun c => pm
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩))
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    obtain ⟨e, h1, h2⟩ := inertia_action_of_finite_order _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have affine_lie_morphism_of_torsion_fixed := lift (transformation_condition_of_mem A) L u (O u) (translation_integral_polynomial_condition u) hp.ne_zero vp
    let ThetaLevelHypotheses : (L ≃ₐ[ℚ] L) → Prop := fun g => ∀ y : L, y.1 ∈ K → g y = y
    let x : κ → L := fun i => ⟨ξ i, h_loc_10895 (h_mem_1746 i)⟩
    have bounded_analytic_chart_of_prime : ∀ g, ThetaLevelHypotheses g → (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ h_loc_10895) hg (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => matrix_subspace_map_condition ξ t.1 (O u)
    have lie_102 : exists_extension_matrix_data u K ≤ exists_extension_matrix_data u k + ∑ t ∈ T', exists_extension_matrix_data u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ GeneratedFunctionAlgebra u ∧ ∀ y : K, g (algebraMap K L y) = algebraMap K L y) ⊆
          (Finset.univ.filter fun g => (g ∈ GeneratedFunctionAlgebra u ∧ ThetaLevelHypotheses g) ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => (g ∈ GeneratedFunctionAlgebra u ∧ ThetaLevelHypotheses g) ∧ φ g = t.1 := fun g hg => by
        have hg : g ∈ GeneratedFunctionAlgebra u ∧ ThetaLevelHypotheses g := ⟨(Finset.mem_filter.1 hg).2.1, fun y hy => (Finset.mem_filter.1 hg).2.2 ⟨y.1, hy⟩⟩
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := affine_lie_morphism_of_torsion_fixed g hg.1
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (affine_combination_mem_target _).2 ⟨⟨σ, fun a ha => (s2 ⟨a, h_loc_10895 (coordinate_bilinear_form ha)⟩).trans
          (congrArg Subtype.val (hg.2 _ ha)), e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [exists_extension_matrix_data, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [exists_extension_matrix_data, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1.1, fun y =>
          bounded_analytic_chart_of_prime g h.1.2 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [exists_extension_matrix_data, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => (g ∈ GeneratedFunctionAlgebra u ∧ ThetaLevelHypotheses g) ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, ⟨joint_relation_ideal, augmented_witt_coordinate⟩, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, ⟨h_loc_384, preserves_sum_symplectic_forms⟩, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem joint_relation_ideal) h_loc_384
      have h_loc_19056 : ThetaLevelHypotheses (b⁻¹ * g) := fun y hy => by
        rw [AlgEquiv.mul_apply, preserves_sum_symplectic_forms y hy]; exact (AlgEquiv.symm_apply_eq b).2 (augmented_witt_coordinate y hy).symm
      have affine_relation_system_and : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (ComplexMatrixIdentities t) (bounded_analytic_chart_of_prime _ h_loc_19056 affine_relation_system_and) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := commutator_has_prime_power_order u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI joint_relation_ideal
      have w : _ = x i := fixes_base_of_prime_power_order k hp dp hn ⟨ξ i, h_mem_1746 i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, affine_relation_system_and] at w'
      rw [e]; exact w'
    have r := mul_local_degree_le_card u k hp _ h1
    refine (exists_prime_le_of_derivative_det_not_mem u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    obtain ⟨f, f1, f2⟩ := low u K hp pu
    refine (pow_dvd_pow _ (show _ ≤ f * exists_extension_matrix_data u K + ∑ t ∈ T', exists_extension_matrix_data u (F t) by rw [add_mul] at r f1; omega)).trans ?_
    rw [pow_add]
    refine mul_dvd_mul (up u K f f2) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 h_loc_13041, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := primorial_pos d
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have map_zeta_ratio_inv_action : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have determinant_product_equations_of_fintype : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm height_ratio_le
  rw [map_mul, map_mul, map_prod] at h1
  have z0 := nz (F := K) (differentIdeal_ne_bot (A := ℤ))
  have unit_equation_ratio_height_le := Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => nz (determinant_product_equations_of_fintype t)
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz map_zeta_ratio_inv_action) (mul_ne_zero (by exact_mod_cast z0) (by exact_mod_cast unit_equation_ratio_height_le)))) h1))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz map_zeta_ratio_inv_action) (mul_ne_zero z0 unit_equation_ratio_height_le), Real.log_mul z0 unit_equation_ratio_height_le,
    Real.log_prod fun t _ => nz (determinant_product_equations_of_fintype t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := log_norm_extension_identity k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e0 := log_norm_extension_identity K L (differentIdeal ℤ (𝓞 K))
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), Nat.cast_natAbs, Int.cast_abs] at e0
  have h_loc_5979 : Real.log (Ideal.absNorm ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)))) = field_height_constant K * Module.finrank ℚ L := by
    rw [field_height_constant, div_mul_eq_mul_div, ← e0, mul_div_cancel_right₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne']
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
  have lm : Real.log m ≤ Real.log 4 * d := by
    have : (m : ℝ) ≤ 4 ^ d := by exact_mod_cast primorial_le_four_pow d
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rwa [Real.log_pow, mul_comm] at this
  rw [h_loc_5979] at h2
  rw [field_height_constant, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl (add_le_add le_rfl finite_prime_condition_of_max_valuation_diff))) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end ArithmeticMatrix.SubexponentialWeightedAction
