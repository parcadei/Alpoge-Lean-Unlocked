import P.ExistsResidueSpecialization_M28273

namespace E291425
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ]
  [Field E] [Algebra k E] [IsCurveFunctionField k E] [Field L] [Algebra k L] [IsCurveFunctionField k L]

namespace IntegralSubfield

omit [IsAlgClosed k] in
theorem exists_integral_trace_denominator : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem derivation_eq_zero_of_transcendental {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := finite_dimensional_over_transcendental ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem coordinate_ne_zero_of_equations {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (derivation_eq_zero_of_transcendental D ht h))

omit [CharZero k] [IsCurveFunctionField k Φ] in
theorem transcendental_place_parameter (v : Place_1 k Φ) : Transcendental k v.eventually_norm_sub_fderiv_le_second_variable := transcendental_alg_equiv_iff.2 fun c h => by
  have := v.uniformizer_order
  rw [h, v.order_constant_eq_zero] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem exists_lipschitz_remainder {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : Place_1 k Φ)
    (n : ℤ), v.domain_vector_condition t 0 → v.domain_vector_condition (D t) n → (∀ ω ∈ W, v.domain_vector_condition (D ω) n) → ∀ u, v.domain_vector_condition u 0 → v.domain_vector_condition (D u) n := by
  classical
  have := finite_dimensional_over_transcendental ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n wed_100 h_loc_9617 hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.domain_vector_condition b 0 := fun b hb => (is_integral_iff_polynomial_expansion ht b).1 hb v wed_100
  have hmul : ∀ a b, v.domain_vector_condition a 0 → v.domain_vector_condition b 0 → v.domain_vector_condition (D a) n → v.domain_vector_condition (D b) n → v.domain_vector_condition (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have h_ne_zero_861 : ∀ a ∈ Algebra.adjoin k {t}, v.domain_vector_condition a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.domain_vector_condition (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.local_rank_bound_of_over n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (h_ne_zero_861 x h1) (h_ne_zero_861 y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.domain_vector_condition (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.local_rank_bound_of_over n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (h_ne_zero_861 _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.exists_integral_local_factor ht wed_100 hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.domain_vector_condition (D b) (0 + n)).fg_adjoin_and_is_transcendence_basis (hu.mul (hB ⟨r, hr⟩))
  · have h2 := Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis h hr1
    rw [sub_sub_cancel, v.domain_condition_iff_valuation_le one_ne_zero, v.neighborhood_condition_prod] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem power_mem_local_bound (v : Place_1 k Φ) (n : ℤ) : v.domain_vector_condition (v.eventually_norm_sub_fderiv_le_second_variable ^ n) n := by simpa using v.valuation_exponent_spec_1 (v.eventually_norm_sub_fderiv_le_second_variable ^ n)

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem split (v : Place_1 k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.eventually_norm_sub_fderiv_le_second_variable ^ (-1 : ℤ) * D v.eventually_norm_sub_fderiv_le_second_variable) + v.eventually_norm_sub_fderiv_le_second_variable ^ n * D (u * v.eventually_norm_sub_fderiv_le_second_variable ^ (-n)) := by
  have h0 := v.valuation_gap_ne_zero
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem exists_basic_open_in_neighborhood {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := exists_integral_trace_denominator (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (coordinate_ne_zero_of_equations hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem total_degree_aeval_le_of_affine_1 (t : Φ) (c : k) : finrank_adjoin_le_card_of_galois_labels k (t - algebraMap k Φ c) = finrank_adjoin_le_card_of_galois_labels k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem residue_constant_unique_2 {v : Place_1 k Φ} {t : Φ} {c c' : k} (h : v.domain_vector_condition (t - algebraMap k Φ c) 1)
    (h' : v.domain_vector_condition (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.fg_adjoin_and_is_transcendence_basis h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.constant_domain_iff_zero, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem regular_of_sub_constant_vanishes {v : Place_1 k Φ} {t : Φ} {c : k} (h : v.domain_vector_condition (t - algebraMap k Φ c) 1) : v.domain_vector_condition t 0 := by
  simpa using (h.mono zero_le_one).add (v.constant_regular_at_place c)

end IntegralSubfield
open IntegralSubfield

theorem laurent_deriv_ne_zero : aev_100 k Φ ≠ 0 := by
  rw [aev_100, dif_pos exists_integral_trace_denominator]
  exact exists_integral_trace_denominator.choose_spec

theorem derivation_eq_zero_iff_constant {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => coordinate_ne_zero_of_equations hD (transcendental_alg_equiv_iff.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem Place_1.derivative_valuation_lower_bound (v : Place_1 k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.domain_vector_condition u 0) : v.domain_vector_condition (D u) (v.exists_derivation_prescribed_orders D) := by
  obtain ⟨W, hW⟩ := exists_lipschitz_remainder (transcendental_place_parameter v)
  have h1 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 1 := by simpa using power_mem_local_bound v 1
  have hτ : v.domain_vector_condition (D v.eventually_norm_sub_fderiv_le_second_variable) (v.exists_derivation_prescribed_orders D) := v.valuation_exponent_spec_1 _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.exists_derivation_prescribed_orders D - v.valuation_pow_degree_le_of_total_degree_le (D ω)).toNat
  have h2 := hW D v (v.exists_derivation_prescribed_orders D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.valuation_exponent_spec_1 _).mono (by have : (v.exists_derivation_prescribed_orders D - v.valuation_pow_degree_le_of_total_degree_le (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.valuation_specialization_of_injective ha
    have h3 := hc.mul (power_mem_local_bound v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.constant_regular_at_place _).mul (h3.mul hτ)).mono (by omega)).add (((power_mem_local_bound v 1).mul (h2 _ h3)).mono (by omega))

theorem Place_1.derivative_order_bound (v : Place_1 k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.domain_vector_condition u n) :
    v.domain_vector_condition (D u) (n - 1 + v.exists_derivation_prescribed_orders D) := by
  rw [split v D u n]
  have hτ : v.domain_vector_condition (D v.eventually_norm_sub_fderiv_le_second_variable) (v.exists_derivation_prescribed_orders D) := v.valuation_exponent_spec_1 _
  exact (((v.constant_regular_at_place _).mul ((hu.mul (power_mem_local_bound v (-1))).mul hτ)).mono (by omega)).add
    (((power_mem_local_bound v n).mul (v.derivative_valuation_lower_bound D ((hu.mul (power_mem_local_bound v (-n))).mono (by omega)))).mono (by omega))

theorem Place_1.pole_order_interpolation_bound (v : Place_1 k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.valuation_pow_degree_le_of_total_degree_le u ≠ 0) :
    D u ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (D u) = v.valuation_pow_degree_le_of_total_degree_le u - 1 + v.exists_derivation_prescribed_orders D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.valuation_eq_exp_neg_order)
  have hτ := coordinate_ne_zero_of_equations hD (transcendental_place_parameter v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.valuation_gap_ne_zero
  have hn : algebraMap k Φ (v.valuation_pow_degree_le_of_total_degree_le u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.domain_vector_condition (D u) (v.valuation_pow_degree_le_of_total_degree_le u + v.exists_derivation_prescribed_orders D) := fun h => by
    have h3 := h.fg_adjoin_and_is_transcendence_basis ((power_mem_local_bound v (v.valuation_pow_degree_le_of_total_degree_le u)).mul
      (v.derivative_valuation_lower_bound D (((v.valuation_exponent_spec_1 u).mul (power_mem_local_bound v (-v.valuation_pow_degree_le_of_total_degree_le u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.valuation_pow_degree_le_of_total_degree_le u)) |>.symm, v.domain_condition_iff_valuation_le (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.valuation_exponent_mul hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.valuation_exponent_mul (mul_ne_zero hu0 h1) hτ, v.valuation_exponent_mul hu0 h1, v.order_constant_eq_zero,
      v.valuation_exponent_zpow_1, v.uniformizer_order, Place_1.exists_derivation_prescribed_orders] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.local_rank_bound_of_over _)
  have h4 := (v.domain_condition_iff_valuation_le h0).1 (v.derivative_order_bound D (v.valuation_exponent_spec_1 u))
  rw [v.domain_condition_iff_valuation_le h0] at h2
  exact ⟨h0, by omega⟩

theorem finite_derivation_support (D : Derivation k Φ Φ) : {v : Place_1 k Φ | v.exists_derivation_prescribed_orders D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, Place_1.exists_derivation_prescribed_orders]
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := exists_lipschitz_remainder ht
  refine (((finite_support_place_exponents (k := k) t).union (finite_support_place_exponents (D t))).union
    (W.finite_toSet.biUnion fun ω _ => finite_support_place_exponents (D ω))).subset fun v wed_100 => by_contra fun h => wed_100 ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.domain_vector_condition t 0 := h.1.1 ▸ v.valuation_exponent_spec_1 t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.valuation_exponent_spec_1 _) (fun ω hω => h.2 ω hω ▸ v.valuation_exponent_spec_1 _) v.eventually_norm_sub_fderiv_le_second_variable
    ((by simpa using power_mem_local_bound v 1 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 1).mono zero_le_one)
  have h2 := (v.domain_condition_iff_valuation_le (coordinate_ne_zero_of_equations hD ht)).1 (v.derivative_valuation_lower_bound D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.domain_condition_iff_valuation_le (coordinate_ne_zero_of_equations hD (transcendental_place_parameter v))).1 h1)

theorem eliminant_eq_of_fundamental_bounds {D : Derivation k Φ Φ} (hD : D ≠ 0) : exists_bounded_eliminant_of_invariant_family k Φ = ∑ᶠ v : Place_1 k Φ, v.exists_derivation_prescribed_orders D := by
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
  have h0 := coordinate_ne_zero_of_equations (laurent_deriv_ne_zero (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (coordinate_ne_zero_of_equations hD ht) h0
  have h1 : ∀ v : Place_1 k Φ, v.exists_derivation_prescribed_orders D = v.valuation_pow_degree_le_of_total_degree_le (D t / aev_100 k Φ t) + v.exists_derivation_prescribed_orders (aev_100 k Φ) := fun v => by
    have h2 : D v.eventually_norm_sub_fderiv_le_second_variable = D t / aev_100 k Φ t * aev_100 k Φ v.eventually_norm_sub_fderiv_le_second_variable := sub_eq_zero.1
      (derivation_eq_zero_of_transcendental (D - (D t / aev_100 k Φ t) • aev_100 k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.eventually_norm_sub_fderiv_le_second_variable)
    rw [Place_1.exists_derivation_prescribed_orders, h2, v.valuation_exponent_mul hg (coordinate_ne_zero_of_equations laurent_deriv_ne_zero (transcendental_place_parameter v)), Place_1.exists_derivation_prescribed_orders]
  rw [finsum_congr h1, finsum_add_distrib (finite_support_place_exponents _) (finite_derivation_support _), sum_place_orders_eq_zero, zero_add, exists_bounded_eliminant_of_invariant_family]

theorem sum_place_terms_sub_one_le (φ : E →ₐ[k] L) (S : Finset (Place_1 k L)) :
    ∑ w ∈ S, ((exists_common_coordinate_indexing φ w : ℤ) - 1) ≤ exi_111 φ * exists_bounded_eliminant_of_invariant_family k E - exists_bounded_eliminant_of_invariant_family k L := by
  classical
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
  obtain ⟨D, hD, h_loc_9617⟩ := exists_basic_open_in_neighborhood ht
  obtain ⟨D', hD', h_loc_21463⟩ := exists_basic_open_in_neighborhood (k := k) (t := φ t) (transcendental_alg_equiv_iff.2 fun c h =>
    transcendental_alg_equiv_iff.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (derivation_eq_zero_of_transcendental (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [h_loc_9617, h_loc_21463, map_one, sub_self]
  have key : ∀ w, (exists_common_coordinate_indexing φ w : ℤ) - 1 = exists_common_coordinate_indexing φ w * (exists_residue_specialization φ w).exists_derivation_prescribed_orders D - w.exists_derivation_prescribed_orders D' := fun w => by
    have h1 := subgroup_invariant_map_injective φ w (exists_residue_specialization φ w).eventually_norm_sub_fderiv_le_second_variable
    have h2 := place_index_pos φ w
    rw [Place_1.uniformizer_order, mul_one] at h1
    have h3 := (w.pole_order_interpolation_bound hD' (u := φ (exists_residue_specialization φ w).eventually_norm_sub_fderiv_le_second_variable) (by omega)).2
    rw [hcomm, subgroup_invariant_map_injective, h1] at h3
    rw [Place_1.exists_derivation_prescribed_orders, h3]
    ring
  obtain ⟨T, pol_110, polynomial_relation_iff⟩ : ∃ T : Finset (Place_1 k E), (∀ v : Place_1 k E, v.exists_derivation_prescribed_orders D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.exists_derivation_prescribed_orders D' ≠ 0 → exists_residue_specialization φ w ∈ T :=
    ⟨(finite_derivation_support D).toFinset ∪ (S ∪ (finite_derivation_support D').toFinset).image (exists_residue_specialization φ),
      fun v wed_100 => Finset.mem_union_left _ ((finite_derivation_support D).mem_toFinset.2 wed_100), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (finite_derivation_support D').mem_toFinset.2)))⟩
  have hmem : ∀ w, exists_residue_specialization φ w ∈ T → w ∈ T.biUnion (exists_nearby_value_with_bounded_finset φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, mem_glued_image_iff.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (exists_nearby_value_with_bounded_finset φ)) (fun w hw => hmem w (polynomial_relation_iff w (.inl hw)))
    fun w _ _ => by have := place_index_pos φ w; omega).trans (le_of_eq ?_)
  rw [eliminant_eq_of_fundamental_bounds hD, eliminant_eq_of_fundamental_bounds hD', finsum_eq_sum_of_support_subset _ (s := T) pol_110,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (exists_nearby_value_with_bounded_finset φ)) fun w hw => hmem w (polynomial_relation_iff w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((mem_glued_image_iff.1 h1).symm.trans (mem_glued_image_iff.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_reindex_successor φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_glued_image_iff.1 hw]

theorem exists_ramification_set : ∃ (t : Φ) (C : Finset k) (S : Finset (Place_1 k Φ)), Transcendental k t ∧
    (∀ v : Place_1 k Φ, ∀ c ∈ C, v.domain_vector_condition (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      exists_bounded_eliminant_of_invariant_family k Φ = S.card - ((C.card : ℤ) - 2) * finrank_adjoin_le_card_of_galois_labels k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : Place_1 k Φ → k, ∀ v : Place_1 k Φ, v.domain_vector_condition t 0 → v.domain_vector_condition (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : Place_1 k Φ) (wed_100 : v.domain_vector_condition t 0) => v.valuation_specialization_of_injective wed_100
    exact ⟨r, hr⟩
  have h_loc_11950 : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : Place_1 k Φ) (c : k),
      v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k Φ c) ≠ 0 → v.exists_derivation_prescribed_orders D = 1 - v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.pole_order_interpolation_bound hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.neighborhood_condition_prod] at this
    omega
  obtain ⟨t, ht, h_loc_23654⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : Place_1 k Φ, -1 ≤ v.valuation_pow_degree_le_of_total_degree_le t := by
    obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, h_loc_9617⟩ := exists_basic_open_in_neighborhood ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((finite_derivation_support D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, transcendental_alg_equiv_iff.2 fun a h => transcendental_alg_equiv_iff.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.valuation_exponent_inv_3]
      by_contra h
      have h1 : v.domain_vector_condition (t - algebraMap k Φ c) 1 := (v.valuation_exponent_spec_1 _).mono (by omega)
      have h2 := h_loc_11950 hD h_loc_9617 v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (finite_derivation_support D).mem_toFinset.2 (show v.exists_derivation_prescribed_orders D ≠ 0 by omega),
        residue_constant_unique_2 (hr v (regular_of_sub_constant_vanishes h1)) h1⟩)
  obtain ⟨D, hD, h_loc_9617⟩ := exists_basic_open_in_neighborhood ht
  obtain ⟨r, hr⟩ := hres t
  have eva_108 : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_alg_equiv_iff.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : Place_1 k Φ, v.exists_derivation_prescribed_orders D ≠ 0 → r v ∈ C :=
    ⟨(finite_derivation_support D).toFinset.image r, fun v wed_100 => Finset.mem_image_of_mem _ ((finite_derivation_support D).mem_toFinset.2 wed_100)⟩
  have hfin : {v : Place_1 k Φ | ∃ c ∈ C, v.domain_vector_condition (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => finite_support_place_exponents (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.domain_condition_iff_valuation_le (eva_108 c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place_1 k Φ), ∀ v : Place_1 k Φ, v ∈ S ↔ ∃ c ∈ C, v.domain_vector_condition (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : Place_1 k Φ) c, ¬ v.domain_vector_condition (t - algebraMap k Φ c) 1 → max (v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.domain_condition_iff_valuation_le (eva_108 c)] at h
    omega
  have exc_101 : t ≠ 0 := by simpa using eva_108 0
  have key : ∀ v : Place_1 k Φ, v.exists_derivation_prescribed_orders D = 2 * max (-v.valuation_pow_degree_le_of_total_degree_le t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases wed_100 : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 wed_100
      have h1 := (v.domain_condition_iff_valuation_le (eva_108 c)).1 h
      have h2 := (v.domain_condition_iff_valuation_le exc_101).1 (regular_of_sub_constant_vanishes h)
      rw [if_pos wed_100, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (residue_constant_unique_2 h' h),
        h_loc_11950 hD h_loc_9617 v c (by omega)]
      omega
    · rw [if_neg wed_100, Finset.sum_eq_zero fun c hc => hmax v c fun h => wed_100 ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.domain_vector_condition t 0
      · have h1 := (v.domain_condition_iff_valuation_le exc_101).1 h0
        have h2 : v.exists_derivation_prescribed_orders D = 0 := by_contra fun h => wed_100 ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := h_loc_11950 hD h_loc_9617 v 0
        have h2 := h_loc_23654 v
        rw [v.domain_condition_iff_valuation_le exc_101] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, pol_110, polynomial_relation_iff, combined_bound_eq⟩ : ∃ T : Finset (Place_1 k Φ), S ⊆ T ∧ (∀ v : Place_1 k Φ, v.exists_derivation_prescribed_orders D ≠ 0 → v ∈ T) ∧
      ∀ v : Place_1 k Φ, v.valuation_pow_degree_le_of_total_degree_le t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((finite_derivation_support D).toFinset ∪ (finite_support_place_exponents t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((finite_derivation_support D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((finite_support_place_exponents t).mem_toFinset.2 h))⟩
  have e1 := pole_degree_formula (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v wed_100 => combined_bound_eq v fun h => wed_100 (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k Φ c)) 0 = finrank_adjoin_le_card_of_galois_labels k t := fun c hc => by
    rw [← total_degree_aeval_le_of_affine_1 t c, ← sum_positive_orders_eq_degree, finsum_eq_sum_of_support_subset _ (s := T) fun v wed_100 =>
      pol_110 ((hS v).2 ⟨c, hc, by_contra fun h => wed_100 (hmax v c h)⟩)]
  rw [eliminant_eq_of_fundamental_bounds hD, finsum_eq_sum_of_support_subset _ (s := T) polynomial_relation_iff, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 pol_110]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end E291425
