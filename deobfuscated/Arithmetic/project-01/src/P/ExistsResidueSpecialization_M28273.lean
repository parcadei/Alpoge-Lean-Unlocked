import P.EqOfLeOfCoatom_M56212

namespace E291425
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ]
  [Field E] [Algebra k E] [IsCurveFunctionField k E] [Field L] [Algebra k L] [IsCurveFunctionField k L] [Field M] [Algebra k M] [IsCurveFunctionField k M]

theorem finite_range_of_map_mem_finset (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
  have := finite_dimensional_over_transcendental (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem exists_subquotient_order_hom (φ : E →ₐ[k] L) (w : Place_1 k L) :
    ∃ p : Place_1 k E × ℕ, 0 < p.2 ∧ ∀ u, w.valuation_pow_degree_le_of_total_degree_le (φ u) = p.2 * p.1.valuation_pow_degree_le_of_total_degree_le u := by
  obtain ⟨v, wed_100⟩ := coprime_curve_degree_criterion (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.domain_zero_iff_valuation_le_one.1 (φ.commutes c ▸ w.constant_regular_at_place c : w.domain_vector_condition (φ (algebraMap k E c)) 0)) fun h0 => by
      have := finite_range_of_map_mem_finset φ
      simpa using (w.domain_condition_iff_valuation_le (inv_ne_zero w.valuation_gap_ne_zero)).1 (w.domain_zero_iff_valuation_le_one.2 (mem_valuation_subring_of_integral
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.domain_vector_condition (φ u) 0 ↔ v.domain_vector_condition u 0 := fun u => w.domain_zero_iff_valuation_le_one.trans (wed_100 u)
  have h2 := (h1 v.eventually_norm_sub_fderiv_le_second_variable⁻¹).not.2 (by simp [v.order_condition_iff_div_uniformizer, v.valuation_gap_ne_zero])
  rw [w.order_condition_iff_div_uniformizer, not_or, map_inv₀, w.valuation_exponent_inv_3] at h2
  refine ⟨(v, (w.valuation_pow_degree_le_of_total_degree_le (φ v.eventually_norm_sub_fderiv_le_second_variable)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.valuation_exponent_comp (φ : E →+* L) w (fun u => (h1 u).2) u


def exists_residue_specialization (φ : E →ₐ[k] L) (w : Place_1 k L) : Place_1 k E := (exists_subquotient_order_hom φ w).choose.1
def exists_common_coordinate_indexing (φ : E →ₐ[k] L) (w : Place_1 k L) : ℕ := (exists_subquotient_order_hom φ w).choose.2

theorem place_index_pos (φ : E →ₐ[k] L) (w : Place_1 k L) : 0 < exists_common_coordinate_indexing φ w := (exists_subquotient_order_hom φ w).choose_spec.1
theorem subgroup_invariant_map_injective (φ : E →ₐ[k] L) (w : Place_1 k L) (u : E) : w.valuation_pow_degree_le_of_total_degree_le (φ u) = exists_common_coordinate_indexing φ w * (exists_residue_specialization φ w).valuation_pow_degree_le_of_total_degree_le u :=
  (exists_subquotient_order_hom φ w).choose_spec.2 u

theorem residue_specialization_condition_iff (φ : E →ₐ[k] L) (w : Place_1 k L) (u : E) (n : ℤ) :
    w.domain_vector_condition (φ u) (exists_common_coordinate_indexing φ w * n) ↔ (exists_residue_specialization φ w).domain_vector_condition u n := by
  rw [Place_1.order_condition_iff_div_uniformizer, Place_1.order_condition_iff_div_uniformizer, subgroup_invariant_map_injective, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast place_index_pos φ w)]

theorem domain_vector_specialization (φ : E →ₐ[k] L) (w : Place_1 k L) (u : E) : w.domain_vector_condition (φ u) 1 ↔ (exists_residue_specialization φ w).domain_vector_condition u 1 := by
  rw [Place_1.order_condition_iff_div_uniformizer, Place_1.order_condition_iff_div_uniformizer, subgroup_invariant_map_injective, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast place_index_pos φ w))

theorem domain_condition_specialization_iff (φ : E →ₐ[k] L) (w : Place_1 k L) (u : E) : w.domain_vector_condition (φ u) 0 ↔ (exists_residue_specialization φ w).domain_vector_condition u 0 := by
  simpa using residue_specialization_condition_iff φ w u 0
theorem ramification_index_comp (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : Place_1 k M) : exists_residue_specialization (ψ.comp φ) w = exists_residue_specialization φ (exists_residue_specialization ψ w) := Place_1.eq_of_le_of_coatom fun u hu =>
  (domain_condition_specialization_iff φ _ u).1 ((domain_condition_specialization_iff ψ w _).1 ((domain_condition_specialization_iff (ψ.comp φ) w u).2 hu))

theorem finite_dimensional_field_range (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := finite_range_of_map_mem_finset φ

theorem embedding_rank_pos (φ : E →ₐ[k] L) : 0 < exi_111 φ := by
  have := finite_range_of_map_mem_finset φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem exists_finite_places_above (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (Place_1 k L),
      (∀ w, w ∈ T ↔ exists_residue_specialization φ w = place_of_height_one_prime h p) ∧ ∑ w ∈ T, exists_common_coordinate_indexing φ w = exi_111 φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = exi_111 φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ embedding_rank_pos φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (place_of_height_one_prime h' P).domain_vector_condition (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (Place_1.order_sub_const_iff _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, exists_residue_specialization φ (place_of_height_one_prime h' (f P)) = place_of_height_one_prime h p ∧ exists_common_coordinate_indexing φ (place_of_height_one_prime h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (place_of_height_one_prime h' (f P)).valuation_pow_degree_le_of_total_degree_le (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (place_of_height_one_prime h p).valuation_pow_degree_le_of_total_degree_le u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : exists_residue_specialization φ (place_of_height_one_prime h' (f P)) = place_of_height_one_prime h p := (Place_1.eq_of_le_of_coatom fun u hu =>
      (domain_condition_specialization_iff φ _ u).1 ((Place_1.order_condition_iff_div_uniformizer _).2 (((Place_1.order_condition_iff_div_uniformizer _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (place_of_height_one_prime h' (f P)).valuation_specialization_of_injective
        ((Place_1.domain_zero_iff_valuation_le_one _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (subgroup_invariant_map_injective φ _ _).symm.trans (h1 (place_of_height_one_prime h p).eventually_norm_sub_fderiv_le_second_variable)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => place_of_height_one_prime h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.exists_prime_of_integral_place h' fun b => w.domain_zero_iff_valuation_le_one.2 (mem_valuation_subring_of_integral w.val.valuationSubring
      (fun r : R => w.domain_zero_iff_valuation_le_one.1 ((domain_condition_specialization_iff φ w (algebraMap R E r)).2
        (hw ▸ (Place_1.domain_zero_iff_valuation_le_one _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((domain_vector_specialization φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, Place_1.order_sub_const_iff]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show place_of_height_one_prime h' (f P) = place_of_height_one_prime h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [IsCurveFunctionField k Φ] in
theorem Place_1.transcendental_of_valuation_ne_zero (v : Place_1 k Φ) {u : Φ} (h : v.valuation_pow_degree_le_of_total_degree_le u ≠ 0) : Transcendental k u :=
  transcendental_alg_equiv_iff.2 fun c e => h (by simp [e])

theorem exists_eventual_measure_bound (φ : E →ₐ[k] L) (v : Place_1 k E) : ∃ T : Finset (Place_1 k L),
    (∀ w, w ∈ T ↔ exists_residue_specialization φ w = v) ∧ ∑ w ∈ T, exists_common_coordinate_indexing φ w = exi_111 φ := by
  obtain ⟨_, _, -⟩ := integral_closure_finite_of_transcendental (v.transcendental_of_valuation_ne_zero (u := v.eventually_norm_sub_fderiv_le_second_variable) (by simp))
  obtain ⟨p, hp⟩ := v.exists_prime_of_integral_place (algebra_map_mem_of_abs_le_one v.eventually_norm_sub_fderiv_le_second_variable) fun b =>
    v.domain_vector_condition_of_is_integral_adjoin (v.order_condition_iff_div_uniformizer.2 (by simp)) b.2
  simpa only [← hp] using exists_finite_places_above φ (algebra_map_mem_of_abs_le_one v.eventually_norm_sub_fderiv_le_second_variable) p

theorem finite_specialized_zero_set_1 (φ : E →ₐ[k] L) (v : Place_1 k E) : {w | exists_residue_specialization φ w = v}.Finite := let ⟨T, h, _⟩ := exists_eventual_measure_bound φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def exists_nearby_value_with_bounded_finset (φ : E →ₐ[k] L) (v : Place_1 k E) : Finset (Place_1 k L) := (finite_specialized_zero_set_1 φ v).toFinset
@[simp] theorem mem_glued_image_iff {φ : E →ₐ[k] L} {v : Place_1 k E} {w : Place_1 k L} : w ∈ exists_nearby_value_with_bounded_finset φ v ↔ exists_residue_specialization φ w = v := by
  simp [exists_nearby_value_with_bounded_finset]

theorem sum_reindex_successor (φ : E →ₐ[k] L) (v : Place_1 k E) : ∑ w ∈ exists_nearby_value_with_bounded_finset φ v, exists_common_coordinate_indexing φ w = exi_111 φ := by
  obtain ⟨T, h, h'⟩ := exists_eventual_measure_bound φ v
  rwa [show exists_nearby_value_with_bounded_finset φ v = T from Finset.ext fun w => mem_glued_image_iff.trans (h w).symm]

theorem residue_specialization_surjective_1 (φ : E →ₐ[k] L) : Function.Surjective (exists_residue_specialization φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_reindex_successor φ v).trans_ne (embedding_rank_pos φ).ne')
  ⟨w, mem_glued_image_iff.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem curve_function_field_of_generator {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : IsCurveFunctionField k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem exists_finset_covering_complex_roots (u : Φ) : ∃ T : Finset (Place_1 k Φ),
    (∀ v, v ∈ T ↔ 0 < v.valuation_pow_degree_le_of_total_degree_le u) ∧ ∑ v ∈ T, v.valuation_pow_degree_le_of_total_degree_le u = finrank_adjoin_le_card_of_galois_labels k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.transcendental_of_valuation_ne_zero h.ne' hu, ?_⟩
    rw [finrank_adjoin_le_card_of_galois_labels, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : IsCurveFunctionField k k⟮u⟯ := curve_function_field_of_generator (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := is_principal_ideal_ring_adjoin_singleton (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := exists_finite_places_above k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.valuation_pow_degree_le_of_total_degree_le u = exists_common_coordinate_indexing k⟮u⟯.val v := fun v wed_100 => by
    refine (subgroup_invariant_map_injective k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 wed_100, Place_1.valuation_pow_degree_le_of_total_degree_le, show (place_of_height_one_prime h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun wed_100 => h3 v wed_100 ▸ Nat.cast_pos.2 (place_index_pos _ v), fun wed_100 => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, exi_111, fieldRange_val, finrank_adjoin_le_card_of_galois_labels]⟩
  obtain ⟨P, hP⟩ := (exists_residue_specialization k⟮u⟯.val v).exists_prime_of_integral_place h fun b => (domain_condition_specialization_iff _ v _).1
    (v.domain_vector_condition_of_is_integral_adjoin (v.order_condition_iff_div_uniformizer.2 (Or.inr wed_100.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (domain_vector_specialization k⟮u⟯.val v (algebraMap _ _ x)).1 (v.order_condition_iff_div_uniformizer.2 (Or.inr wed_100))
  rw [hP, Place_1.order_sub_const_iff] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem finite_support_place_exponents (u : Φ) : {v : Place_1 k Φ | v.valuation_pow_degree_le_of_total_degree_le u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := exists_finset_covering_complex_roots (k := k) u
  obtain ⟨T', h', -⟩ := exists_finset_covering_complex_roots (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v wed_100 => ?_
  simpa [h, h'] using (lt_or_gt_of_ne wed_100).symm

theorem sum_positive_orders_eq_degree (u : Φ) : ∑ᶠ v : Place_1 k Φ, max (v.valuation_pow_degree_le_of_total_degree_le u) 0 = finrank_adjoin_le_card_of_galois_labels k u := by
  obtain ⟨T, h, h'⟩ := exists_finset_covering_complex_roots (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v wed_100 => (h v).2 (by simpa using wed_100), ← h']
  exact Finset.sum_congr rfl fun v wed_100 => max_eq_left ((h v).1 wed_100).le

theorem pole_degree_formula (u : Φ) : ∑ᶠ v : Place_1 k Φ, max (-v.valuation_pow_degree_le_of_total_degree_le u) 0 = finrank_adjoin_le_card_of_galois_labels k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := sum_positive_orders_eq_degree (k := k) u⁻¹
  rw [finrank_adjoin_le_card_of_galois_labels, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [Place_1.valuation_exponent_inv_3, finrank_adjoin_le_card_of_galois_labels] using h1

theorem finite_support_positive_valuation (u : Φ) : Function.HasFiniteSupport fun v : Place_1 k Φ => max (v.valuation_pow_degree_le_of_total_degree_le u) 0 :=
  (finite_support_place_exponents u).subset fun v wed_100 h => wed_100 (by simp [h])
theorem finite_support_negative_valuation_part (u : Φ) : Function.HasFiniteSupport fun v : Place_1 k Φ => max (-v.valuation_pow_degree_le_of_total_degree_le u) 0 :=
  (finite_support_place_exponents u).subset fun v wed_100 h => wed_100 (by simp [h])
theorem sum_place_orders_eq_zero (u : Φ) : ∑ᶠ v : Place_1 k Φ, v.valuation_pow_degree_le_of_total_degree_le u = 0 := by
  rw [← sub_self (finrank_adjoin_le_card_of_galois_labels k u : ℤ)]
  nth_rw 1 [← sum_positive_orders_eq_degree]
  rw [← pole_degree_formula, ← finsum_sub_distrib (finite_support_positive_valuation u) (finite_support_negative_valuation_part u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem Place_1.domain_vector_at_coordinate (v : Place_1 k Φ) (y : ι → Φ) (i : ι) : v.domain_vector_condition (y i) (v.valuation_pair_one_supported y) := by
  rw [Place_1.domain_vector_condition, Place_1.valuation_pair_one_supported, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem Place_1.exists_coordinate_attaining_valuation_1 (v : Place_1 k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (y i) = v.valuation_pair_one_supported y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [Place_1.valuation_pair_one_supported, hi, Place_1.valuation_pow_degree_le_of_total_degree_le]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem Place_1.valuation_pair_smul (v : Place_1 k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.valuation_pair_one_supported (c • y) = v.valuation_pow_degree_le_of_total_degree_le c + v.valuation_pair_one_supported y := by
  obtain ⟨i, h1, h2⟩ := v.exists_coordinate_attaining_valuation_1 hy
  obtain ⟨j, h3, h4⟩ := v.exists_coordinate_attaining_valuation_1 (smul_ne_zero hc hy)
  have h5 := (v.domain_condition_iff_valuation_le (mul_ne_zero hc h1)).1 (v.domain_vector_at_coordinate (c • y) i)
  have abv_100 := (v.domain_condition_iff_valuation_le h3).1 ((v.valuation_exponent_spec_1 c).mul (v.domain_vector_at_coordinate y j))
  rw [v.valuation_exponent_mul hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem valuation_pair_zero (v : Place_1 k Φ) : v.valuation_pair_one_supported (0 : ι → Φ) = 0 := by
  rw [Place_1.valuation_pair_one_supported, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem finite_support_valuation_pairing (y : ι → Φ) : {v : Place_1 k Φ | v.valuation_pair_one_supported y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, valuation_pair_zero]
  exact (Set.finite_iUnion fun i => finite_support_place_exponents (y i)).subset fun v wed_100 =>
    let ⟨i, _, h⟩ := v.exists_coordinate_attaining_valuation_1 hy; Set.mem_iUnion.2 ⟨i, h.trans_ne wed_100⟩

theorem finite_support_valuation_difference (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : Place_1 k Φ => v.valuation_pow_degree_le_of_total_degree_le c - v.valuation_pair_one_supported y :=
  ((finite_support_place_exponents c).union (finite_support_valuation_pairing y)).subset (Function.support_sub _ _)
theorem height_eq_sum_place_differences (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : Place_1 k Φ, (v.valuation_pow_degree_le_of_total_degree_le c - v.valuation_pair_one_supported y) := by
  rw [finsum_sub_distrib (finite_support_place_exponents c) (finite_support_valuation_pairing y), sum_place_orders_eq_zero, ht, finsum_neg_distrib, zero_sub]
theorem height_smul_of_ne_zero (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [height_eq_sum_place_differences _ c, ht]
  exact finsum_congr fun v => by rw [v.valuation_pair_smul hy hc]; ring

theorem ht_nonneg_of_number_field (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, valuation_pair_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact height_eq_sum_place_differences (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.domain_condition_iff_valuation_le hi).1 (v.domain_vector_at_coordinate y i))

theorem finite_support_weighted_pullback (φ : E →ₐ[k] L) {f : Place_1 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => exists_common_coordinate_indexing φ w * f (exists_residue_specialization φ w) :=
  (Set.Finite.preimage' hf fun v _ => finite_specialized_zero_set_1 φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem weighted_finsum_over_places (φ : E →ₐ[k] L) {f : Place_1 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, exists_common_coordinate_indexing φ w * f (exists_residue_specialization φ w) = exi_111 φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (exists_nearby_value_with_bounded_finset φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), mem_glued_image_iff.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((mem_glued_image_iff.1 h1).symm.trans (mem_glued_image_iff.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_reindex_successor φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_glued_image_iff.1 hw]
theorem adjoin_rank_le_height {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : Place_1 k Φ, v.valuation_pow_degree_le_of_total_degree_le u < 0 → v.valuation_pair_one_supported y ≤ v.valuation_pow_degree_le_of_total_degree_le (y j) + v.valuation_pow_degree_le_of_total_degree_le u) :
    (finrank_adjoin_le_card_of_galois_labels k u : ℤ) ≤ ht k y := by
  rw [← pole_degree_formula]
  by_cases hu : u = 0
  · simpa [hu] using ht_nonneg_of_number_field y
  rw [height_eq_sum_place_differences _ (y j)]
  refine finsum_le_finsum (finite_support_negative_valuation_part u) (finite_support_valuation_difference _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.domain_condition_iff_valuation_le (h hu).1).1 (v.domain_vector_at_coordinate y j)
  simp only
  omega
theorem height_map_2 (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = exi_111 φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, valuation_pair_zero]
  rw [ht, ht, ← weighted_finsum_over_places φ ((finite_support_valuation_pairing y).subset fun v wed_100 => neg_ne_zero.1 wed_100)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (exists_residue_specialization φ w).exists_coordinate_attaining_valuation_1 hy
  obtain ⟨j, h3, h4⟩ := w.exists_coordinate_attaining_valuation_1 (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.domain_condition_iff_valuation_le ((map_ne_zero φ).2 h1)).1 (w.domain_vector_at_coordinate (fun i => φ (y i)) i)
  have abv_100 := (w.domain_condition_iff_valuation_le h3).1 ((residue_specialization_condition_iff φ w _ _).2 ((exists_residue_specialization φ w).domain_vector_at_coordinate y j))
  rw [subgroup_invariant_map_injective, h2] at h5
  linarith

theorem coordinate_ratio_le_height (y : ι → Φ) (i j : ι) : (finrank_adjoin_le_card_of_galois_labels k (y i / y j) : ℤ) ≤ ht k y := adjoin_rank_le_height fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.ord_div hi hj] using (v.domain_condition_iff_valuation_le hi).1 (v.domain_vector_at_coordinate y i)⟩

theorem height_le_sum_ratio_degrees (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (finrank_adjoin_le_card_of_galois_labels k (y i / y j) : ℤ) := by
  simp only [← pole_degree_formula]
  rw [height_eq_sum_place_differences _ (y j), sum_finsum_comm _ _ fun i _ => finite_support_negative_valuation_part (y i / y j)]
  refine finsum_le_finsum (finite_support_valuation_difference _ _) ((Set.finite_iUnion fun i => finite_support_negative_valuation_part (y i / y j)).subset
    fun v wed_100 => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.exists_coordinate_attaining_valuation_1 (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.valuation_pow_degree_le_of_total_degree_le (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.ord_div h1 hj, h2]

theorem adjoin_degree_le_height {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (finrank_adjoin_le_card_of_galois_labels k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine adjoin_rank_le_height fun hu => ⟨a0, fun v wed_100 => ?_⟩
  have h1 : v.domain_vector_condition (a j * u ^ (j : ℕ)) (v.valuation_pair_one_supported a + ((j : ℕ) - 1) * v.valuation_pow_degree_le_of_total_degree_le u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (Place_1.domain_vector_condition.pol_100 fun i hi => ?_).exi_106
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.domain_vector_at_coordinate a i).mul ((v.valuation_exponent_spec_1 u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) wed_100.le))
  rw [v.domain_condition_iff_valuation_le (mul_ne_zero a0 (pow_ne_zero _ hu)), v.valuation_exponent_mul a0 (pow_ne_zero _ hu), v.valuation_exponent_pow] at h1
  linarith

theorem linear_combination_attains_height (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : Place_1 k Φ, v.valuation_pair_one_supported y = min (v.valuation_pow_degree_le_of_total_degree_le (∑ i, c i • y i)) 0) ∧ (finrank_adjoin_le_card_of_galois_labels k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (finite_support_valuation_pairing (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : Place_1 k Φ | v.valuation_pair_one_supported y ≠ 0} => (⟨⟨⟨{u | v.1.domain_vector_condition u (v.1.valuation_pair_one_supported y + 1)}, Place_1.domain_vector_condition.add⟩,
      v.1.local_rank_bound_of_over _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.exists_coordinate_attaining_valuation_1 (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.domain_vector_condition (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.domain_condition_iff_valuation_le h1] at h3
      omega
  have key : ∀ v : Place_1 k Φ, v.valuation_pair_one_supported y = min (v.valuation_pow_degree_le_of_total_degree_le (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.order_condition_iff_div_uniformizer.1 (Place_1.domain_vector_condition.pol_100 (s := Finset.univ) fun i _ => (v.domain_vector_at_coordinate y i).smul (c i))
    have h2 : v.valuation_pair_one_supported y ≤ 0 := by simpa [hb, v.order_condition_iff_div_uniformizer] using v.domain_vector_at_coordinate y b
    by_cases h : v.valuation_pair_one_supported y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.domain_vector_condition (∑ i, c i • y i) (v.valuation_pair_one_supported y + 1) := hc ⟨v, h⟩
      rw [v.order_condition_iff_div_uniformizer, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (pole_degree_formula _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end E291425
