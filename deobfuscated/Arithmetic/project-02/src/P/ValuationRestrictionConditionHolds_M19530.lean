import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120
import P.ExistsIntegralPolynomialRelation_M72761
import P.InvMulEqOneOfComponentsNeZero_M30377

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module Polynomial

namespace SimpleExtension

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem zero_of_power_kernel_condition
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ pair_subalgebra U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ pair_subalgebra U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have exists_mvpolynomial_of_bivariate : ∀ r : k[X], aeval x r ∈ pair_subalgebra U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := fst_eq_zero_of_snd_eq_zero hsep hs hs1 (exists_mvpolynomial_of_bivariate r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra height_pair_one
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := exists_integral_polynomial_relation (hfin x.2 hnc) height_pair_one
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ pair_subalgebra U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (exists_mvpolynomial_of_bivariate _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have coordinate_height_bound_one : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := fst_eq_zero_of_snd_eq_zero hsep hs hs1 hz hz2
  rw [coordinate_height_bound_one] at h
  exact hx1 ⟨c 0, hc0, h⟩

end SimpleExtension

open SimpleExtension in
theorem valuation_restriction_condition_holds_6 : dedekind_height_of_bounded_interpolation := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U blo_104 hdim
  by_contra eva_108
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => eva_108 ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have h_inj_9 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => blo_104.inj u hu (Or.inl h)
  have h_inj_109 : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => blo_104.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (h_inj_9 s hs h)
  have det_eq_weight_two_minor : s.2 ≠ 0 := fun h => hs0 (h_inj_109 s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra szp_100
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => szp_100 ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := exists_const_of_is_algebraic halg
      have h0 : u - c • s = 0 := h_inj_9 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.divisor_degree_1 k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ pair_subalgebra U hs :=
      mul_inv_pow_mem_of_mem_pow hs hs1 det_eq_weight_two_minor (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := zero_of_power_kernel_condition hfin hsep hs hs1 hx' hxt
      (mul_inv_pow_mem_of_mem_pow hs hs1 det_eq_weight_two_minor ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero det_eq_weight_two_minor))
  have h_loc_18833 : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_inj_9 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_loc_14970 : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_inj_109 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_loc_18111 : ((2 : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels = 4 * (g : ℤ) - 4 := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 k F X, blo_104.prime_matrix_condition_of_siegel_geometry.1]
    ring
  have h_le_3676 : ((2 : ℤ) • X'.K + 0).finrank_adjoin_le_card_of_galois_labels = 4 * (g : ℤ) - 4 := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 k F' X', blo_104.prime_matrix_condition_of_siegel_geometry.2]
    ring
  have h_le_3549 : U.map (LinearMap.fst k F F') ≤ galois_double_theta_translate k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (blo_104.le hu)).1
  have h_loc_10168 : U.map (LinearMap.snd k F F') ≤ galois_double_theta_translate k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (blo_104.le hu)).2
  have h_loc_2328 := hB k F _ _ h_le_3549 (by rw [h_loc_18111, h_loc_18833]; omega) (by rw [h_loc_18833]; omega)
  have h_loc_6534 := hB k F' _ _ h_loc_10168 (by rw [h_le_3676, h_loc_14970]; omega) (by rw [h_loc_14970]; omega)
  have hG : ∀ {p : F × F'}, p ∈ paired_subalgebra U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    fst_eq_zero_iff_snd_eq_zero_1 hiff hp
  have h_surj_7 : Function.Surjective ((AlgHom.fst k F F').comp (paired_subalgebra U).val) := by
    refine exists_lift_of_adjoin_eq_top _ _ ?_ h_loc_2328 ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, inv_mem_ratio_space hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (paired_subalgebra U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [h_inj_109 u' hu' h2]; rfl)
        exact ⟨_, div_mem_ratio_space hu hu' h h2, rfl⟩
  have h_surj_12 : Function.Surjective ((AlgHom.snd k F F').comp (paired_subalgebra U).val) := by
    refine exists_lift_of_adjoin_eq_top _ _ ?_ h_loc_6534 ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, inv_mem_ratio_space hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (paired_subalgebra U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [h_inj_9 u' hu' h1]; rfl)
        exact ⟨_, div_mem_ratio_space hu hu' h1 h, rfl⟩
  have h_inj_23 : Function.Injective ((AlgHom.fst k F F').comp (paired_subalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have finite_polynomial_criterion_2 : Function.Injective ((AlgHom.snd k F F').comp (paired_subalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact blo_104.exists_uniform_weight_relation.false
    ((AlgEquiv.ofBijective _ ⟨h_inj_23, h_surj_7⟩).symm.trans (AlgEquiv.ofBijective _ ⟨finite_polynomial_criterion_2, h_surj_12⟩))

end w_arith.IntermediateFieldIndependence_2.Pair
