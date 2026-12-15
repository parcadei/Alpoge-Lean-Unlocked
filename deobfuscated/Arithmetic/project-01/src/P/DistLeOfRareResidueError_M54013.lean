import P.ExistsLipschitzRemainder_M43994
import P.PolynomialExpressionBoundMapOfMonomial_M87713
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ]
  [Field E] [Algebra k E] [IsCurveFunctionField k E] [Field L] [Algebra k L] [IsCurveFunctionField k L]

theorem exists_linear_place_separator [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : Place_1 k L) (w : L), w ≠ 0 → v.valuation_pow_degree_le_of_total_degree_le w = 0 →
    (∀ v', v' ≠ v → exists_residue_specialization (IsScalarTower.toAlgHom k E L) v' = exists_residue_specialization (IsScalarTower.toAlgHom k E L) v → v'.domain_vector_condition w 1) →
      T w ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = exi_111 (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ embedding_rank_pos _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : IsCurveFunctionField k M := by
    obtain ⟨t, h1, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
    have := (ess_finite_type_and_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finite_dimensional_of_trdeg_le_one ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact ess_finite_type_and_trdeg_le_one.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w wei_121 h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.valuation_specialization_of_injective ((domain_iff_le_exponent v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.domain_condition_iff_valuation_le wei_121] at hc
    omega
  obtain ⟨W, rfl⟩ := residue_specialization_surjective_1 (ψ 1) v
  have h1 := Place_1.domain_vector_condition.pol_100 (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if exists_residue_specialization (ψ σ) W = exists_residue_specialization (ψ 1) W then c else 0))) fun σ _ => (domain_vector_specialization _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← ramification_index_comp, ← ramification_index_comp, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, domain_vector_specialization, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => exists_residue_specialization (ψ σ) W = exists_residue_specialization (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ Place_1.valuation_pow_degree_le_of_total_degree_le _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (exists_residue_specialization (ψ 1) W).domain_vector_condition (algebraMap E L t) 1 := fun e => 
    h3 ((exists_residue_specialization (ψ 1) W).constant_domain_iff_zero.1 (by simpa only [sub_sub_cancel] using e.fg_adjoin_and_is_transcendence_basis h1))
  have h5 := (domain_iff_le_exponent _ le_rfl).1 (IntegralSubfield.regular_of_sub_constant_vanishes h1)
  rw [Place_1.order_condition_iff_div_uniformizer, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : Place_1 k Φ} {a b x : Φ}
theorem dist_le_of_rare_residue_error (hb : b ≠ 0) (h : O.domain_vector_condition a (O.valuation_pow_degree_le_of_total_degree_le b)) : ∃ c : k, O.domain_vector_condition (a - c • b) (O.valuation_pow_degree_le_of_total_degree_le b + 1) := by
  obtain ⟨α, hα⟩ := O.valuation_specialization_of_injective (u := a * b⁻¹) (by simpa using h.mul (O.valuation_exponent_spec_1 b⁻¹))
  have h2 := hα.mul (O.valuation_exponent_spec_1 b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem EquivariantDomainMap.le (h : EquivariantDomainMap O a) : O.valuation_pow_degree_le_of_total_degree_le a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem EquivariantDomainMap.mul (h : EquivariantDomainMap O a) (h' : EquivariantDomainMap O b) : EquivariantDomainMap O (a * b) := fun v wed_100 => (h v wed_100).mul (h' v wed_100)
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem EquivariantDomainMap.pow (h : EquivariantDomainMap O a) (n : ℕ) : EquivariantDomainMap O (a ^ n) := fun v wed_100 => by simpa using (h v wed_100).pow n
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem MinimalPole.fg_adjoin_and_is_transcendence_basis (h : MinimalPole O x) (c : k) : MinimalPole O (x - algebraMap k Φ c) ∧ O.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k Φ c) = O.valuation_pow_degree_le_of_total_degree_le x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.vanishing_of_homogeneous_saturation one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem MinimalPole.clear (h : MinimalPole O x) (u : Φ) : ∃ p, p ≠ 0 ∧ EquivariantDomainMap O p ∧ EquivariantDomainMap O (p * u) ∧ O.valuation_pow_degree_le_of_total_degree_le x ∣ O.valuation_pow_degree_le_of_total_degree_le p := by
  classical
  choose! c hc using fun v (wed_100 : v ≠ O) => v.valuation_specialization_of_injective (h.reg v wed_100)
  have com_109 := fun v => pow_ne_zero (-v.valuation_pow_degree_le_of_total_degree_le u).toNat (h.fg_adjoin_and_is_transcendence_basis (c v)).2.2
  have shifted_commutator_sandwich_eq_zero : ∀ (s : Finset (Place_1 k Φ)), EquivariantDomainMap O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.valuation_pow_degree_le_of_total_degree_le u).toNat) := fun s v wed_100 => by
    simpa using Place_1.domain_vector_condition.witt_filtration_finset_prod (s := s) (n := fun _ => 0) fun w _ => (h.fg_adjoin_and_is_transcendence_basis (c w)).1.reg.pow _ v wed_100
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => com_109 v, shifted_commutator_sandwich_eq_zero (finite_support_place_exponents u).toFinset, fun v wed_100 => ?_, ?_⟩
  · by_cases e : v.valuation_pow_degree_le_of_total_degree_le u = 0
    · exact (shifted_commutator_sandwich_eq_zero _ v wed_100).mul ((domain_iff_le_exponent v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((finite_support_place_exponents u).mem_toFinset.2 e)]
    exact ((((hc v wed_100).pow _).mul (shifted_commutator_sandwich_eq_zero _ v wed_100)).mul (v.valuation_exponent_spec_1 u)).mono (by omega)
  · rw [O.submodule_exponent_prod _ _ fun v _ => com_109 v]
    exact Finset.dvd_sum fun v _ => by rw [O.valuation_exponent_pow, (h.fg_adjoin_and_is_transcendence_basis _).2.1]; exact dvd_mul_left _ _
theorem MinimalPole.exists_valuation_extension_adjoin (h : MinimalPole O x) {v : Place_1 k Φ} (wed_100 : v ≠ O) {u : Φ} (hu : v.domain_vector_condition u 0) :
    ∃ s, s ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le s = 0 ∧ EquivariantDomainMap O s ∧ EquivariantDomainMap O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.exists_integral_local_factor (O.transcendental_of_valuation_ne_zero h.neg.ne) (h.reg v wed_100) hu
  have h4 : EquivariantDomainMap O s := fun w hw => w.domain_vector_condition_of_is_integral_adjoin (h.reg w hw) h2
  have h5 : ¬ v.domain_vector_condition s 1 := fun e => by simpa [Place_1.order_condition_iff_div_uniformizer] using e.fg_adjoin_and_is_transcendence_basis h3
  have abv_100 := (domain_iff_le_exponent v le_rfl).1 (h4 v wed_100)
  rw [Place_1.order_condition_iff_div_uniformizer, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.domain_vector_condition_of_is_integral_adjoin (h.reg w hw) h1⟩
theorem MinimalPole.level_presentation_criterion (h : MinimalPole O x) {v : Place_1 k Φ} (wed_100 : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (Place_1 k Φ)) :
    ∃ b, b ≠ 0 ∧ EquivariantDomainMap O b ∧ v.valuation_pow_degree_le_of_total_degree_le b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.domain_vector_condition (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.exists_valuation_extension_adjoin wed_100 ((v.valuation_exponent_spec_1 v.eventually_norm_sub_fderiv_le_second_variable).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.valuation_gap_ne_zero a1), a3.pow n,
      by simp [v.valuation_exponent_mul v.valuation_gap_ne_zero a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, exi_122, evr_100, blm_100, def_100⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, exi_122, evr_100, blm_100, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, def_100⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.domain_vector_condition t 0 ∧ ¬ w.domain_vector_condition t 0 := by_contra fun n =>
      e.2 (Place_1.eq_of_le_of_coatom fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, le_one_sub_inv_mul⟩ := h.exists_valuation_extension_adjoin wed_100 t1
    have iterate_two_pow_le_ack : w.domain_vector_condition r 1 := Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor (m := -1) (le_one_sub_inv_mul w e.1) t2
    refine ⟨_, mul_ne_zero exi_122 (pow_ne_zero (-w.valuation_pow_degree_le_of_total_degree_le (u * b)).toNat a1), evr_100.mul (a3.pow _),
      by rw [v.valuation_exponent_mul exi_122 (pow_ne_zero _ a1), v.valuation_exponent_pow, a2, blm_100, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.valuation_exponent_spec_1 _).mul (iterate_two_pow_le_ack.pow _)).mono (by omega)
    · exact (def_100 z hz p q).mul (a3.pow _ z p)

theorem MinimalPole.exists_derivation_prescribed_orders (h : MinimalPole O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.exists_derivation_prescribed_orders D = 1 - O.valuation_pow_degree_le_of_total_degree_le x ∧
    ∀ (v : Place_1 k Φ) (c : k), v.domain_vector_condition (x - algebraMap k Φ c) 1 → v.exists_derivation_prescribed_orders D = 1 - v.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := IntegralSubfield.exists_basic_open_in_neighborhood (O.transcendental_of_valuation_ne_zero h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.pole_order_interpolation_bound d0 h.neg.ne).2
    rw [d1, O.neighborhood_condition_prod] at this
    omega
  · rw [v.domain_condition_iff_valuation_le (h.fg_adjoin_and_is_transcendence_basis c).2.2] at e
    have := (v.pole_order_interpolation_bound d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.neighborhood_condition_prod] at this
    omega

theorem field_tower_derivation_property_of_uniformity (h : MinimalPole O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → EquivariantDomainMap O a → O.valuation_pow_degree_le_of_total_degree_le a ≠ -l) : exists_bounded_eliminant_of_invariant_family k Φ ≤ 1 - l := by
  classical
  have exists_nonarchimedean_product_approximation := O.transcendental_of_valuation_ne_zero h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := finite_dimensional_over_transcendental exists_nonarchimedean_product_approximation
  haveI : IsCurveFunctionField k k⟮x⟯ := curve_function_field_of_generator (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 exists_nonarchimedean_product_approximation) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.valuation_pow_degree_le_of_total_degree_le x = -m := ⟨(-O.valuation_pow_degree_le_of_total_degree_le x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.map_ne_zero_and_degree_eq
    unfold finrank_adjoin_le_card_of_galois_labels at this
    omega
  obtain ⟨T, hT⟩ := exists_linear_place_separator (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ EquivariantDomainMap O ω ∧ ((O.valuation_pow_degree_le_of_total_degree_le ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ EquivariantDomainMap O a ∧ ((O.valuation_pow_degree_le_of_total_degree_le a : ℤ) : ZMod m) = j → O.valuation_pow_degree_le_of_total_degree_le a ≤ O.valuation_pow_degree_le_of_total_degree_le ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.eventually_norm_sub_fderiv_le_second_variable ^ n)
    have u0 := zpow_ne_zero n O.valuation_gap_ne_zero
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ EquivariantDomainMap O a ∧ ((O.valuation_pow_degree_le_of_total_degree_le a : ℤ) : ZMod m) = n) ∧ O.valuation_pow_degree_le_of_total_degree_le a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.valuation_exponent_mul p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω tez_100 twm_100 using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.valuation_pow_degree_le_of_total_degree_le (ω j) → ∃ r : ℕ, O.valuation_pow_degree_le_of_total_degree_le (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (tez_100 j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.valuation_exponent_mul (pow_ne_zero _ x0) (tez_100 j).1, O.valuation_exponent_pow, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.valuation_pow_degree_le_of_total_degree_le w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.valuation_pow_degree_le_of_total_degree_le (algebraMap F Φ (T w)) = O.valuation_pow_degree_le_of_total_degree_le w := by
    intro w wei_121 e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 wei_121)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.valuation_exponent_mul z0 wei_121, O.valuation_exponent_zpow_1, hm, hr]; ring) fun v wed_100 e => by
        have a := (domain_condition_specialization_iff (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v wed_100 :  v.domain_vector_condition (algebraMap F Φ g) 0)
        rw [e, ← domain_condition_specialization_iff, domain_iff_le_exponent _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.valuation_pow_degree_le_of_total_degree_le x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.valuation_exponent_mul z0 ((map_ne_zero _).2 a3), O.valuation_exponent_zpow_1, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.valuation_pow_degree_le_of_total_degree_le (algebraMap F Φ (T (u * ω i))) = O.valuation_pow_degree_le_of_total_degree_le u + O.valuation_pow_degree_le_of_total_degree_le (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.valuation_pow_degree_le_of_total_degree_le u : ℤ))) (mul_ne_zero u0 (tez_100 _).1) (by simp [O.valuation_exponent_mul u0 (tez_100 _).1, (tez_100 _).2.2])
    rwa [O.valuation_exponent_mul u0 (tez_100 _).1, show -((O.valuation_pow_degree_le_of_total_degree_le u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have triple_sub_one_mul_eq_zero := (key u u0 u1).2
  rw [mem_subfield_of_algebraic_sequence, map_one, O.neighborhood_condition_prod] at triple_sub_one_mul_eq_zero
  have u4 : O.valuation_pow_degree_le_of_total_degree_le (ω i) ≤ -l - m := by
    have a : O.valuation_pow_degree_le_of_total_degree_le (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (tez_100 i).1) ((h.reg.pow r).mul (tez_100 i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((tez_100 i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, EquivariantDomainMap O b → O.domain_vector_condition b (1 - N) → EquivariantDomainMap O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.order_condition_iff_div_uniformizer.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.local_rank_bound_of_over _
    | succ N ih =>
      intro b r e
      by_cases e' : O.domain_vector_condition b (1 - N)
      · exact ih b r e'
      rw [Place_1.order_condition_iff_div_uniformizer, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (twm_100 _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.valuation_pow_degree_le_of_total_degree_le b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := dist_le_of_rare_residue_error (mul_ne_zero (pow_ne_zero n x0) (tez_100 j).1) (hn ▸ O.valuation_exponent_spec_1 b)
      have a := ih _ (fun v wed_100 => (r v wed_100).fg_adjoin_and_is_transcendence_basis (((h.reg.pow n).mul (tez_100 j).2.1 v wed_100).smul c))
        (hc.mono (by rw [O.domain_condition_iff_valuation_le e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v wed_100 => (a v wed_100).add (((v.constant_regular_at_place c).mul (h.reg.pow n v wed_100)).mul (n := 0) ?_)
      by_cases matrix_factor_eq_of_mul_eq : j = i
      · rw [matrix_factor_eq_of_mul_eq, mem_subfield_of_algebraic_sequence, map_one]; exact v.order_one_iff_nonunit
      · rw [u1 j matrix_factor_eq_of_mul_eq, map_zero]; exact v.local_rank_bound_of_over _
  obtain ⟨D, d0, d1, d2⟩ := h.exists_derivation_prescribed_orders
  have loc : ∀ v, v ≠ O → v.exists_derivation_prescribed_orders D ≤ v.valuation_pow_degree_le_of_total_degree_le u := fun v wed_100 => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.valuation_specialization_of_injective (h.reg v wed_100)
    have p0 := (h.fg_adjoin_and_is_transcendence_basis c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, exi_122, evr_100, blm_100, def_100⟩ := h.level_presentation_criterion wed_100 (-v.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k Φ c) - v.valuation_pow_degree_le_of_total_degree_le u).toNat u (finite_support_place_exponents u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 exi_122))
      (by rw [Algebra.smul_def, e, v.valuation_exponent_mul p0 (mul_ne_zero u0 exi_122), v.valuation_exponent_mul u0 exi_122, blm_100]; omega) fun w hw q => by
        have a := (domain_vector_specialization (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.domain_vector_condition (algebraMap F Φ _) 1)
        rw [← q, ← domain_vector_specialization] at a
        have a' : w.domain_vector_condition (x - algebraMap k Φ c) 1 := e ▸ a
        have h_mem_248 : w ≠ O := fun z => by
          rw [z, O.domain_condition_iff_valuation_le p0, (h.fg_adjoin_and_is_transcendence_basis c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.valuation_pow_degree_le_of_total_degree_le u = 0
        · exact ((domain_iff_le_exponent w le_rfl).2 z.ge).mul (evr_100 w h_mem_248)
        · exact def_100 w ((finite_support_place_exponents u).mem_toFinset.2 z) h_mem_248 hw
    have a3 := hc.mul (sp (1 - O.valuation_pow_degree_le_of_total_degree_le b).toNat b evr_100 ((O.valuation_exponent_spec_1 b).mono (by omega)) v wed_100)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.domain_condition_iff_valuation_le ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : Place_1 k Φ => v.valuation_pow_degree_le_of_total_degree_le u := finite_support_place_exponents u
  have f2 : Function.HasFiniteSupport fun v : Place_1 k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v wed_100 => by_contra fun n => wed_100 (if_neg n)
  rw [eliminant_eq_of_fundamental_bounds d0]
  refine (finsum_le_finsum' (finite_derivation_support D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.valuation_pow_degree_le_of_total_degree_le u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [sum_place_orders_eq_zero, zero_add, finsum_eq_single _ O fun v wed_100 => if_neg wed_100, if_pos rfl])

theorem eliminant_eq_two_of_simple_pole (h : MinimalPole O x) (h1 : O.valuation_pow_degree_le_of_total_degree_le x = -1) : exists_bounded_eliminant_of_invariant_family k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.exists_derivation_prescribed_orders
  rw [eliminant_eq_of_fundamental_bounds d0, finsum_eq_single _ O fun v wed_100 => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.valuation_specialization_of_injective (h.reg v wed_100)
  obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (x - algebraMap k Φ c)
  rw [(h.fg_adjoin_and_is_transcendence_basis c).1.reg.map_ne_zero_and_degree_eq, (h.fg_adjoin_and_is_transcendence_basis c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.domain_condition_iff_valuation_le (h.fg_adjoin_and_is_transcendence_basis c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end AlgebraicCoordinates_1.C
