import P.CompatibleLevelOperators_M65533
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialShifts
open Polynomial Filter Topology

abbrev analytic_growth_bound_of_local_estimates := algebraicClosure ℚ ℂ

theorem shift {analytic_growth_bound_of_local_estimates : Type} [Field analytic_growth_bound_of_local_estimates] [Algebra analytic_growth_bound_of_local_estimates ℂ] {ι : Type} (v : ι → ℂ) (wed_100 : IsTranscendenceBasis analytic_growth_bound_of_local_estimates v) (q : analytic_growth_bound_of_local_estimates) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : analytic_growth_bound_of_local_estimates, σ (algebraMap analytic_growth_bound_of_local_estimates ℂ a) = algebraMap analytic_growth_bound_of_local_estimates ℂ a) ∧ ∀ i, σ (v i) = v i + algebraMap analytic_growth_bound_of_local_estimates ℂ q := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v wed_100
  let e := wed_100.1.aevalEquiv
  let sh : MvPolynomial ι analytic_growth_bound_of_local_estimates ≃ₐ[analytic_growth_bound_of_local_estimates] MvPolynomial ι analytic_growth_bound_of_local_estimates := AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C q) (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C q)
    (by ext i : 1; simp) (by ext i : 1; simp)
  let τ := e.symm.trans (sh.trans e)
  have key : ∀ p, IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv (MvPolynomial.aeval v p) = MvPolynomial.aeval v (sh p) := fun p => by
    rw [← wed_100.1.algebraMap_aevalEquiv p, IsAlgClosure.equivOfEquiv_algebraMap, ← wed_100.1.algebraMap_aevalEquiv (sh p)]
    congr 1
    show e (sh (e.symm (e p))) = e (sh p)
    rw [e.symm_apply_apply]
  generalize IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv = σ at key
  refine ⟨σ, fun a => ?_, fun i => ?_⟩
  · have := key (algebraMap _ _ a)
    rwa [sh.commutes, (MvPolynomial.aeval v).commutes] at this
  · have := key (MvPolynomial.X i)
    have h1 : sh (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C q := MvPolynomial.aeval_X _ _
    rwa [h1, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this

def TwoPointTestFunction (σ : ℕ → ℂ ≃+* ℂ) : Subfield ℂ where
  carrier := {w | Tendsto (fun n => σ n w) atTop (𝓝 w)}
  mul_mem' := fun {a b} ha hb => by
    show Tendsto (fun n => σ n (a * b)) atTop _
    simpa only [map_mul] using Tendsto.mul ha hb
  one_mem' := by
    show Tendsto (fun n => σ n 1) atTop _
    simpa only [map_one] using tendsto_const_nhds
  add_mem' := fun {a b} ha hb => by
    show Tendsto (fun n => σ n (a + b)) atTop _
    simpa only [map_add] using Tendsto.add ha hb
  zero_mem' := by
    show Tendsto (fun n => σ n 0) atTop _
    simpa only [map_zero] using tendsto_const_nhds
  neg_mem' := fun {a} ha => by
    show Tendsto (fun n => σ n (-a)) atTop _
    simpa only [map_neg] using Tendsto.neg ha
  inv_mem' := fun a ha => by
    show Tendsto (fun n => σ n a⁻¹) atTop _
    by_cases h : a = 0
    · simpa only [h, inv_zero, map_zero] using tendsto_const_nhds
    · simpa only [map_inv₀] using Tendsto.inv₀ ha h

theorem mem_test_iff_tendsto {σ : ℕ → ℂ ≃+* ℂ} {w : ℂ} : w ∈ TwoPointTestFunction σ ↔ Tendsto (fun n => σ n w) atTop (𝓝 w) := Iff.rfl

theorem algebraic_adjoin_embedding_bound {R : Type} [CommRing R] [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ)) (E : Subfield ℂ)
    (h : ∀ r, algebraMap R ℂ r ∈ E) (ha : Algebra.IsAlgebraic R ℂ) : Algebra.IsAlgebraic E ℂ := ⟨fun w => by
  obtain ⟨p, hp, h0⟩ := ha.isAlgebraic w
  let f : R →+* E := (algebraMap R ℂ).codRestrict E h
  have hf : Function.Injective f := fun a b hab => hi (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [aeval_def, eval₂_map]; exact h0⟩

theorem con_101 (σ : ℕ → ℂ ≃+* ℂ) (h : Algebra.IsAlgebraic (TwoPointTestFunction σ) ℂ) (α : ℂ) :
    ∃ σ' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ TwoPointTestFunction σ, ∀ n, σ' n w = σ n w) ∧ α ∈ TwoPointTestFunction σ' := by
  classical
  haveI : IsAlgClosure (TwoPointTestFunction σ) ℂ := ⟨inferInstance, h⟩
  have hint : IsIntegral (TwoPointTestFunction σ) α := (h.isAlgebraic α).isIntegral
  set P := (minpoly (TwoPointTestFunction σ) α).map (algebraMap (TwoPointTestFunction σ) ℂ) with hP
  have hm : P.Monic := (minpoly.monic hint).map _
  have hα : P.eval α = 0 := by rw [hP, eval_map, ← aeval_def, minpoly.aeval]
  have h_loc_25239 : α ∈ P.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hm.ne_zero).2 hα)
  have height_bound_prod : (P.roots.map fun r => X - C r).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hg : Tendsto (fun n => (P.map (σ n).toRingHom).eval α) atTop (𝓝 0) := by
    rw [← hα, eval_eq_sum_range]
    refine (tendsto_finset_sum (Finset.range (P.natDegree + 1)) fun i _ =>
      Tendsto.mul_const (α ^ i) (mem_test_iff_tendsto.1 (show P.coeff i ∈ TwoPointTestFunction σ by rw [hP, coeff_map]; exact Subtype.coe_prop _))).congr fun n => ?_
    rw [eval_map, eval₂_eq_sum_range]; rfl
  have wed_100 : ∀ n, (P.map (σ n).toRingHom).eval α = (P.roots.map fun r => α - σ n r).prod := fun n => by
    conv_lhs => rw [← height_bound_prod]
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  choose r hr stable_subspace_of_commuting_span using fun n => Finset.exists_min_image P.roots.toFinset (fun r => ‖α - σ n r‖₊) ⟨α, h_loc_25239⟩
  have hb : ∀ n, ‖α - σ n (r n)‖₊ ^ Multiset.card P.roots ≤ ‖(P.map (σ n).toRingHom).eval α‖₊ := fun n => by
    have h1 : ‖(P.roots.map fun r => α - σ n r).prod‖₊ = (P.roots.map fun r => ‖α - σ n r‖₊).prod := by
      have := map_multiset_prod (nnnormHom : ℂ →*₀ NNReal) (P.roots.map fun r => α - σ n r)
      rw [Multiset.map_map] at this; exact this
    rw [wed_100, h1, ← Multiset.card_map (fun r => ‖α - σ n r‖₊)]
    refine Multiset.pow_card_le_prod fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact stable_subspace_of_commuting_span n y (Multiset.mem_toFinset.2 hy)
  have hρ : ∀ n, ∃ ρ : ℂ ≃ₐ[TwoPointTestFunction σ] ℂ, ρ α = r n := fun n => by
    refine minpoly.exists_algEquiv_of_root' (h.isAlgebraic α) ?_
    have := (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 (hr n))
    rwa [IsRoot.def, hP, eval_map, ← aeval_def] at this
  choose ρ hρ using hρ
  refine ⟨fun n => (ρ n).toRingEquiv.trans (σ n), fun w hw n => congrArg (σ n) ((ρ n).commutes ⟨w, hw⟩), ?_⟩
  rw [mem_test_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hg _ (pow_pos hε (Multiset.card P.roots))] with n hn
  show dist (σ n (ρ n α)) α < ε
  rw [hρ, dist_comm, dist_eq_norm]
  rw [dist_zero_right] at hn
  refine lt_of_pow_lt_pow_left₀ (Multiset.card P.roots) hε.le (lt_of_le_of_lt ?_ hn)
  exact_mod_cast hb n

theorem arithmetic_bounds_of_common_scale (σ : ℕ → ℂ ≃+* ℂ) (h : Algebra.IsAlgebraic (TwoPointTestFunction σ) ℂ) (b : Finset ℂ) :
    ∃ σ' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ TwoPointTestFunction σ, ∀ n, σ' n w = σ n w) ∧ ∀ w ∈ b, w ∈ TwoPointTestFunction σ' := by
  classical
  have up : ∀ s s' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ TwoPointTestFunction s, ∀ n, s' n w = s n w) → ∀ w ∈ TwoPointTestFunction s, w ∈ TwoPointTestFunction s' := fun s s' hs w hw =>
    (mem_test_iff_tendsto.1 hw).congr fun n => (hs w hw n).symm
  induction b using Finset.induction_on with
  | empty => exact ⟨σ, fun _ _ _ => rfl, by simp⟩
  | insert a b _ ih =>
    obtain ⟨s, hs, hb⟩ := ih
    obtain ⟨s', hs', ha⟩ := con_101 s (algebraic_adjoin_embedding_bound (R := TwoPointTestFunction σ) Subtype.val_injective _ (fun r => up σ s hs r.1 r.2) h) a
    refine ⟨s', fun w hw n => (hs' w (up σ s hs w hw) n).trans (hs w hw n), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ha
    · exact up s s' hs' w (hb w hw)

theorem mab_100 : local_fiber_equivalence_mod_three := by
  intro z hz
  by_contra h
  have ht : Transcendental analytic_growth_bound_of_local_estimates z := fun ha => h (isIntegral_trans (R := ℚ) (A := analytic_growth_bound_of_local_estimates) z ha.isIntegral).isAlgebraic
  have hi : AlgebraicIndepOn analytic_growth_bound_of_local_estimates id ({z} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact ht
  obtain ⟨T, h_loc_16434, hT⟩ := exists_isTranscendenceBasis_superset hi
  choose σ h_loc_21736 h2 using fun n : ℕ => shift _ hT (1 / ((n : analytic_growth_bound_of_local_estimates) + 1))
  have h1 : ∀ n (a : analytic_growth_bound_of_local_estimates), σ n (a : ℂ) = a := h_loc_21736
  have h3 : ∀ n (i : T), σ n i = i + 1 / ((n : ℂ) + 1) := fun n i => by
    have := h2 n i
    rwa [map_div₀, map_add, map_one, map_natCast] at this
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    simp
  have hk : ∀ a : analytic_growth_bound_of_local_estimates, (a : ℂ) ∈ TwoPointTestFunction σ := fun a => by
    rw [mem_test_iff_tendsto]; simpa only [h1] using tendsto_const_nhds
  have h_iff_20 : ∀ i : T, (i : ℂ) ∈ TwoPointTestFunction σ := fun i => by
    rw [mem_test_iff_tendsto]; simpa only [h3, add_zero] using hq.const_add (i : ℂ)
  have ha : Algebra.IsAlgebraic (TwoPointTestFunction σ) ℂ := by
    refine algebraic_adjoin_embedding_bound (R := Algebra.adjoin analytic_growth_bound_of_local_estimates (Set.range (Subtype.val : T → ℂ))) Subtype.val_injective _ ?_ hT.isAlgebraic
    rintro ⟨w, hw⟩
    show w ∈ TwoPointTestFunction σ
    induction hw using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h_iff_20 i
    | algebraMap q => exact hk q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [galois_valuation_estimate, inf_comm, eventually_inf_principal] at hz
  obtain ⟨b, hb⟩ := (mem_iInf_finite _).1 hz
  obtain ⟨s, hs, qua_113⟩ := arithmetic_bounds_of_common_scale σ ha b
  have hl : Tendsto s atTop (⨅ w ∈ b, comap (fun σ : ℂ ≃+* ℂ => σ w) (𝓝 w)) :=
    tendsto_iInf.2 fun w => tendsto_iInf.2 fun hw => tendsto_comap_iff.2 (qua_113 w hw)
  obtain ⟨n, hn⟩ := (hl.eventually hb).exists
  have h4 : s n z = z := hn fun w hw => (hs w (hk ⟨w, mem_algebraicClosure_iff.2 hw⟩) n).trans (h1 n ⟨w, mem_algebraicClosure_iff.2 hw⟩)
  have h5 := (hs z (h_iff_20 ⟨z, h_loc_16434 rfl⟩) n).trans (h3 n ⟨z, h_loc_16434 rfl⟩)
  rw [h4] at h5
  have abv_100 : (1 : ℂ) / ((n : ℂ) + 1) = 0 := by linear_combination -h5
  exact one_div_ne_zero (Nat.cast_add_one_ne_zero n) abv_100

end finite_scale_index.analytic_matrix_data.PolynomialShifts
