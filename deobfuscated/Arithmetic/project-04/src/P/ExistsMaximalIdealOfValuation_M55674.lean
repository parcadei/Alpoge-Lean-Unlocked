import P.DistLeOfRareResidueError_M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.D
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_maximal_ideal_of_valuation (y : ι → Ω) {P : Ideal (MvPolynomial ι k)} (hP : P.IsPrime) (h : eval_eq_zero_of_mapped_theta_vanishing k y ≤ P) :
    ∃ O : ValuationSubring Ω, valuation_relation_condition O y P := by
  let φ : MvPolynomial ι k →+* Ω := (aeval y : MvPolynomial ι k →ₐ[k] Ω)
  let A : Subring Ω := φ.range
  let f : MvPolynomial ι k →+* A := φ.rangeRestrict
  have hf : Function.Surjective f := φ.rangeRestrict_surjective
  have exists_det_difference_representation : RingHom.ker f ≤ P := by
    rw [RingHom.ker_rangeRestrict]; exact h
  let p : Ideal A := P.map f
  have hp : p.IsPrime := Ideal.map_isPrime_of_surjective hf exists_det_difference_representation
  have hmem : ∀ Q, Q ∈ P ↔ f Q ∈ p := by
    intro Q
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr exists_det_difference_representation]
  obtain ⟨V, hV1, hV2⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have h_loc_752 : ∀ a : A, (a : Ω) ∈ V := fun a => hV1 (LocalSubring.le_ofPrime A p a.2)
  have hφ : ∀ Q, (f Q : Ω) = aeval y Q := fun Q => rfl
  refine ⟨V, ?_, ?_, ?_⟩
  · intro c
    have := h_loc_752 (f (C c))
    rwa [hφ, aeval_C] at this
  · intro i
    have := h_loc_752 (f (X i))
    rwa [hφ, aeval_X] at this
  · intro Q
    let L := (LocalSubring.ofPrime A p).toSubring
    let b : L := algebraMap A L (f Q)
    let c : V := ⟨aeval y Q, h_loc_752 (f Q)⟩
    have hc : V.valuation (aeval y Q) < 1 ↔ ¬ IsUnit (Subring.inclusion hV1 b) := by
      rw [show V.valuation (aeval y Q) = V.valuation (c : Ω) from rfl,
        ← ValuationSubring.valuation_lt_one_iff V c]
      exact Iff.rfl
    rw [hmem, hc]
    constructor
    · intro hQ hu
      have h1 : IsUnit b := isUnit_of_map_unit (Subring.inclusion hV1) b hu
      have h2 : b ∈ IsLocalRing.maximalIdeal L :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff L p (f Q)).mpr hQ
      exact h2 h1
    · intro hm
      by_contra hQ
      have h1 : IsUnit b := IsLocalization.map_units (M := p.primeCompl) L ⟨f Q, hQ⟩
      exact hm (h1.map (Subring.inclusion hV1))
theorem exi_109 {P : Ideal (MvPolynomial ι k)} (hP : P.IsPrime) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : IsAlgClosed K) (z : ι → K), eval_eq_zero_of_mapped_theta_vanishing k z = P :=by
  have := hP
  let A := MvPolynomial ι k ⧸ P
  let F := FractionRing A
  let K := AlgebraicClosure F
  let f : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  have hf : Function.Injective f := by
    show Function.Injective (algebraMap A K)
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun i => f (Ideal.Quotient.mk P (X i)), ?_⟩
  have key : (aeval fun i => f (Ideal.Quotient.mk P (X i)) : MvPolynomial ι k →ₐ[k] K) =
      f.comp (Ideal.Quotient.mkₐ k P) := by
    ext i
    simp only [aeval_X, AlgHom.comp_apply]
    rfl
  ext p
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [key]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [← map_zero f, hf.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem quadratic_translates_trdeg_eq_adjoin (y : ι → Ω) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ eval_eq_zero_of_mapped_theta_vanishing k y) = Algebra.trdeg k (Algebra.adjoin k (Set.range y)) := by
  let g : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range y) := (aeval y).codRestrict _ (fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact ⟨p, rfl⟩
  have hk : RingHom.ker g = eval_eq_zero_of_mapped_theta_vanishing k y := by
    ext p
    show g p = 0 ↔ aeval y p = 0
    exact Subtype.ext_iff
  exact ((Ideal.quotientEquivAlgOfEq k hk).symm.trans (Ideal.quotientKerAlgEquivOfSurjective hg)).trdeg_eq

open scoped algebraAdjoinAdjoin in
theorem subalgebra_trdeg_eq_subfield_trdeg (s : Set Ω) :
    Algebra.trdeg k (Algebra.adjoin k s) = Algebra.trdeg k (adjoin k s) := by
  obtain ⟨ι', x, hx⟩ := exists_isTranscendenceBasis' k (Algebra.adjoin k s)
  rw [← hx.cardinalMk_eq_trdeg, (hx.algebraMap_comp (A := adjoin k s)).cardinalMk_eq_trdeg]
theorem symplectic_transform_formula (y : ι → Ω) : trdeg_of_independent_coordinate_polynomials k (Set.range y) = Algebra.trdeg k (MvPolynomial ι k ⧸ eval_eq_zero_of_mapped_theta_vanishing k y) := by
  rw [quadratic_translates_trdeg_eq_adjoin, subalgebra_trdeg_eq_subfield_trdeg]; rfl
theorem valuation_residue_field_is_alg_closed (O : ValuationSubring Ω) [IsAlgClosed Ω] :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hq, exists_weighted_homogeneous_monic_relation, h_monic_17⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue O) IsLocalRing.residue_surjective p) hp
  have hd : (q.map (algebraMap O Ω)).degree ≠ 0 := by
    rw [h_monic_17.degree_map, exists_weighted_homogeneous_monic_relation]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hint : IsIntegral O x :=
    ⟨q, h_monic_17, by rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : q.eval y = 0 := by
    apply FaithfulSMul.algebraMap_injective O Ω
    rw [map_zero, ← hx.eq_zero, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]
    rfl
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem exists_surjective_residue_map_1 (O : ValuationSubring Ω) (hO : Over k O) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ρ : O →+* K),
    Function.Surjective ρ ∧ (∀ c, ρ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ a : O, ρ a = 0 ↔ O.valuation a < 1) ∧
      (IsAlgClosed Ω → IsAlgClosed K) := by
  let f : k →+* O :=
    { toFun := fun c => ⟨_, hO c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let _ : Algebra k (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp f).toAlgebra
  refine ⟨IsLocalRing.ResidueField O, inferInstance, ‹_›, IsLocalRing.residue O,
    IsLocalRing.residue_surjective, fun c => rfl, fun a => ?_, fun _ => valuation_residue_field_is_alg_closed O⟩
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
theorem is_integral_iff_polynomial_expansion (A : Subalgebra k Ω) (x : Ω) :
    IsIntegral A x ↔ ∀ O : ValuationSubring Ω, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := Ω) (s := (A : Set Ω))
  have hc : Subring.closure (A : Set Ω) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring Ω).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha
theorem exists_extension_of_subfield_automorphism [IsAlgClosed Ω] (E : IntermediateField k Ω) (τ : E ≃+* E) :
    ∃ τ' : Ω ≃+* Ω, ∀ x : E, τ' x = τ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E Ω
  have hind : AlgebraicIndependent E ((↑) : s → Ω) := hs.1
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : Algebra.adjoin E (Set.range ((↑) : s → Ω)) ≃+* Algebra.adjoin E (Set.range ((↑) : s → Ω)) :=
    (hind.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ)).trans hind.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun x => ?_⟩
  have h1 : (x : Ω) = algebraMap (Algebra.adjoin E (Set.range ((↑) : s → Ω))) Ω
      (algebraMap E (Algebra.adjoin E (Set.range ((↑) : s → Ω))) x) := rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h3 : MvPolynomial.mapEquiv s τ (algebraMap E (MvPolynomial s E) x) = algebraMap E _ (τ x) := by
    simp [MvPolynomial.algebraMap_eq]
  have h2 : e (algebraMap E _ x) = algebraMap E _ (τ x) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, h3]
  rw [h2]; rfl
theorem exists_extension_intermediate_field_aut [IsAlgClosed Ω] (E : IntermediateField k Ω) (τ : E ≃ₐ[k] E) :
    ∃ τ' : Ω ≃ₐ[k] Ω, ∀ x : E, τ' x = τ x := by
  obtain ⟨σ, hσ⟩ := exists_extension_of_subfield_automorphism E τ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) (fun c => ?_), fun x => hσ x⟩
  have h1 : algebraMap k Ω c = ((algebraMap k E c : E) : Ω) := rfl
  rw [h1, hσ]
  simp
open Cardinal in
theorem exists_extension_of_finite_trdeg_equiv [IsAlgClosed Ω] (A A' : Subalgebra k Ω) (ψ : A ≃ₐ[k] A')
    (hfin : Algebra.trdeg k A < aleph0) : ∃ τ : Ω ≃ₐ[k] Ω, ∀ a : A, τ a = ψ a := by
  have hk : ∀ B : Subalgebra k Ω, FaithfulSMul k B := fun B =>
    (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  have h1 := trdeg_add_eq k A (A := Ω)
  have h2 := trdeg_add_eq k A' (A := Ω)
  rw [← ψ.trdeg_eq] at h2
  have h3 : Algebra.trdeg A Ω = Algebra.trdeg A' Ω := by
    rw [add_comm] at h1 h2
    exact (add_right_inj_of_lt_aleph0 hfin).1 (h1.trans h2.symm)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis A' Ω
  have hc : Cardinal.mk s = Cardinal.mk s' := by rw [hs.cardinalMk_eq_trdeg, hs'.cardinalMk_eq_trdeg, h3]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs'
  let hSR : Algebra.adjoin A (Set.range ((↑) : s → Ω)) ≃+* Algebra.adjoin A' (Set.range ((↑) : s' → Ω)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s ψ.toRingEquiv).trans
      ((MvPolynomial.renameEquiv A' e).toRingEquiv.trans hs'.1.aevalEquiv.toRingEquiv))
  let σ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω hSR
  have hσ : ∀ a : A, σ a = ψ a := by
    intro a
    have := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω hSR (algebraMap A _ a)
    have key : hSR (algebraMap A _ a) = algebraMap A' _ (ψ a) := by
      change hs'.1.aevalEquiv (MvPolynomial.renameEquiv A' e (MvPolynomial.mapEquiv s ψ.toRingEquiv
        (hs.1.aevalEquiv.symm (algebraMap A _ a)))) = _
      rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    convert this using 2
    all_goals first | rfl | (rw [key]; rfl)
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun c => ?_, hσ⟩
  have := hσ (algebraMap k A c)
  simpa using this

theorem algebraic_adjoin_of_dimension_gap [IsAlgClosed Ω] [Finite ι] {y y' : ι → Ω} (h : eval_eq_zero_of_mapped_theta_vanishing k y = eval_eq_zero_of_mapped_theta_vanishing k y') : ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ y = y' := by
  classical
  let f : MvPolynomial ι k →ₐ[k] Ω := aeval y
  let f' : MvPolynomial ι k →ₐ[k] Ω := aeval y'
  have exists_det_difference_representation : RingHom.ker f = RingHom.ker f' := h
  have hq : ∀ (g : MvPolynomial ι k →ₐ[k] Ω) (p : MvPolynomial ι k),
      (Ideal.quotientKerEquivRange g).symm (g.rangeRestrict p) = Ideal.Quotient.mk _ p := by
    intro g p
    apply (Ideal.quotientKerEquivRange g).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  let ψ : f.range ≃ₐ[k] f'.range := (Ideal.quotientKerEquivRange f).symm.trans
    ((Ideal.quotientEquivAlgOfEq k exists_det_difference_representation).trans (Ideal.quotientKerEquivRange f'))
  have hψ : ∀ p, ψ (f.rangeRestrict p) = f'.rangeRestrict p := by
    intro p
    change Ideal.quotientKerEquivRange f' (Ideal.quotientEquivAlgOfEq k exists_det_difference_representation
      ((Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p))) = _
    rw [hq, Ideal.quotientEquivAlgOfEq_mk]
    rfl
  have : Fintype ι := Fintype.ofFinite ι
  have : Algebra.FiniteType k f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨τ, hτ⟩ := exists_extension_of_finite_trdeg_equiv f.range f'.range ψ (trdeg_lt_aleph0_of_finiteType (R := k))
  refine ⟨τ, funext fun i => ?_⟩
  have := hτ (f.rangeRestrict (X i))
  rw [hψ] at this
  simpa [f, f'] using this
open Polynomial in
theorem integral_closure_embedding_relation (A k E K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field k] [Field E] [Field K] [Algebra A k] [IsFractionRing A k] [Algebra k E] [Normal k E]
    [Algebra A E] [IsScalarTower A k E] (χ χ' : integralClosure A E →+* K)
    (h : ∀ a : A, χ (algebraMap A (integralClosure A E) a) = χ' (algebraMap A (integralClosure A E) a))
    (b : integralClosure A E) : ∃ c : integralClosure A E, χ c = χ' b := by
  classical
  have hb : IsIntegral A b := integralClosure.isIntegral b
  have stable_subspace_of_commuting_span : minpoly k (algebraMap (integralClosure A E) E b) = (minpoly A b).map (algebraMap A k) :=
    minpoly.isIntegrallyClosed_eq_field_fractions k E hb
  set F := minpoly A b
  have h_monic_9 : F.Monic := minpoly.monic hb
  have hsplit : Splits (F.map (algebraMap A E)) := by
    have := Normal.splits (inferInstance : Normal k E) (algebraMap (integralClosure A E) E b)
    rwa [stable_subspace_of_commuting_span, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hint : ∀ r ∈ (F.map (algebraMap A E)).roots, r ∈ integralClosure A E := by
    intro r hr
    refine ⟨F, h_monic_9, ?_⟩
    have := (Polynomial.mem_roots'.mp hr).2
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
  set s : Multiset (integralClosure A E) := (F.map (algebraMap A E)).roots.pmap (fun r hr => (⟨r, hr⟩ : integralClosure A E)) hint
  have hs : s.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots := by
    simp only [s, Multiset.map_pmap]
    exact Multiset.pmap_eq_map _ _ _ _ |>.trans (Multiset.map_id' _)
  have height_bound_prod : F.map (algebraMap A (integralClosure A E)) = (s.map (fun c => Polynomial.X - Polynomial.C c)).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure A E) E) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
      Multiset.map_map]
    rw [hsplit.eq_prod_roots_of_monic (h_monic_9.map _)]
    conv_lhs => rw [← hs, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hχ : χ'.comp (algebraMap A (integralClosure A E)) = χ.comp (algebraMap A (integralClosure A E)) := RingHom.ext fun a => (h a).symm
  have scaled_root_bound : (F.map (χ.comp (algebraMap A (integralClosure A E)))).eval (χ' b) = 0 := by
    rw [← hχ, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [← Polynomial.map_map, height_bound_prod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.map_map] at scaled_root_bound
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp scaled_root_bound
  refine ⟨c, ?_⟩
  simp at hc0
  exact (sub_eq_zero.mp hc0).symm

theorem exists_frobenius_pow_mem_separable_closure (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (x : Ω) (hx : IsIntegral k x) :
    ∃ n : ℕ, x ^ (ringExpChar k ^ n) ∈ separableClosure k Ω := by
  obtain ⟨g, h1, n, h2⟩ := (minpoly.irreducible hx).hasSeparableContraction (ringExpChar k)
  exact ⟨n, mem_separableClosure_iff.2 (h1.of_dvd (minpoly.dvd k _ (by
    simpa only [Polynomial.expand_aeval, minpoly.aeval] using congr_arg (Polynomial.aeval x) h2)))⟩

theorem frobenius_iterate_injective (k Ω S K : Type) [Field k] [Field Ω] [Algebra k Ω] [CommRing S] [Field K]
    (j : S →+* Ω) (hj : Function.Injective j) (φ : S →+* K) (n : ℕ) (u v : K)
    (h : u ^ (ringExpChar k ^ n) = v ^ (ringExpChar k ^ n)) : u = v := by
  have hq : ExpChar k (ringExpChar k) := inferInstance
  generalize ringExpChar k = q at hq h
  cases hq with
  | zero => simpa using h
  | prime hp =>
    have h_mem_2487 : (q : Ω) = 0 := by
      rw [← map_natCast (algebraMap k Ω), CharP.cast_eq_zero k q, map_zero]
    have hS : (q : S) = 0 := hj (by simp [map_natCast, h_mem_2487])
    have hK : (q : K) = 0 := by rw [← map_natCast φ, hS, map_zero]
    have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).2 hK
    have : ExpChar K q := ExpChar.prime hp
    exact iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using h)

open scoped Pointwise in
theorem integral_closure_coordinate_criterion (A k E K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field k] [Field E] [Field K] [Algebra A k] [IsFractionRing A k] [Algebra k E] [IsGalois k E]
    [Algebra A E] [IsScalarTower A k E] (ξ coordinate_values : integralClosure A E →+* K)
    (h : ∀ a : A, ξ (algebraMap A (integralClosure A E) a) = coordinate_values (algebraMap A (integralClosure A E) a)) :
    ∃ g : E ≃ₐ[k] E, ∀ b c : integralClosure A E, (c : E) = g b → coordinate_values b = ξ c := by
  classical
  let G := E ≃ₐ[k] E
  let B := integralClosure A E
  haveI : SMulCommClass G A E := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', AlgEquiv.smul_def, AlgEquiv.smul_def,
      IsScalarTower.algebraMap_apply A k E, AlgEquiv.commutes]⟩
  have hcoe : ∀ (g : G) (b : B), ((g • b : B) : E) = g (b : E) := fun g b => rfl
  haveI hinv : Algebra.IsInvariant A B G := ⟨fun b hb => by
    have hfix : ∀ g : G, g (b : E) = b := fun g => by rw [← hcoe, hb g]
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : E)).2 hfix
    have pri_105 : IsIntegral A (b : E) := b.2
    rw [← hy, isIntegral_algebraMap_iff] at pri_105
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral pri_105
    refine ⟨a, Subtype.ext ?_⟩
    rw [← hy, ← IsScalarTower.algebraMap_apply]
    rfl⟩
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := by
    constructor
    rw [continuous_prod_of_discrete_right]
    intro b
    rw [continuous_discrete_rng]
    intro c
    rw [isOpen_iff_forall_mem_open]
    intro symmetric_shear_conjugation hg0
    have pri_105 : IsIntegral k (b : E) := Algebra.IsIntegral.isIntegral _
    let F := IntermediateField.adjoin k ({(b : E)} : Set E)
    haveI : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional pri_105
    refine ⟨symmetric_shear_conjugation • (F.fixingSubgroup : Set G), ?_, F.fixingSubgroup_isOpen.leftCoset symmetric_shear_conjugation, ?_⟩
    · intro x hx
      rw [mem_leftCoset_iff] at hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg0 ⊢
      have hu : (symmetric_shear_conjugation⁻¹ * x) • b = b := Subtype.ext (by
        rw [hcoe]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx _
          (IntermediateField.mem_adjoin_simple_self k _))
      rw [← hg0, ← mul_inv_cancel_left symmetric_shear_conjugation x, mul_smul, hu]
    · exact ⟨1, F.fixingSubgroup.one_mem, mul_one symmetric_shear_conjugation⟩
  have hP := RingHom.ker_isPrime ξ
  have hQ := RingHom.ker_isPrime coordinate_values
  have hPQ : (RingHom.ker ξ).under A = (RingHom.ker coordinate_values).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, h]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (B := B) (G := G)
    (RingHom.ker ξ) (RingHom.ker coordinate_values) hPQ
  let Q := RingHom.ker coordinate_values
  let h0 : B →+* K := ξ.comp (MulSemiringAction.toRingHom G B g⁻¹)
  have exists_det_difference_representation : ∀ b : B, h0 b = 0 ↔ b ∈ Q := by
    intro b
    change ξ (g⁻¹ • b) = 0 ↔ b ∈ RingHom.ker coordinate_values
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker]
  let hq : B ⧸ Q →+* K := Ideal.Quotient.lift Q h0 (fun b hb => (exists_det_difference_representation b).2 hb)
  let definable_of_reindexed_polynomials : B ⧸ Q →+* K := Ideal.Quotient.lift Q coordinate_values (fun b hb => hb)
  have h_loc_8444 : ∀ b : B, hq (Ideal.Quotient.mk Q b) = h0 b := fun b => rfl
  have h_loc_16913 : ∀ b : B, definable_of_reindexed_polynomials (Ideal.Quotient.mk Q b) = coordinate_values b := fun b => rfl
  have h_inj_72 : Function.Injective hq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [h_loc_8444, exists_det_difference_representation] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have h_inj_103 : Function.Injective definable_of_reindexed_polynomials := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hr : definable_of_reindexed_polynomials.range = hq.range := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := integral_closure_embedding_relation A k E K h0 coordinate_values (fun a => by
        change ξ (g⁻¹ • algebraMap A B a) = _
        rw [smul_algebraMap, h]) b
      exact ⟨Ideal.Quotient.mk Q c, hc⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := integral_closure_embedding_relation A k E K coordinate_values h0 (fun a => by
        change _ = ξ (g⁻¹ • algebraMap A B a)
        rw [smul_algebraMap, h]) b
      exact ⟨Ideal.Quotient.mk Q c, hc⟩
  let common_divisor_coordinates := RingEquiv.ofBijective hq.rangeRestrict ⟨fun x y hxy => h_inj_72 (congrArg Subtype.val hxy),
    hq.rangeRestrict_surjective⟩
  let ex := RingEquiv.ofBijective definable_of_reindexed_polynomials.rangeRestrict ⟨fun x y hxy => h_inj_103 (congrArg Subtype.val hxy),
    definable_of_reindexed_polynomials.rangeRestrict_surjective⟩
  let family_projection_1 : (B ⧸ Q) ≃+* (B ⧸ Q) := ex.trans ((RingEquiv.subringCongr hr).trans common_divisor_coordinates.symm)
  have h_lt_505 : ∀ x, hq (family_projection_1 x) = definable_of_reindexed_polynomials x := by
    intro x
    change ((common_divisor_coordinates (common_divisor_coordinates.symm (RingEquiv.subringCongr hr (ex x))) : K)) = definable_of_reindexed_polynomials x
    rw [RingEquiv.apply_symm_apply]
    rfl
  let P := Q.under A
  let ρ : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := family_projection_1) (by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply h_inj_72
    rw [h_lt_505]
    change definable_of_reindexed_polynomials (Ideal.Quotient.mk Q (algebraMap A B a)) = hq (Ideal.Quotient.mk Q (algebraMap A B a))
    rw [h_loc_16913, h_loc_8444]
    change _ = ξ (g⁻¹ • algebraMap A B a)
    rw [smul_algebraMap, h])
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q ρ
  have key : ∀ b : B, coordinate_values b = ξ ((g⁻¹ * (σ : G)) • b) := by
    intro b
    have e1 := congrArg (fun f => hq (f (Ideal.Quotient.mk Q b))) hσ
    simp only [Ideal.Quotient.stabilizerHom_apply] at e1
    rw [h_loc_8444] at e1
    change ξ (g⁻¹ • ((σ : G) • b)) = hq (family_projection_1 (Ideal.Quotient.mk Q b)) at e1
    rw [h_lt_505, h_loc_16913, smul_smul] at e1
    exact e1.symm
  refine ⟨g⁻¹ * (σ : G), fun b c hc => ?_⟩
  rw [key b]
  congr 1
  exact Subtype.ext hc.symm
theorem exists_integral_closure_conjugacy [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R] {K : Type} [Field K]
    (ξ coordinate_values : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = coordinate_values (algebraMap _ _ a)) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ a b : integralClosure R Ω, (b : Ω) = τ a → coordinate_values a = ξ b := by
  classical
  letI : Algebra (FractionRing R) Ω := FractionRing.liftAlgebra R Ω
  haveI : IsScalarTower R (FractionRing R) Ω := FractionRing.isScalarTower_liftAlgebra R Ω
  let E := separableClosure (FractionRing R) Ω
  haveI : IsGalois (FractionRing R) E := inferInstance
  haveI : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hint : ∀ b : integralClosure R E, IsIntegral R ((b : E) : Ω) := fun b =>
    b.2.map (IsScalarTower.toAlgHom R E Ω)
  let ι : integralClosure R E →+* integralClosure R Ω :=
    { toFun := fun b => ⟨((b : E) : Ω), hint b⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : ∀ b : integralClosure R E, ((ι b : integralClosure R Ω) : Ω) = ((b : E) : Ω) := fun b => rfl
  obtain ⟨g, hg⟩ := integral_closure_coordinate_criterion R (FractionRing R) E K (ξ.comp ι) (coordinate_values.comp ι) (fun a => by
    have : ι (algebraMap R (integralClosure R E) a) = algebraMap R (integralClosure R Ω) a :=
      Subtype.ext (by rw [hι]; rfl)
    simp only [RingHom.comp_apply, this, h])
  obtain ⟨τ', hτ'⟩ := exists_extension_intermediate_field_aut E g
  refine ⟨τ'.restrictScalars R, fun a b hab => ?_⟩
  have hai : IsIntegral (FractionRing R) (a : Ω) := a.2.tower_top
  obtain ⟨n, hn⟩ := exists_frobenius_pow_mem_separable_closure (FractionRing R) Ω (a : Ω) hai
  let a' : E := ⟨(a : Ω) ^ (ringExpChar (FractionRing R) ^ n), hn⟩
  have h_loc_14022 : IsIntegral R a' := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom R E Ω) (algebraMap E Ω).injective]
    exact a.2.pow _
  have h_loc_2556 : IsIntegral R (g a') := h_loc_14022.map ((g : E →ₐ[FractionRing R] E).restrictScalars R)
  have key := hg ⟨a', h_loc_14022⟩ ⟨g a', h_loc_2556⟩ rfl
  simp only [RingHom.comp_apply] at key
  have e1 : ι ⟨a', h_loc_14022⟩ = a ^ (ringExpChar (FractionRing R) ^ n) := Subtype.ext (by
    rw [hι]; simp [a'])
  have e2 : ι ⟨g a', h_loc_2556⟩ = b ^ (ringExpChar (FractionRing R) ^ n) := Subtype.ext (by
    rw [hι, ← hτ' a']
    simp only [a', SubmonoidClass.coe_pow, map_pow]
    rw [hab]
    rfl)
  rw [e1, e2, map_pow, map_pow] at key
  exact frobenius_iterate_injective (FractionRing R) Ω (integralClosure R Ω) K (integralClosure R Ω).val.toRingHom
    Subtype.val_injective ξ n _ _ key
theorem iterate_relative_rank_bound [IsAlgClosed Ω] [Finite ι] (y : ι → Ω) (h : ∀ i, IsSeparable k (y i)) :
    {y' | ∃ τ : Ω ≃ₐ[k] Ω, y' = τ ∘ y}.ncard = Module.finrank k (adjoin k (Set.range y)) := by
  classical
  have hsep : Algebra.IsSeparable k (adjoin k (Set.range y)) :=
    (isSeparable_adjoin_iff_isSeparable k Ω).2 (by rintro _ ⟨i, rfl⟩; exact h i)
  have : FiniteDimensional k (adjoin k (Set.range y)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (h i).isIntegral)
  let ye : ι → adjoin k (Set.range y) := fun i => ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let F : (adjoin k (Set.range y) →ₐ[k] Ω) → (ι → Ω) := fun φ i => φ (ye i)
  have hinj : Function.Injective F := by
    intro φ ψ hφψ
    refine algHom_ext_of_eq_adjoin k (S := adjoin k (Set.range y)) (s := Set.range y) rfl ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun hφψ i
  have exists_det_difference_representation : ∀ φ : adjoin k (Set.range y) →ₐ[k] Ω,
      eval_eq_zero_of_mapped_theta_vanishing k (F φ) = RingHom.ker (aeval ye : MvPolynomial ι k →ₐ[k] _) := by
    intro φ
    ext p
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    have e : (aeval (F φ) : MvPolynomial ι k →ₐ[k] Ω) p = φ (aeval ye p) := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [e]
    exact map_eq_zero φ
  have hy : eval_eq_zero_of_mapped_theta_vanishing k y = eval_eq_zero_of_mapped_theta_vanishing k (F ((adjoin k (Set.range y)).val)) := by
    rfl
  have hrange : {y' | ∃ τ : Ω ≃ₐ[k] Ω, y' = τ ∘ y} = Set.range F := by
    ext y'
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨(τ : Ω →ₐ[k] Ω).comp (adjoin k (Set.range y)).val, rfl⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨τ, hτ⟩ := algebraic_adjoin_of_dimension_gap (y := y) (y' := F φ) (by rw [hy, exists_det_difference_representation, exists_det_difference_representation])
      exact ⟨τ, hτ.symm⟩
  rw [hrange, Set.ncard_range_of_injective hinj]
  exact AlgHom.natCard_of_splits k _ Ω (fun _ => IsAlgClosed.splits _)
theorem linear_independent_over_adjoin_1 {σ : Type} (t : σ → Ω) (ht : AlgebraicIndependent k t)
    (E : IntermediateField k Ω) [FiniteDimensional k E] {κ : Type} [Fintype κ] (b : κ → E)
    (hb : LinearIndependent k b) :
    LinearIndependent (adjoin k (Set.range t)) (fun i => (b i : Ω)) := by
  classical
  open scoped IntermediateField.algebraAdjoinAdjoin in
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range t))]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hE : AlgebraicIndependent E t := ht.extendScalars E
  have hmem : ∀ j, ∃ P : MvPolynomial σ k, aeval t P = (g j : Ω) := by
    intro j
    have : (g j : Ω) ∈ (aeval t : MvPolynomial σ k →ₐ[k] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (g j).2
    exact this
  choose P hP using hmem
  let Q : MvPolynomial σ E := ∑ j, C (b j) * (P j).map (algebraMap k E)
  have hQ : aeval t Q = 0 := by
    simp only [Q, map_sum, map_mul, aeval_C, aeval_map_algebraMap, hP]
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  have h_ne_zero_368 : Q = 0 := hE.eq_zero_of_aeval_eq_zero Q hQ
  have hc : ∀ m, (P i).coeff m = 0 := by
    intro m
    have h1 := congrArg (fun p : MvPolynomial σ E => p.coeff m) h_ne_zero_368
    simp only [Q, coeff_sum, coeff_C_mul, coeff_map] at h1
    have h_loc_21736 : ∑ x, b x * algebraMap k E ((P x).coeff m) = 0 := by rw [h1]; rfl
    have h2 := Fintype.linearIndependent_iff.1 hb (fun j => (P j).coeff m) (by
      rw [← h_loc_21736]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm])
    exact h2 i
  have hPi : P i = 0 := MvPolynomial.ext _ _ (by simpa using hc)
  apply Subtype.ext
  rw [← hP i, hPi, map_zero]
  rfl

theorem integral_over_basis_adjoin (L : Finset Ω) : ∃ B : Set Ω, B ⊆ (L : Set Ω) ∧
    AlgebraicIndependent k (Subtype.val : B → Ω) ∧
    ∀ x ∈ (L : Set Ω), IsIntegral (adjoin k (Set.range (Subtype.val : B → Ω))) x := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis (L : Set Ω)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨B, h2, h1, fun x hx => ?_⟩
  rw [Subtype.range_coe]
  exact (IntermediateField.isAlgebraic_adjoin_iff.2 (h3 x hx)).isIntegral

theorem finrank_le_mul_relative_degree (L : Finset Ω) : ∃ N, 0 < N ∧ ∀ E : IntermediateField k Ω, FiniteDimensional k E →
    Algebra.IsSeparable k E → Module.finrank k E ≤ N * (adjoin k (L : Set Ω)).relfinrank (adjoin k (L : Set Ω) ⊔ E) := by
  classical
  obtain ⟨B, h_loc_12207, h_arg_3249, hBint⟩ := integral_over_basis_adjoin (k := k) L
  have h_mem_821 : adjoin k (Set.range (Subtype.val : B → Ω)) ≤ adjoin k (L : Set Ω) :=
    adjoin.mono _ _ _ (by rw [Subtype.range_coe]; exact h_loc_12207)
  have h_finite_58 : FiniteDimensional (adjoin k (Set.range (Subtype.val : B → Ω))) (extendScalars h_mem_821) := by
    rw [extendScalars_adjoin]
    exact finiteDimensional_adjoin hBint
  refine ⟨(adjoin k (Set.range (Subtype.val : B → Ω))).relfinrank (adjoin k (L : Set Ω)), ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h_mem_821]
    exact Module.finrank_pos
  intro E hE _
  have h_le_5627 : adjoin k (L : Set Ω) ≤ adjoin k (L : Set Ω) ⊔ E := le_sup_left
  have h_finite_108 : FiniteDimensional (adjoin k (L : Set Ω)) (extendScalars h_le_5627) := by
    have heq : extendScalars h_le_5627 = adjoin (adjoin k (L : Set Ω)) (E : Set Ω) :=
      restrictScalars_injective k (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, adjoin_self])
    rw [heq]
    refine Module.rank_lt_aleph0_iff.1 ?_
    exact lt_of_le_of_lt (adjoin_rank_le_of_isAlgebraic _ E (Or.inr inferInstance))
      (Module.rank_lt_aleph0 k E)
  have h_loc_3323 := h_mem_821.trans h_le_5627
  have h_finite_107 : FiniteDimensional (adjoin k (Set.range (Subtype.val : B → Ω))) (extendScalars h_loc_3323) := by
    refine Module.rank_lt_aleph0_iff.1 ?_
    rw [← relrank_eq_rank_of_le, ← relrank_mul_relrank h_mem_821 h_le_5627,
      relrank_eq_rank_of_le, relrank_eq_rank_of_le]
    exact Cardinal.mul_lt_aleph0 (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)
  rw [relfinrank_mul_relfinrank h_mem_821 h_le_5627, relfinrank_eq_finrank_of_le h_loc_3323]
  let b := Module.finBasis k E
  have hli := linear_independent_over_adjoin_1 (Subtype.val : B → Ω) h_arg_3249 E b b.linearIndependent
  let v : Fin (Module.finrank k E) → extendScalars h_loc_3323 :=
    fun i => ⟨b i, (le_sup_right : E ≤ adjoin k (L : Set Ω) ⊔ E) (b i).2⟩
  have wed_100 : LinearIndependent (adjoin k (Set.range (Subtype.val : B → Ω))) v :=
    LinearIndependent.of_comp (extendScalars h_loc_3323).val.toLinearMap hli
  simpa using wed_100.fintype_card_le_finrank
theorem automorphism_pow_fix (G : IntermediateField k Ω) (τ : G ≃ₐ[k] G) (y : G) (h : τ y = y)
    (n : ℕ) : (τ ^ n) y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem galois_finrank_cast_ne_zero (M G : IntermediateField k Ω) [FiniteDimensional k G] [IsGalois k G] [IsGalois k M] (s : Set Ω)
    (hG : G = M ⊔ adjoin k s) (hM : ((Module.finrank k M : ℕ) : k) ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → (p : k) = 0 → ∀ x ∈ s, (minpoly M x).natDegree < p) : ((Module.finrank k G : ℕ) : k) ≠ 0 := by
  classical
  intro h0
  have hchar : CharP k (ringChar k) := ringChar.charP k
  have hdvd : ringChar k ∣ Module.finrank k G := (CharP.cast_eq_zero_iff k (ringChar k) _).1 h0
  have h_loc_5358 : M ≤ G := hG ▸ le_sup_left
  have hsG : ∀ x ∈ s, x ∈ G := fun x hx => hG ▸ (le_sup_right : adjoin k s ≤ M ⊔ adjoin k s) (subset_adjoin k s hx)
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  swap
  · rw [hp, zero_dvd_iff] at hdvd
    exact (Module.finrank_pos (R := k) (M := G)).ne' hdvd
  set p := ringChar k with h_loc_5588
  have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
  have hMp : ¬ p ∣ Module.finrank k M := fun h => hM ((CharP.cast_eq_zero_iff k p _).2 h)
  let M' : IntermediateField k G := restrict h_loc_5358
  have hM' : Module.finrank k M' = Module.finrank k M :=
    (restrictAlgEquiv h_loc_5358).toLinearEquiv.finrank_eq.symm
  have h_le_893 : Module.finrank k M' * Module.finrank M' G = Module.finrank k G :=
    Module.finrank_mul_finrank k M' G
  have h_mem_880 : p ∣ Nat.card (fixingSubgroup M') := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    rw [← h_le_893, hM'] at hdvd
    exact ((Nat.Prime.dvd_mul hp).1 hdvd).resolve_left hMp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h_loc_2974, h_le_6533⟩ := exists_prime_orderOf_dvd_card' p h_mem_880
  have hσ : orderOf (h_loc_2974 : G ≃ₐ[k] G) = p := by rw [← h_le_6533]; exact Subgroup.orderOf_coe h_loc_2974
  have h_mem_1472 : ∀ y ∈ M', (h_loc_2974 : G ≃ₐ[k] G) y = y := fun y hy => (mem_fixingSubgroup_iff _ _).1 h_loc_2974.2 y hy
  generalize (h_loc_2974 : G ≃ₐ[k] G) = σ at hσ h_mem_1472
  have homogeneous_component_mem_move : ∃ x, ∃ hx : x ∈ s, σ ⟨x, hsG x hx⟩ ≠ ⟨x, hsG x hx⟩ := by
    by_contra hcon
    push Not at hcon
    have hstab : ∀ y : G, σ y = y → y ∈ fixedField (Subgroup.zpowers σ) := by
      intro y hy
      rw [mem_fixedField_iff]
      intro f hf
      have h1 : σ ∈ MulAction.stabilizer (G ≃ₐ[k] G) y := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hy
      have h2 := (Subgroup.zpowers_le.2 h1) hf
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h2
      exact h2
    have hT : M' ⊔ adjoin k (Subtype.val ⁻¹' s : Set G) = ⊤ := by
      apply lift_injective
      rw [lift_sup, lift_restrict, lift_adjoin, lift_top, Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hsG x hx⟩, rfl⟩)]
      exact hG.symm
    have hF : fixedField (Subgroup.zpowers σ) = ⊤ := by
      rw [eq_top_iff, ← hT]
      refine sup_le (fun y hy => hstab y (h_mem_1472 y hy)) ?_
      rw [adjoin_le_iff]
      intro y hy
      exact hstab y (hcon y.1 hy)
    have hz : Subgroup.zpowers σ = ⊥ := by
      rw [← fixingSubgroup_fixedField (Subgroup.zpowers σ), hF, ← fixedField_bot,
        fixingSubgroup_fixedField]
    rw [Subgroup.zpowers_eq_bot] at hz
    rw [hz, orderOf_one] at hσ
    exact hp.one_lt.ne hσ
  obtain ⟨x, hx, hxm⟩ := homogeneous_component_mem_move
  set h_loc_23127 : G := ⟨x, hsG x hx⟩ with h_loc_22605
  have hint : IsIntegral M x := by
    have h1 : IsIntegral k h_loc_23127 := Algebra.IsIntegral.isIntegral h_loc_23127
    have h2 : IsIntegral k x := h1.map G.val
    exact h2.tower_top
  have tan_101 : minpoly M x ≠ 0 := minpoly.ne_zero hint
  let incl : M →+* G := (inclusion h_loc_5358).toRingHom
  have h_loc_24636 : ∀ m : M, incl m ∈ M' := fun m => (mem_restrict h_loc_5358 (incl m)).2 m.2
  have hQ : ((minpoly M x).map incl).map (G.val : G →+* Ω) = (minpoly M x).map (algebraMap M Ω) := by
    rw [Polynomial.map_map]; rfl
  have h_loc_961 : ((minpoly M x).map incl).eval h_loc_23127 = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := (G.val : G →+* Ω)) h_loc_23127
    rw [hQ] at h1
    change _ = (0 : Ω)
    have h3 : (G.val : G →+* Ω) h_loc_23127 = x := rfl
    rw [h3, Polynomial.eval_map_algebraMap, minpoly.aeval] at h1
    exact h1.symm
  have scaled_root_bound : ∀ n : ℕ, (((σ ^ n) h_loc_23127 : G) : Ω) ∈ ((minpoly M x).map (algebraMap M Ω)).roots := by
    intro n
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero tan_101), Polynomial.IsRoot, ← hQ]
    have h1 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := (G.val : G →+* Ω)) ((σ ^ n) h_loc_23127)
    have hfix : ((minpoly M x).map incl).map ((σ ^ n : G ≃ₐ[k] G) : G →+* G) = (minpoly M x).map incl := by
      rw [Polynomial.map_map]
      congr 1
      ext m
      exact congrArg Subtype.val (automorphism_pow_fix G σ (incl m) (h_mem_1472 _ (h_loc_24636 m)) n)
    have h2 := Polynomial.eval_map_apply (p := (minpoly M x).map incl) (f := ((σ ^ n : G ≃ₐ[k] G) : G →+* G)) h_loc_23127
    rw [hfix, h_loc_961, map_zero] at h2
    have h4 : ((minpoly M x).map incl).eval ((σ ^ n) h_loc_23127) = 0 := h2
    rw [h4, map_zero] at h1
    exact h1
  have h_loc_14071 : ∀ m : ℕ, 0 < m → m < p → (σ ^ m) h_loc_23127 ≠ h_loc_23127 := by
    intro m hm0 hmp hfx
    obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.coprime_of_lt_prime hm0.ne' hmp hp).symm hp.one_lt
    apply hxm
    have h1 : σ = (σ ^ m) ^ a := by
      rw [← pow_mul, ← pow_mod_orderOf, hσ, ha, pow_one]
    rw [h1]
    exact automorphism_pow_fix G (σ ^ m) h_loc_23127 hfx a
  have hinj : Function.Injective (fun i : Fin p => (((σ ^ (i : ℕ)) h_loc_23127 : G) : Ω)) := by
    have key : ∀ i j : Fin p, (i : ℕ) < j → (((σ ^ (i : ℕ)) h_loc_23127 : G) : Ω) ≠ (((σ ^ (j : ℕ)) h_loc_23127 : G) : Ω) := by
      intro i j hij he
      have lie_bracket_eq_zero_of_ne : (σ ^ (i : ℕ)) h_loc_23127 = (σ ^ (i : ℕ)) ((σ ^ ((j : ℕ) - i)) h_loc_23127) := by
        rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
        exact Subtype.val_injective he
      exact h_loc_14071 ((j : ℕ) - i) (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le _ _) j.2)
        ((σ ^ (i : ℕ)).injective lie_bracket_eq_zero_of_ne).symm
    intro i j he
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd he (key i j h)
    · exact Fin.ext h
    · exact absurd he.symm (key j i h)
  have hcard : p ≤ (minpoly M x).natDegree := by
    have h1 : (Finset.univ.image (fun i : Fin p => (((σ ^ (i : ℕ)) h_loc_23127 : G) : Ω))).card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have h2 : Finset.univ.image (fun i : Fin p => (((σ ^ (i : ℕ)) h_loc_23127 : G) : Ω)) ⊆
        ((minpoly M x).map (algebraMap M Ω)).roots.toFinset := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Multiset.mem_toFinset.2 (scaled_root_bound i)
    calc p = _ := h1.symm
      _ ≤ _ := Finset.card_le_card h2
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = _ := Polynomial.natDegree_map _
  exact absurd (hs p hp hp0 x hx) (not_lt.2 hcard)
theorem exists_index_of_distinct_coordinates [Infinite k] [Fintype ι] (s : Set (ι → Ω)) (hs : s.Finite) :
    ∃ c : ι → k, s.InjOn fun y => ∑ i, c i • y i := by
  classical
  let T : Set ((ι → Ω) × (ι → Ω)) := {p | p ∈ s ×ˢ s ∧ p.1 ≠ p.2}
  have : Finite T := ((hs.prod hs).subset (fun p hp => hp.1)).to_subtype
  let L : (ι → Ω) → (ι → k) →ₗ[k] Ω := fun d => ∑ i, (LinearMap.proj i).smulRight (d i)
  have hL : ∀ d c, L d c = ∑ i, c i • d i := by
    intro d c
    simp [L, LinearMap.sum_apply]
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ p : T, (LinearMap.ker (L (p.1.1 - p.1.2)) : Set (ι → k)) := by
    by_contra h
    push Not at h
    obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
      (p := fun p : T => LinearMap.ker (L (p.1.1 - p.1.2))) (Set.eq_univ_of_forall h)
    obtain ⟨j, hj⟩ : ∃ j, p.1.1 j - p.1.2 j ≠ 0 := by
      by_contra h'
      push Not at h'
      exact p.2.2 (funext fun j => sub_eq_zero.mp (h' j))
    have hm : (Pi.single j 1 : ι → k) ∈ LinearMap.ker (L (p.1.1 - p.1.2)) := by
      rw [hp]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at hm
    simp [Pi.single_apply, ite_smul] at hm
    exact hj (by simpa using hm)
  refine ⟨c, fun y hy y' hy' h => ?_⟩
  by_contra eva_108
  apply hc
  simp only [Set.mem_iUnion]
  refine ⟨⟨(y, y'), ⟨Set.mk_mem_prod hy hy', eva_108⟩⟩, ?_⟩
  show L (y - y') c = 0
  rw [hL]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h
theorem coordinates_integral_over_evaluations [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k)
    (hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y (u a))))
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) (c : ι → k) :
    IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (∑ i, c i • y i) ∧
    (minpoly (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (∑ i, c i • y i)).natDegree ≤
      (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) := by
  set S := Set.range fun a => aeval y (u a) with hS
  set A := Algebra.adjoin k S with hA
  set F := adjoin k S with hF
  have hAF : A ≤ F.toSubalgebra := algebra_adjoin_le_adjoin k S
  let _ : Algebra A F := (Subalgebra.inclusion hAF).toRingHom.toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 (fun a b h => by
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this)
  have : IsFractionRing A F := IsFractionRing.of_field A F (fun z => by
    obtain ⟨r, hr, s, hs, h⟩ := mem_adjoin_iff_div.1 z.2
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact h)
  have := hn
  have hθ : IsIntegral A (∑ i, c i • y i) := by
    refine IsIntegral.sum _ (fun i _ => ?_)
    rw [Algebra.smul_def]
    have : algebraMap k Ω (c i) = algebraMap A Ω (algebraMap k A (c i)) := rfl
    rw [this]
    exact (isIntegral_algebraMap).mul (hi i)
  refine ⟨hθ, ?_⟩
  have stable_subspace_of_commuting_span := minpoly.isIntegrallyClosed_eq_field_fractions' F hθ
  rw [← (minpoly.monic hθ).natDegree_map (algebraMap A F), ← stable_subspace_of_commuting_span]
  have hyL : ∀ a, aeval y (u a) ∈ adjoin k (Set.range y) := by
    intro a
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨u a, rfl⟩
  have h : F ≤ adjoin k (Set.range y) := by
    rw [hF, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hyL a
  set M := IntermediateField.adjoin F (Set.range y) with hM
  have h_loc_23854 : extendScalars h = M := by
    apply le_antisymm
    · intro x hx
      have hle : adjoin k (Set.range y) ≤ M.restrictScalars k := by
        rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin F _ ⟨i, rfl⟩
      exact hle hx
    · rw [hM, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨i, rfl⟩
  rw [relfinrank_eq_finrank_of_le h, h_loc_23854]
  have : Finite (Set.range y) := Set.finite_range y
  have : FiniteDimensional F M := finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact (hi i).tower_top)
  have h_mem_1921 : (∑ i, c i • y i) ∈ M := by
    have : (∑ i, c i • y i) ∈ (M.restrictScalars k).toSubalgebra :=
      Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem (M.restrictScalars k).toSubalgebra
        (show y i ∈ (M.restrictScalars k).toSubalgebra from subset_adjoin F (Set.range y) (Set.mem_range_self i)) (c i)
    exact this
  have := minpoly.algebraMap_eq (A := F) (B := M) (B' := Ω) Subtype.val_injective ⟨_, h_mem_1921⟩
  rw [show algebraMap M Ω ⟨_, h_mem_1921⟩ = ∑ i, c i • y i from rfl] at this
  rw [this]
  have : Module.Free F M := Module.Free.of_divisionRing F M
  exact minpoly.natDegree_le _

theorem monic_relation_linear_combination_specialization [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k) (c : ι → k)
    (p : Polynomial (Algebra.adjoin k (Set.range fun a => aeval y (u a)))) (hp : p.Monic)
    (h0 : Polynomial.aeval (∑ i, c i • y i) p = 0) (K : Type) [Field K] [Algebra k K] (z : σ → K) :
    ∃ R : Polynomial K, R.Monic ∧ R.natDegree = p.natDegree ∧ ∀ y' : ι → K, eval_eq_zero_of_mapped_theta_vanishing k y ≤ eval_eq_zero_of_mapped_theta_vanishing k y' →
      (∀ a, aeval y' (u a) = z a) → Polynomial.aeval (∑ i, c i • y' i) R = 0 := by
  have hg : ∀ j, ∃ g : MvPolynomial σ k, aeval (fun a => aeval y (u a)) g = (p.coeff j : Ω) := by
    intro j
    have : (p.coeff j : Ω) ∈ (aeval (R := k) (fun a => aeval y (u a))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨g, hg⟩ := this
    exact ⟨g, hg⟩
  choose g hg using hg
  set d := p.natDegree with hd
  set L : MvPolynomial ι k := ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i with hL
  have h_loc_16413 : ∀ {T : Type} [Field T] [Algebra k T] (w : ι → T), aeval w L = ∑ i, c i • w i := by
    intro T _ _ w
    simp [hL, Algebra.smul_def]
  set Q : MvPolynomial ι k := L ^ d + ∑ j : Fin d, bind₁ u (g j) * L ^ (j : ℕ) with hQ
  have hQe : ∀ {T : Type} [Field T] [Algebra k T] (w : ι → T), aeval w Q =
      (∑ i, c i • w i) ^ d + ∑ j : Fin d, aeval (fun a => aeval w (u a)) (g j) * (∑ i, c i • w i) ^ (j : ℕ) := by
    intro T _ _ w
    simp only [hQ, map_add, map_sum, map_mul, map_pow, aeval_bind₁, h_loc_16413]
  have h_ne_zero_775 : Q ∈ eval_eq_zero_of_mapped_theta_vanishing k y := by
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, hQe]
    rw [← h0]
    conv_rhs => rw [hp.as_sum]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hg]
    rw [← Fin.sum_univ_eq_sum_range (fun j => algebraMap _ Ω (p.coeff j) * (∑ i, c i • y i) ^ j) d]
    rfl
  have hei_109 : (∑ j : Fin d, Polynomial.C (aeval z (g j)) * Polynomial.X ^ (j : ℕ)).degree < (d : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt _
  refine ⟨Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (aeval z (g j)) * Polynomial.X ^ (j : ℕ),
    Polynomial.monic_X_pow_add hei_109, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · intro y' hy' hz
    have h1 := hy' h_ne_zero_775
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, hQe] at h1
    have hz' : (fun a => aeval y' (u a)) = z := funext hz
    rw [hz'] at h1
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h1

theorem integral_adjoin_transfer_1 [Infinite k] [Fintype ι] {σ : Type} (y : ι → Ω) (u : σ → MvPolynomial ι k)
    (hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y (u a))))
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) (K : Type) [Field K] [Algebra k K]
    (z : σ → K) : {y' : ι → K | eval_eq_zero_of_mapped_theta_vanishing k y ≤ eval_eq_zero_of_mapped_theta_vanishing k y' ∧ ∀ a, aeval y' (u a) = z a}.encard ≤
      ((adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) : ℕ) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set n := (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) with hn'
  obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have htf : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by rw [htc]; rfl)
  obtain ⟨c, hc⟩ := exists_index_of_distinct_coordinates (k := k) t htf
  obtain ⟨hθ, exists_weighted_homogeneous_monic_relation⟩ := coordinates_integral_over_evaluations y u hn hi c
  obtain ⟨R, h_le_8075, h_loc_13445, hR⟩ := monic_relation_linear_combination_specialization y u c _ (minpoly.monic hθ) (minpoly.aeval _ _) K z
  have hlo_118 : R ≠ 0 := h_le_8075.ne_zero
  have hle : t.ncard ≤ (↑R.roots.toFinset : Set K).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun w => ∑ i, c i • w i) ?_ hc (Finset.finite_toSet _)
    intro w hw
    have hw' := polynomial_criterion_of_level_bounds hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hlo_118, Polynomial.IsRoot.def,
      ← Polynomial.coe_aeval_eq_eval]
    exact hR w hw'.1 hw'.2
  rw [Set.ncard_coe_finset] at hle
  have h2 := (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  have h3 : (t.ncard : ℕ∞) = n + 1 := by rw [htf.cast_ncard_eq, htc]
  have h4 : t.ncard = n + 1 := by exact_mod_cast h3
  omega

theorem polynomial_eval_valuation_congruence {κ : Type} [Field κ] [Algebra κ Ω] (O : ValuationSubring Ω) (hO : Over κ O)
    {σ : Type} (w x : σ → Ω) (hw : ∀ j, O.valuation (w j) ≤ 1) (hx : ∀ j, O.valuation (x j) ≤ 1)
    (hwx : ∀ j, O.valuation (w j - x j) < 1) (P : MvPolynomial σ κ) :
    O.valuation (aeval w P) ≤ 1 ∧ O.valuation (aeval x P) ≤ 1 ∧
      O.valuation (aeval w P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : O.valuation (algebraMap κ Ω a) ≤ 1 := (O.valuation_le_one_iff _).2 (hO a)
    rw [aeval_C, aeval_C, sub_self, map_zero]
    exact ⟨h1, h1, zero_lt_one⟩
  | add p q hp hq =>
    have e1 : aeval w (p + q) = aeval w p + aeval w q := map_add _ _ _
    have e2 : aeval x (p + q) = aeval x p + aeval x q := map_add _ _ _
    rw [e1, e2]
    refine ⟨(O.valuation.map_add _ _).trans (max_le hp.1 hq.1),
      (O.valuation.map_add _ _).trans (max_le hp.2.1 hq.2.1), ?_⟩
    rw [add_sub_add_comm]
    exact O.valuation.map_add_lt hp.2.2 hq.2.2
  | mul_X p j hp =>
    have e1 : aeval w (p * X j) = aeval w p * w j := by rw [map_mul, aeval_X]
    have e2 : aeval x (p * X j) = aeval x p * x j := by rw [map_mul, aeval_X]
    rw [e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' hp.1 (hw j)
    · rw [map_mul]; exact mul_le_one' hp.2.1 (hx j)
    · have : aeval w p * w j - aeval x p * x j =
          (aeval w p - aeval x p) * w j + aeval x p * (w j - x j) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hw j)) hp.2.2
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp.2.1) (hwx j)

theorem aeval_homogeneous_mul_1 {κ : Type} [Field κ] [Algebra κ Ω] {σ : Type} (H : MvPolynomial σ κ) (n : ℕ)
    (hH : H.IsHomogeneous n) (l : Ω) (w : σ → Ω) :
    aeval (fun j => l * w j) H = l ^ n * aeval w H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e.degree = n := by
    have := hH (mem_support_iff.mp he)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hp : (e.prod fun _ b => l ^ b) = l ^ e.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  simp only [mul_pow]
  rw [Finsupp.prod_mul, hp, hd]
  ring

theorem leading_component_valuation_bound (Ψ : IntermediateField k Ω) {σ : Type} (t : σ → Ω) (F : MvPolynomial σ Ψ)
    (hF : aeval t F = 0) (x : σ → Ψ) (hx : eval x (homogeneousComponent F.totalDegree F) ≠ 0)
    (O : ValuationSubring Ω) (hO : Over Ψ O) (l : Ω) (B : O.ValueGroup) (hB : 1 ≤ B)
    (h : ∀ j, O.valuation (t j - algebraMap Ψ Ω (x j) * l) ≤ B) : O.valuation l ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  have level_ne_one : 1 < O.valuation l := lt_of_le_of_lt hB hlt
  have hlo_200 : l ≠ 0 := by
    rintro rfl
    rw [map_zero] at level_ne_one
    exact absurd level_ne_one (not_lt.2 zero_le)
  have height_cons_one_le_sum : O.valuation l ≠ 0 := ne_of_gt (lt_trans zero_lt_one level_ne_one)
  set w : σ → Ω := fun j => t j / l with h_arg_482
  have hlo_166 : t = fun j => l * w j := by
    funext j
    simp only [w]
    rw [mul_div_cancel₀ _ hlo_200]
  have h_loc_13692 : ∀ j, O.valuation (algebraMap Ψ Ω (x j)) ≤ 1 := fun j => (O.valuation_le_one_iff _).2 (hO (x j))
  have hwx : ∀ j, O.valuation (w j - algebraMap Ψ Ω (x j)) < 1 := by
    intro j
    have e : w j - algebraMap Ψ Ω (x j) = (t j - algebraMap Ψ Ω (x j) * l) / l := by
      simp only [w]
      field_simp
    rw [e, map_div₀]
    exact (div_lt_one₀ (lt_trans zero_lt_one level_ne_one)).2 (lt_of_le_of_lt (h j) hlt)
  have h_loc_8144 : ∀ j, O.valuation (w j) ≤ 1 := by
    intro j
    have e : w j = (w j - algebraMap Ψ Ω (x j)) + algebraMap Ψ Ω (x j) := by ring
    rw [e]
    exact (O.valuation.map_add _ _).trans (max_le (hwx j).le (h_loc_13692 j))
  have hc := polynomial_eval_valuation_congruence O hO w (fun j => algebraMap Ψ Ω (x j)) h_loc_8144 h_loc_13692 hwx
  have hF' : aeval (fun j => l * w j) F = 0 := by rw [← hlo_166]; exact hF
  rw [← sum_homogeneousComponent F, map_sum] at hF'
  have hsum : ∑ i ∈ Finset.range (F.totalDegree + 1), l ^ i * aeval w (homogeneousComponent i F) = 0 := by
    rw [← hF']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_homogeneous_mul_1 _ i (homogeneousComponent_isHomogeneous i F)]
  rw [Finset.sum_range_succ] at hsum
  have hei_109 : O.valuation (∑ i ∈ Finset.range F.totalDegree, l ^ i * aeval w (homogeneousComponent i F)) <
      O.valuation l ^ F.totalDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ height_cons_one_le_sum) fun i hi => ?_
    rw [map_mul, map_pow]
    calc O.valuation l ^ i * O.valuation (aeval w (homogeneousComponent i F)) ≤ O.valuation l ^ i :=
          mul_le_of_le_one_right' (hc (homogeneousComponent i F)).1
      _ < O.valuation l ^ F.totalDegree := pow_lt_pow_right₀ level_ne_one (Finset.mem_range.1 hi)
  have htop : O.valuation (aeval w (homogeneousComponent F.totalDegree F)) < 1 := by
    have e : l ^ F.totalDegree * aeval w (homogeneousComponent F.totalDegree F) =
        -(∑ i ∈ Finset.range F.totalDegree, l ^ i * aeval w (homogeneousComponent i F)) := by
      linear_combination hsum
    rw [← Valuation.map_neg, ← e, map_mul, map_pow] at hei_109
    by_contra hh
    rw [not_lt] at hh
    exact absurd hei_109 (not_lt.2 (le_mul_of_one_le_right' hh))
  set g := algebraMap Ψ Ω (eval x (homogeneousComponent F.totalDegree F)) with hg
  have hgx : aeval (fun j => algebraMap Ψ Ω (x j)) (homogeneousComponent F.totalDegree F) = g :=
    MvPolynomial.aeval_algebraMap_apply Ω x _
  have hg0 : g ≠ 0 := by
    rw [hg]; exact (map_ne_zero _).2 hx
  have hg1 : O.valuation g = 1 := by
    have h1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
    have h2 : O.valuation g⁻¹ ≤ 1 := by
      rw [O.valuation_le_one_iff, hg, ← map_inv₀]
      exact hO _
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = O.valuation (g * g⁻¹) := by rw [mul_inv_cancel₀ hg0, map_one]
      _ = O.valuation g * O.valuation g⁻¹ := map_mul _ _ _
      _ ≤ O.valuation g := mul_le_of_le_one_right' h2
  have hd := (hc (homogeneousComponent F.totalDegree F)).2.2
  rw [hgx] at hd
  have e2 : aeval w (homogeneousComponent F.totalDegree F) =
      g + (aeval w (homogeneousComponent F.totalDegree F) - g) := by ring
  rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [hg1]; exact hd), hg1] at htop
  exact lt_irrefl _ htop

theorem sup_coordinate_valuation_le_1 {σ : Type} [Fintype σ] (m : ℕ) (t : σ → Ω) (hσ : Fintype.card σ ≤ m) :
    ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) := by
  classical
  let e : σ ↪ Fin m := (Fintype.equivFin σ).toEmbedding.trans (Fin.castLEEmb hσ)
  refine ⟨Function.extend e t 0, fun a => ?_, fun O => ?_⟩
  · by_cases ha : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [e.injective.extend_apply]
      exact Submodule.subset_span (Set.mem_range_self i)
    · rw [Function.extend_apply' _ _ _ ha]
      exact Submodule.zero_mem _
  · refine le_max_of_le_right ?_
    unfold sup_coordinate_valuation
    refine Finset.sup_le fun i _ => ?_
    have e1 : t i = Function.extend e t 0 (e i) := (e.injective.extend_apply _ _ _).symm
    rw [e1]
    exact Finset.le_sup (f := fun a => O.valuation (Function.extend e t 0 a)) (Finset.mem_univ _)

theorem exists_bounded_coordinate_family_3 [Infinite k] (Ψ : IntermediateField k Ω) (L : IntermediateField Ψ Ω) (m : ℕ)
    (hL : Algebra.trdeg Ψ L ≤ m) (n : ℕ) : ∀ (σ : Type) [Fintype σ] (t : σ → Ω), Fintype.card σ ≤ n →
    (∀ i, t i ∈ L) → ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) := by
  induction n with
  | zero =>
    intro σ _ t hσ _
    obtain ⟨u, hu, hb⟩ := sup_coordinate_valuation_le_1 (k := k) m t (hσ.trans (Nat.zero_le _))
    exact ⟨u, hu, fun O _ => hb O⟩
  | succ n ih =>
    intro σ _ t hσ h_le_2284
    classical
    by_cases eval2_smul_of_is_homogeneous : Fintype.card σ ≤ m
    · obtain ⟨u, hu, hb⟩ := sup_coordinate_valuation_le_1 (k := k) m t eval2_smul_of_is_homogeneous
      exact ⟨u, hu, fun O _ => hb O⟩
    rw [not_le] at eval2_smul_of_is_homogeneous
    have h_linIndep_45 : ¬ AlgebraicIndependent Ψ t := by
      intro hind
      have h2 : AlgebraicIndependent Ψ (fun i => (⟨t i, h_le_2284 i⟩ : L)) :=
        (AlgHom.algebraicIndependent_iff L.val Subtype.val_injective).1 hind
      have h3 := h2.cardinalMk_le_trdeg
      rw [Cardinal.mk_fintype] at h3
      have h4 : (Fintype.card σ : Cardinal) ≤ (m : Cardinal) := h3.trans hL
      exact absurd (by exact_mod_cast h4) (not_le.2 eval2_smul_of_is_homogeneous)
    rw [algebraicIndependent_iff] at h_linIndep_45
    push Not at h_linIndep_45
    obtain ⟨F, hF0, hF⟩ := h_linIndep_45
    have hne_106 : homogeneousComponent F.totalDegree F ≠ 0 := by
      obtain ⟨e, he, hde⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF)
        (fun s => s.sum fun _ e => e)
      intro h0
      have h5 : (homogeneousComponent F.totalDegree F).coeff e = (0 : MvPolynomial σ Ψ).coeff e := by rw [h0]
      have exists_weighted_homogeneous_monic_relation : e.degree = F.totalDegree := by
        unfold MvPolynomial.totalDegree
        rw [hde]
        rfl
      simp only [coeff_homogeneousComponent, exists_weighted_homogeneous_monic_relation, ↓reduceIte] at h5
      exact (mem_support_iff.1 he) (by simpa using h5)
    have hc : ∃ c : σ → k, eval (fun i => algebraMap k Ψ (c i)) (homogeneousComponent F.totalDegree F) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hne_106
      refine funext_set (fun _ => Set.range (algebraMap k Ψ))
        (fun _ => Set.infinite_range_of_injective (algebraMap k Ψ).injective) fun y hy => ?_
      choose c hc using fun i => Set.mem_univ_pi.1 hy i
      have hy' : y = fun i => algebraMap k Ψ (c i) := funext fun i => (hc i).symm
      rw [hy', hno c, map_zero]
    obtain ⟨c, hc⟩ := hc
    have mul_vec_mem_kernel : ∃ i0, c i0 ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hc
      have hz : (fun i => algebraMap k Ψ (c i)) = fun _ => 0 := funext fun i => by rw [hno i, map_zero]
      rw [hz, eval_zero', constantCoeff_eq, coeff_homogeneousComponent]
      by_cases hd : F.totalDegree = 0
      · exfalso
        have h_mem_2065 := totalDegree_eq_zero_iff_eq_C.1 hd
        rw [h_mem_2065, aeval_C, map_eq_zero] at hF0
        exact hF (h_mem_2065.trans (by rw [hF0, C_0]))
      · rw [ite_eq_right_iff]
        intro abv_100
        exact absurd (by rw [← abv_100, map_zero]) hd
    obtain ⟨i0, mul_vec_mem_kernel⟩ := mul_vec_mem_kernel
    have eva_108 : algebraMap k Ω (c i0) ≠ 0 := (map_ne_zero _).2 mul_vec_mem_kernel
    have h_le_3510 : ∀ a : k, algebraMap k Ω a ∈ L := fun a => by
      rw [IsScalarTower.algebraMap_apply k Ψ Ω]
      exact L.algebraMap_mem _
    set l := t i0 * (algebraMap k Ω (c i0))⁻¹ with hl
    let s : {j // j ≠ i0} → Ω := fun j => t j - algebraMap k Ω (c j) * l
    have hsL : ∀ j, s j ∈ L := fun j =>
      L.sub_mem (h_le_2284 j) (L.mul_mem (h_le_3510 _) (L.mul_mem (h_le_2284 i0) (L.inv_mem (h_le_3510 _))))
    have hcard : Fintype.card {j // j ≠ i0} ≤ n := by
      have := Fintype.card_subtype_lt (p := fun j => j ≠ i0) (x := i0) (by simp)
      omega
    obtain ⟨u, hu, hb⟩ := ih {j // j ≠ i0} s hcard hsL
    refine ⟨u, fun a => ?_, fun O hO => ?_⟩
    · refine Submodule.span_le.2 ?_ (hu a)
      rintro _ ⟨j, rfl⟩
      have e : s j = t j - (c j / c i0) • t i0 := by
        simp only [s, l, Algebra.smul_def, map_div₀]
        ring
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, rfl⟩))
    · have h_loc_6529 : ∀ a : k, O.valuation (algebraMap k Ω a) ≤ 1 := fun a => by
        rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
        exact hO _
      have h_le_4432 : ∀ j, O.valuation (t j - algebraMap k Ω (c j) * l) ≤ max 1 (sup_coordinate_valuation O u) := by
        intro j
        by_cases hj : j = i0
        · subst hj
          have e : t j - algebraMap k Ω (c j) * l = 0 := by
            rw [hl, mul_left_comm, mul_inv_cancel₀ eva_108, mul_one, sub_self]
          rw [e, map_zero]
          exact zero_le
        · exact (Finset.le_sup (f := fun j => O.valuation (s j)) (Finset.mem_univ ⟨j, hj⟩)).trans (hb O hO)
      have hle_127 : O.valuation l ≤ max 1 (sup_coordinate_valuation O u) := by
        refine leading_component_valuation_bound Ψ t F hF0 (fun i => algebraMap k Ψ (c i)) hc O hO l _ (le_max_left _ _)
          fun j => ?_
        rw [← IsScalarTower.algebraMap_apply k Ψ Ω]
        exact h_le_4432 j
      unfold sup_coordinate_valuation
      refine Finset.sup_le fun j _ => ?_
      have e : t j = (t j - algebraMap k Ω (c j) * l) + algebraMap k Ω (c j) * l := by ring
      rw [e]
      refine (O.valuation.map_add _ _).trans (max_le (h_le_4432 j) ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_left' (h_loc_6529 _)).trans hle_127
theorem exists_span_family_controlling_valuations [Infinite k] [Fintype ι] (Ψ : IntermediateField k Ω) (t : ι → Ω) {m : ℕ} (hm : trdeg_of_independent_coordinate_polynomials Ψ (Set.range t) = m) :
    ∃ u : Fin m → Ω, (∀ a, u a ∈ Submodule.span k (Set.range t)) ∧
      ∀ O : ValuationSubring Ω, Over Ψ O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) :=
  exists_bounded_coordinate_family_3 Ψ (adjoin Ψ (Set.range t)) m hm.le (Fintype.card ι) ι t le_rfl
    (fun i => subset_adjoin Ψ _ (Set.mem_range_self i))
theorem exists_coordinate_denominator_1 [Fintype ι] (O : ValuationSubring Ω) (u : ι → Ω) (x : Ω) (e : ℕ)
    (h : O.valuation x ≤ max 1 (sup_coordinate_valuation O u) ^ e) : ∃ w : Ω, w ≠ 0 ∧ (w = 1 ∨ ∃ j, w = u j) ∧ x * (w ^ e)⁻¹ ∈ O := by
  classical
  by_cases h1 : sup_coordinate_valuation O u ≤ 1
  · refine ⟨1, one_ne_zero, Or.inl rfl, ?_⟩
    rw [max_eq_left h1, one_pow] at h
    simpa using (O.valuation_le_one_iff x).1 h
  · have h_loc_21736 : 1 < sup_coordinate_valuation O u := lt_of_not_ge h1
    have eva_108 : (Finset.univ : Finset ι).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      apply h1
      simp [sup_coordinate_valuation, hn]
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ eva_108 (fun i => O.valuation (u i))
    have wed_100 : sup_coordinate_valuation O u = O.valuation (u j) := hj
    have hpos : 0 < O.valuation (u j) := lt_trans zero_lt_one (wed_100 ▸ h_loc_21736)
    have h_loc_14599 : u j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpos
      exact lt_irrefl _ hpos
    refine ⟨u j, h_loc_14599, Or.inr ⟨j, rfl⟩, ?_⟩
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, map_pow]
    rw [max_eq_right h_loc_21736.le, wed_100] at h
    rw [mul_inv_le_iff₀ (pow_pos hpos e), one_mul]
    exact h

theorem scaled_polynomial_coeff_eq_aeval (u : ι → Ω) (P : MvPolynomial (Option ι) k) (d : ℕ) :
    ∃ c : MvPolynomial ι k, c.totalDegree ≤ d ∧
      (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) P).coeff d = aeval u c := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have exists_weighted_homogeneous_monic_relation : s.degree = s none + s.some.degree := by
      exact Finsupp.sum_option_index s (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)
    have height_bound_prod : (s.prod fun o n => (Polynomial.X * Polynomial.C (o.elim 1 u)) ^ n) =
        Polynomial.C (s.some.prod fun i n => u i ^ n) * Polynomial.X ^ s.degree := by
      rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [Option.elim_none, Option.elim_some, map_one, mul_one]
      have hX : (s.some.prod fun _ n => (Polynomial.X : Polynomial Ω) ^ n) = Polynomial.X ^ s.some.degree := by
        simp [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      have hm : (s.some.prod fun a n => (Polynomial.X * Polynomial.C (u a)) ^ n) =
          (s.some.prod fun _ n => (Polynomial.X : Polynomial Ω) ^ n) * s.some.prod fun a n => Polynomial.C (u a) ^ n := by
        rw [← Finsupp.prod_mul]
        simp only [mul_pow]
      rw [hm, hX, map_finsuppProd, exists_weighted_homogeneous_monic_relation, pow_add]
      simp only [map_pow]
      ring
    refine ⟨if s.degree = d then monomial s.some a else 0, ?_, ?_⟩
    · split_ifs with hs
      · refine (totalDegree_monomial_le _ _).trans ?_
        rw [← hs, exists_weighted_homogeneous_monic_relation]
        show s.some.degree ≤ _
        omega
      · simp
    · rw [aeval_monomial, height_bound_prod, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rw [aeval_monomial]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  | add p q hp hq =>
    obtain ⟨c1, h1, e1⟩ := hp
    obtain ⟨c2, h2, e2⟩ := hq
    refine ⟨c1 + c2, (totalDegree_add _ _).trans (max_le h1 h2), ?_⟩
    rw [map_add, Polynomial.coeff_add, e1, e2, map_add]


theorem rational_function_adjoin_membership [Fintype ι] (u : ι → Ω) (x : Ω) (e : ℕ) (h : ∀ O : ValuationSubring Ω, Over k O →
    O.valuation x ≤ max 1 (sup_coordinate_valuation O u) ^ e) :
    IsIntegral (Algebra.adjoin k (Set.range fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))))
      (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) := by
  have hC : ∀ c : Ω, algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C c) = algebraMap Ω (RatFunc Ω) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply Ω (Polynomial Ω) (RatFunc Ω)]
    rfl
  rw [is_integral_iff_polynomial_expansion]
  intro O' hA
  have hO : Over k (O'.comap (algebraMap Ω (RatFunc Ω))) := by
    intro c
    show algebraMap Ω (RatFunc Ω) (algebraMap k Ω c) ∈ O'
    rw [← IsScalarTower.algebraMap_apply]
    exact hA _ (Subalgebra.algebraMap_mem _ c)
  obtain ⟨w, hw0, hw, hx⟩ := exists_coordinate_denominator_1 _ u x e (h _ hO)
  have h_loc_20566 : algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C w) ∈ O' := by
    rcases hw with rfl | ⟨j, rfl⟩
    · exact hA _ (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact hA _ (Algebra.subset_adjoin ⟨some j, rfl⟩)
  have hx' : algebraMap Ω (RatFunc Ω) (x * (w ^ e)⁻¹) ∈ O' := hx
  have e1 : (Polynomial.X * Polynomial.C w) ^ e * Polynomial.C (x * (w ^ e)⁻¹) = Polynomial.X ^ e * Polynomial.C x := by
    rw [mul_pow, mul_assoc, ← map_pow, ← map_mul]
    congr 2
    field_simp
  rw [← e1, map_mul, map_pow, hC]
  exact mul_mem (pow_mem h_loc_20566 e) hx'

theorem exists_monic_relation_with_degree_bounds [Fintype ι] (u : ι → Ω) (x : Ω) (e : ℕ) (h : ∀ O : ValuationSubring Ω, Over k O →
    O.valuation x ≤ max 1 (sup_coordinate_valuation O u) ^ e) : ∃ (n : ℕ) (c : ℕ → MvPolynomial ι k), 0 < n ∧
    (∀ i, (c i).totalDegree ≤ e * (n - i)) ∧ x ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * x ^ i := by
  classical
  obtain ⟨p, hp, hpe⟩ := rational_function_adjoin_membership u x e h
  have hmem : ∀ i, ∃ P : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) P = (p.coeff i : RatFunc Ω) := by
    have hsub : ∀ y ∈ Algebra.adjoin k (Set.range fun o : Option ι =>
        algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))),
        ∃ P : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
          algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) P = y := by
      intro y hy
      rw [Algebra.adjoin_range_eq_range_aeval] at hy
      exact hy
    intro i
    exact hsub _ (p.coeff i).2
  choose P hP using hmem
  have hG : ∀ Q : MvPolynomial (Option ι) k, aeval (fun o : Option ι =>
      algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X * Polynomial.C (o.elim 1 u))) Q =
      algebraMap (Polynomial Ω) (RatFunc Ω) (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) Q) := by
    intro Q
    exact MvPolynomial.aeval_algebraMap_apply (B := RatFunc Ω) _ Q
  have hN : 0 < p.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [hp.natDegree_eq_zero] at h0
    rw [h0, Polynomial.eval₂_one] at hpe
    exact one_ne_zero hpe
  have h2 := hpe
  rw [hp.as_sum] at h2
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_C] at h2
  have h3 : (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, algebraMap (Polynomial Ω) (RatFunc Ω)
        (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i)) *
        (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X ^ e * Polynomial.C x)) ^ i = 0 := by
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hG, hP]
    rfl
  have key : (Polynomial.X ^ e * Polynomial.C x) ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i) *
        (Polynomial.X ^ e * Polynomial.C x) ^ i = 0 := by
    apply RatFunc.algebraMap_injective Ω
    rw [map_zero, ← h3, map_add, map_sum, map_pow]
    simp only [map_mul, map_pow]
  have hcd := fun i => scaled_polynomial_coeff_eq_aeval u (P i) (e * (p.natDegree - i))
  choose c hc1 nor_101 using hcd
  refine ⟨p.natDegree, fun i => -c i, hN, fun i => by rw [totalDegree_neg]; exact hc1 i, ?_⟩
  have hY : ∀ i, (Polynomial.X ^ e * Polynomial.C x) ^ i = Polynomial.C (x ^ i) * Polynomial.X ^ (e * i) := by
    intro i
    rw [mul_pow, ← pow_mul, ← map_pow, mul_comm]
  have h_loc_5629 : ∀ i ∈ Finset.range p.natDegree,
      (aeval (fun o : Option ι => Polynomial.X * Polynomial.C (o.elim 1 u)) (P i) *
        (Polynomial.X ^ e * Polynomial.C x) ^ i).coeff (e * p.natDegree) = aeval u (c i) * x ^ i := by
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.1 hi
    have he : e * p.natDegree = e * (p.natDegree - i) + e * i := by
      rw [← mul_add, Nat.sub_add_cancel hi'.le]
    rw [hY, mul_comm (Polynomial.C _), ← mul_assoc, Polynomial.coeff_mul_C, he, Polynomial.coeff_mul_X_pow, nor_101]
  have h_loc_16179 := congrArg (fun q => Polynomial.coeff q (e * p.natDegree)) key
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h_loc_16179
  rw [Finset.sum_congr rfl h_loc_5629, hY, Polynomial.coeff_C_mul_X_pow] at h_loc_16179
  simp only [↓reduceIte] at h_loc_16179
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h_loc_16179
theorem rank_polynomial_span_le {m d : ℕ} (u : Fin m → Ω) (e : Fin d → Ω) (N : ℕ) :
    Module.rank k (Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (i : Fin d), Q.totalDegree ≤ N ∧
      a = aeval u Q * e i}) ≤ ((d * (N + m).choose m : ℕ) : Cardinal) := by
  classical
  set A : Finset (Fin (m + 1) →₀ ℕ) := (Finset.univ : Finset (Fin (m + 1))).finsuppAntidiag N with hA
  set S : Finset Ω := (A ×ˢ (Finset.univ : Finset (Fin d))).image
    fun p => (∏ a : Fin m, u a ^ p.1 a.succ) * e p.2 with hS
  have hsub : Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (i : Fin d), Q.totalDegree ≤ N ∧
      a = aeval u Q * e i} ≤ Submodule.span k (S : Set Ω) := by
    rw [Submodule.span_le]
    rintro a ⟨Q, i, hQ, rfl⟩
    rw [SetLike.mem_coe, Q.as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have exists_weighted_homogeneous_monic_relation : ∑ a, s a ≤ N := by
      have := le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      omega
    refine Finset.mem_image.2 ⟨(Finsupp.cons (N - ∑ a, s a) s, i), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rw [hA, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Fin.sum_univ_succ, Finsupp.cons_zero]
      simp only [Finsupp.cons_succ]
      omega
    · simp only [Finsupp.cons_succ]
  calc Module.rank k _ ≤ Module.rank k (Submodule.span k (S : Set Ω)) := Submodule.rank_mono hsub
    _ ≤ S.card := rank_span_finset_le S
    _ ≤ ((d * (N + m).choose m : ℕ) : Cardinal) := by
      refine Nat.cast_le.2 (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, hA, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]
      rw [show m + 1 + N - 1 = N + m by omega, Nat.choose_symm_add]

theorem integral_of_power_expansion {m : ℕ} (u : Fin m → Ω) (x : Ω) (n : ℕ) (c : ℕ → MvPolynomial (Fin m) k)
    (heq : x ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * x ^ i) : IsIntegral (adjoin k (Set.range u)) x := by
  have hmem : ∀ i, aeval u (c i) ∈ adjoin k (Set.range u) := fun i =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨c i, rfl⟩)
  refine ⟨Polynomial.X ^ n + -∑ i : Fin n, Polynomial.C (⟨aeval u (c i), hmem i⟩ : adjoin k (Set.range u)) *
    Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_neg]
    exact Polynomial.degree_sum_fin_lt _
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [heq, ← Fin.sum_univ_eq_sum_range (fun i => aeval u (c i) * x ^ i)]
    simp [IntermediateField.algebraMap_apply]

theorem exists_common_denominator_in_adjoin_1 {m : ℕ} (u : Fin m → Ω) (Y : Finset Ω) (hY : ∀ y ∈ Y, y ∈ adjoin k (Set.range u)) :
    ∃ D ∈ Algebra.adjoin k (Set.range u), D ≠ 0 ∧ ∀ y ∈ Y, D * y ∈ Algebra.adjoin k (Set.range u) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert y Y hy ih =>
    obtain ⟨D, hD, hD0, h_loc_1524⟩ := ih (fun z hz => hY z (Finset.mem_insert_of_mem hz))
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hY _ (Finset.mem_insert_self _ _))
    by_cases hs0 : s = 0
    · refine ⟨D, hD, hD0, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp [hs0]
      · exact h_loc_1524 z hz
    · refine ⟨D * s, Subalgebra.mul_mem _ hD hs, mul_ne_zero hD0 hs0, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [mul_assoc, mul_div_cancel₀ _ hs0]
        exact Subalgebra.mul_mem _ hD hr
      · rw [mul_right_comm]
        exact Subalgebra.mul_mem _ (h_loc_1524 z hz) hs

theorem exists_degree_le_relative_finrank [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω)
    (hint : ∀ j, IsIntegral (adjoin k (Set.range u)) (t j)) (s : Finset Ω)
    (hs : ∀ x ∈ s, x ∈ adjoin k (Set.range u ∪ Set.range t)) :
    ∃ d, d ≤ (adjoin k (Set.range u)).relfinrank (adjoin k (Set.range u ∪ Set.range t)) ∧ ∃ e : Fin d → Ω,
      ∀ x ∈ s, ∃ P : Fin d → MvPolynomial (Fin m) k, x = ∑ i, aeval u (P i) * e i := by
  classical
  have hle : adjoin k (Set.range u) ≤ adjoin k (Set.range u ∪ Set.range t) :=
    adjoin.mono k _ _ Set.subset_union_left
  have hL : extendScalars hle = adjoin (adjoin k (Set.range u)) (Set.range u ∪ Set.range t) :=
    extendScalars_adjoin hle
  have : FiniteDimensional (adjoin k (Set.range u)) (extendScalars hle) := by
    rw [hL]
    apply IntermediateField.finiteDimensional_adjoin
    rintro x (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact (isIntegral_algebraMap : IsIntegral (adjoin k (Set.range u))
        (algebraMap (adjoin k (Set.range u)) Ω ⟨u a, subset_adjoin k _ ⟨a, rfl⟩⟩))
    · exact hint j
  have : Module.Free (adjoin k (Set.range u)) (extendScalars hle) := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (adjoin k (Set.range u)) (extendScalars hle)
  refine ⟨Module.finrank (adjoin k (Set.range u)) (extendScalars hle), (relfinrank_eq_finrank_of_le hle).ge, ?_⟩
  have hx : ∀ x ∈ s, x ∈ extendScalars hle := fun x hx => hs x hx
  let co : Ω → Fin (Module.finrank (adjoin k (Set.range u)) (extendScalars hle)) → adjoin k (Set.range u) :=
    fun x i => if h : x ∈ extendScalars hle then b.repr ⟨x, h⟩ i else 0
  obtain ⟨D, hD, hD0, h_loc_1524⟩ := exists_common_denominator_in_adjoin_1 u
    (Finset.image (fun p : Ω × Fin _ => ((co p.1 p.2 : adjoin k (Set.range u)) : Ω)) (s ×ˢ Finset.univ))
    (by
      intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact (co p.1 p.2).2)
  refine ⟨fun i => (b i : Ω) / D, fun x hxs => ?_⟩
  have key : ∀ i, ∃ P : MvPolynomial (Fin m) k, aeval u P = D * (co x i : Ω) := fun i => by
    have := h_loc_1524 _ (Finset.mem_image.2 ⟨(x, i), Finset.mem_product.2 ⟨hxs, Finset.mem_univ _⟩, rfl⟩)
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  choose P hP using key
  refine ⟨P, ?_⟩
  simp_rw [hP]
  have hsum := b.sum_repr ⟨x, hx x hxs⟩
  have hx' : x = ∑ i, (co x i : Ω) * (b i : Ω) := by
    conv_lhs => rw [show x = ((⟨x, hx x hxs⟩ : extendScalars hle) : Ω) from rfl, ← hsum]
    have hmem : x ∈ adjoin k (Set.range u ∪ Set.range t) := hs x hxs
    simp [co, hx x hxs, hmem, Algebra.smul_def]
  rw [show (∑ i, D * (co x i : Ω) * ((b i : Ω) / D)) = ∑ i, (co x i : Ω) * (b i : Ω) from
    Finset.sum_congr rfl fun i _ => by field_simp]
  exact hx'

theorem bounded_monic_relation_reduction [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (n : ι → ℕ)
    (c : ι → ℕ → MvPolynomial (Fin m) k) (hn : ∀ j, 0 < n j) (hc : ∀ j i, (c j i).totalDegree ≤ 1 * (n j - i))
    (heq : ∀ j, t j ^ n j = ∑ i ∈ Finset.range (n j), aeval u (c j i) * t j ^ i) (j : ι) (N : ℕ) (x : Ω)
    (hx : x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j}) :
    t j * x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N + 1 ∧
        a = aeval u Q * ∏ j, t j ^ γ j} := by
  classical
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | mem a ha =>
    obtain ⟨Q, γ, hγ, exists_weighted_homogeneous_monic_relation, rfl⟩ := ha
    have h_loc_18815 : ∀ v : ℕ, (∏ j', t j' ^ Function.update γ j v j') =
        t j ^ v * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j' := by
      intro v
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have h_loc_13321 : ∀ v : ℕ, (∑ j', Function.update γ j v j') = v + ∑ j' ∈ Finset.univ.erase j, γ j' := by
      intro v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have h_lt_1224 : ∀ v, v < n j → ∀ j', Function.update γ j v j' < n j' := by
      intro v wed_100 j'
      by_cases h : j' = j
      · subst h; simp [wed_100]
      · rw [Function.update_of_ne h]; exact hγ j'
    have e0 := h_loc_18815 (γ j)
    have s0 := h_loc_13321 (γ j)
    rw [Function.update_eq_self] at e0 s0
    by_cases hlt : γ j + 1 < n j
    · refine Submodule.subset_span ⟨Q, Function.update γ j (γ j + 1), h_lt_1224 _ hlt, ?_, ?_⟩
      · rw [h_loc_13321]; omega
      · rw [h_loc_18815, e0, pow_succ']; ring
    · have hj : γ j + 1 = n j := by have := hγ j; omega
      have : t j * (aeval u Q * ∏ j', t j' ^ γ j') = ∑ i ∈ Finset.range (n j),
          aeval u (Q * c j i) * ∏ j', t j' ^ Function.update γ j i j' := by
        simp only [h_loc_18815, map_mul]
        rw [e0, show t j * (aeval u Q * (t j ^ γ j * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j')) =
          aeval u Q * t j ^ (γ j + 1) * ∏ j' ∈ Finset.univ.erase j, t j' ^ γ j' by ring, hj, heq,
          Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [this]
      refine Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨Q * c j i, Function.update γ j i,
        h_lt_1224 _ (Finset.mem_range.1 hi), ?_, rfl⟩)
      have hi' := Finset.mem_range.1 hi
      have h1 := MvPolynomial.totalDegree_mul Q (c j i)
      have h2 := hc j i
      rw [h_loc_13321]
      omega

theorem bounded_integral_generator_expansion [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (n : ι → ℕ)
    (c : ι → ℕ → MvPolynomial (Fin m) k) (hn : ∀ j, 0 < n j) (hc : ∀ j i, (c j i).totalDegree ≤ 1 * (n j - i))
    (heq : ∀ j, t j ^ n j = ∑ i ∈ Finset.range (n j), aeval u (c j i) * t j ^ i) (P : MvPolynomial ι k) (q : ℕ)
    (hq : P.totalDegree ≤ q) :
    aeval t P ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ q ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
  classical
  have mono : ∀ N N', N ≤ N' → ∀ x, x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j} →
      x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N' ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro N N' h x hx
    refine Submodule.span_mono ?_ hx
    rintro a ⟨Q, γ, h1, h2, h3⟩
    exact ⟨Q, γ, h1, h2.trans h, h3⟩
  have ten_101 : ∀ j b N x, x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N ∧ a = aeval u Q * ∏ j, t j ^ γ j} →
      t j ^ b * x ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ N + b ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro j b
    induction b with
    | zero => intro N x hx; simpa using hx
    | succ b ih =>
      intro N x hx
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact bounded_monic_relation_reduction u t n c hn hc heq j (N + b) _ (ih N x hx)
  have height_bound_prod : ∀ (s : Finset ι) (δ : ι → ℕ), (∏ j ∈ s, t j ^ δ j) ∈ Submodule.span k {a | ∃ (Q : MvPolynomial (Fin m) k) (γ : ι → ℕ),
      (∀ j, γ j < n j) ∧ Q.totalDegree + ∑ j, γ j ≤ (∑ j ∈ s, δ j) ∧ a = aeval u Q * ∏ j, t j ^ γ j} := by
    intro s δ
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact Submodule.subset_span ⟨1, 0, fun j => hn j, by simp, by simp⟩
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, add_comm (δ b)]
      exact ten_101 b (δ b) _ _ ih
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun s hs => ?_)
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.prod_fintype s (fun i e => t i ^ e) (by simp)]
  have hle := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at hle
  exact mono _ _ (hle.trans hq) _ (height_bound_prod Finset.univ s)

theorem exists_rank_bound_of_valuation_le [Fintype ι] {m : ℕ} (u : Fin m → Ω) (t : ι → Ω) (h : ∀ O : ValuationSubring Ω, Over k O →
    sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u)) : ∃ c, ∀ q, Module.rank k (Submodule.span k {a | ∃ P : MvPolynomial ι k,
      P.totalDegree ≤ q ∧ a = aeval t P}) ≤ ((adjoin k (Set.range u)).relfinrank (adjoin k (Set.range u ∪ Set.range t)) *
        (q + c + m).choose m : ℕ) := by
  classical
  have hx : ∀ j, ∃ (n : ℕ) (c : ℕ → MvPolynomial (Fin m) k), 0 < n ∧
      (∀ i, (c i).totalDegree ≤ 1 * (n - i)) ∧ t j ^ n = ∑ i ∈ Finset.range n, aeval u (c i) * t j ^ i := by
    intro j
    refine exists_monic_relation_with_degree_bounds u (t j) 1 (fun O hO => ?_)
    rw [pow_one]
    refine le_trans ?_ (h O hO)
    unfold sup_coordinate_valuation
    exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ j)
  choose n c0 hn hc heq using hx
  have hint : ∀ j, IsIntegral (adjoin k (Set.range u)) (t j) := fun j =>
    integral_of_power_expansion u (t j) (n j) (c0 j) (heq j)
  set G := Fintype.piFinset fun j => Finset.range (n j) with hG
  obtain ⟨d, hd, e, he⟩ := exists_degree_le_relative_finrank u t hint (G.image fun γ => ∏ j, t j ^ γ j) (by
    intro x hx
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hx
    exact prod_mem fun j _ => pow_mem (subset_adjoin k (Set.range u ∪ Set.range t) (Or.inr ⟨j, rfl⟩)) _)
  have hP : ∀ γ ∈ G, ∃ P : Fin d → MvPolynomial (Fin m) k, ∏ j, t j ^ γ j = ∑ i, aeval u (P i) * e i :=
    fun γ hγ => he _ (Finset.mem_image_of_mem _ hγ)
  choose! P hP using hP
  obtain ⟨c, hcb⟩ : ∃ c, ∀ γ ∈ G, ∀ i, (P γ i).totalDegree ≤ c :=
    ⟨(G ×ˢ (Finset.univ : Finset (Fin d))).sup fun p : (ι → ℕ) × Fin d => (P p.1 p.2).totalDegree,
      fun γ hγ i => Finset.le_sup (f := fun p : (ι → ℕ) × Fin d => (P p.1 p.2).totalDegree) (b := (γ, i))
        (Finset.mem_product.2 ⟨hγ, Finset.mem_univ i⟩)⟩
  refine ⟨c, fun q => ?_⟩
  refine le_trans (Submodule.rank_mono ?_) (le_trans (rank_polynomial_span_le (k := k) u e (q + c))
    (Nat.cast_le.2 (Nat.mul_le_mul_right _ hd)))
  refine Submodule.span_le.2 ?_
  rintro a ⟨P0, hP0, rfl⟩
  have hmem := bounded_integral_generator_expansion u t n c0 hn hc heq P0 q hP0
  refine (Submodule.span_le.2 ?_) hmem
  rintro b ⟨Q, γ, hγ, exists_weighted_homogeneous_monic_relation, rfl⟩
  have h_mem_1079 : γ ∈ G := Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (hγ j)
  rw [hP γ h_mem_1079, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨Q * P γ i, i, ?_, ?_⟩
  · have h1 : (P γ i).totalDegree ≤ c := hcb γ h_mem_1079 i
    exact le_trans (totalDegree_mul _ _) (by omega)
  · rw [map_mul, mul_assoc]
open Filter Asymptotics Topology in
theorem le_of_shifted_choose_bounds (s r m e : ℕ) (h : ∀ Q : ℕ, s * (Q + m).choose m ≤ r * (Q + e + m).choose m) : s ≤ r := by
  have hA : (fun Q : ℕ => (((Q + e + m).choose m : ℕ) : ℝ)) ~[atTop]
      (fun Q : ℕ => (((Q + e + m : ℕ) : ℝ) ^ m / (m.factorial : ℝ))) :=
    (isEquivalent_choose m).comp_tendsto (tendsto_add_atTop_nat (e + m) |>.congr (fun Q => by omega))
  have hB : (fun Q : ℕ => (((Q + m).choose m : ℕ) : ℝ)) ~[atTop]
      (fun Q : ℕ => (((Q + m : ℕ) : ℝ) ^ m / (m.factorial : ℝ))) :=
    (isEquivalent_choose m).comp_tendsto (tendsto_add_atTop_nat m)
  have coefficient_linear_map_3 : (fun Q : ℕ => ((Q + e + m : ℕ) : ℝ)) ~[atTop] (fun Q : ℕ => ((Q + m : ℕ) : ℝ)) := by
    unfold IsEquivalent
    have : ((fun Q : ℕ => ((Q + e + m : ℕ) : ℝ)) - fun Q : ℕ => ((Q + m : ℕ) : ℝ)) = fun _ => (e : ℝ) := by
      funext Q; simp only [Pi.sub_apply]; push_cast; ring
    rw [this, isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
  have hC := (coefficient_linear_map_3.pow m).div (IsEquivalent.refl (u := fun _ : ℕ => (m.factorial : ℝ)))
  have hAB := hA.trans (hC.trans hB.symm)
  have hz : ∀ᶠ Q : ℕ in atTop, (((Q + m).choose m : ℕ) : ℝ) ≠ 0 :=
    Eventually.of_forall fun Q => by
      have := Nat.choose_pos (n := Q + m) (k := m) (by omega)
      positivity
  have key := (isEquivalent_iff_tendsto_one hz).mp hAB
  have hle : ∀ Q : ℕ, (s : ℝ) ≤ r * ((fun Q : ℕ => (((Q + e + m).choose m : ℕ) : ℝ)) /
      (fun Q : ℕ => (((Q + m).choose m : ℕ) : ℝ))) Q := by
    intro Q
    have hpos : (0 : ℝ) < ((Q + m).choose m : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    simp only [Pi.div_apply]
    rw [mul_div_assoc', le_div_iff₀ hpos]
    exact_mod_cast h Q
  have : (s : ℝ) ≤ r * 1 := ge_of_tendsto (key.const_mul (r : ℝ)) (Eventually.of_forall hle)
  exact_mod_cast (by simpa using this)

theorem sum_choose_eq_choose_succ (m' Q : ℕ) :
    ∑ j ∈ Finset.range (Q + 1), (m' + j).choose j = (Q + m' + 1).choose (m' + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (m' + (Q + 1)).choose (Q + 1) = (Q + m' + 1).choose m' := by
      rw [show m' + (Q + 1) = Q + m' + 1 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    rw [h1, show Q + 1 + m' + 1 = (Q + m' + 1) + 1 by ring, Nat.choose_succ_succ (Q + m' + 1) m', add_comm]

theorem choose_le_card_bounded_multiindices (m Q : ℕ) : (Q + m).choose m ≤ ((Finset.range (Q + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin m)).finsuppAntidiag j).card := by
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    cases m with
    | zero =>
      have h0 := Finset.single_le_sum (f := fun j => (0 + j - 1).choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos Q))
      simpa using h0
    | succ m' =>
      have hs := sum_choose_eq_choose_succ m' Q
      have hc : ∀ j ∈ Finset.range (Q + 1), (m' + 1 + j - 1).choose j = (m' + j).choose j := by
        intro j _
        rw [show m' + 1 + j - 1 = m' + j by omega]
      rw [Finset.sum_congr rfl hc, hs, show Q + (m' + 1) = Q + m' + 1 by ring]
  · intro x _ y _ hxy
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hfx hfy
    rw [Finset.mem_finsuppAntidiag] at hfx hfy
    exact hxy (hfx.1.symm.trans hfy.1)

theorem algebraic_independent_of_relative_finrank {m : ℕ} (u u' : Fin m → Ω) (hu : AlgebraicIndependent k u) (B : IntermediateField k Ω)
    (h₁ : ∀ a, u a ∈ B) (h₂ : ∀ a, u' a ∈ B) (hs : 0 < (adjoin k (Set.range u')).relfinrank B) :
    AlgebraicIndependent k u' := by
  set A' := adjoin k (Set.range u') with hA'
  have h : A' ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact h₂ a)
  rw [relfinrank_eq_finrank_of_le h] at hs
  have : Module.Finite A' (extendScalars h) := Module.finite_of_finrank_pos hs
  have : Algebra.IsAlgebraic A' (extendScalars h) := Algebra.IsAlgebraic.of_finite _ _
  have h_le_5602 : Algebra.trdeg A' (extendScalars h) = 0 := trdeg_eq_zero
  have log_height_add_le_of_finrank_le := trdeg_add_eq k A' (A := extendScalars h)
  rw [h_le_5602, add_zero] at log_height_add_le_of_finrank_le
  let x : Fin m → extendScalars h := fun a => ⟨u a, h₁ a⟩
  have hx : AlgebraicIndependent k x := by
    refine AlgebraicIndependent.of_comp (((extendScalars h).val).restrictScalars k) ?_
    exact hu
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k A' := log_height_add_le_of_finrank_le ▸ hx.cardinalMk_le_trdeg
  let y : Fin m → A' := fun a => ⟨u' a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have hadj : adjoin k (Set.range y) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) A' := by
    rw [← isAlgebraic_adjoin_iff_top, hadj]
    exact ⟨fun z => (isAlgebraic_algebraMap (⟨z, mem_top⟩ : (⊤ : IntermediateField k A')))⟩
  have hy : AlgebraicIndependent k y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y hle).1
  exact hy.map' (f := A'.val) Subtype.val_injective

theorem choose_mul_degree_le_span_rank {m : ℕ} (u u' : Fin m → Ω) (hu' : AlgebraicIndependent k u') :
    ∃ D : ℕ, ∀ Q : ℕ, (((adjoin k (Set.range u')).relfinrank (adjoin k (Set.range (Sum.elim u u'))) *
      (Q + m).choose m : ℕ) : Cardinal) ≤ Module.rank k (Submodule.span k {a | ∃ P : MvPolynomial (Fin m ⊕ Fin m) k,
        P.totalDegree ≤ Q + D ∧ a = aeval (Sum.elim u u') P}) := by
  set t : Fin m ⊕ Fin m → Ω := Sum.elim u u' with ht
  have hA'B : adjoin k (Set.range u') ≤ adjoin k (Set.range t) := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact subset_adjoin k _ ⟨Sum.inr a, rfl⟩
  set A' := adjoin k (Set.range u') with hA'
  set B := adjoin k (Set.range t) with hB
  rw [relfinrank_eq_finrank_of_le hA'B]
  by_cases hfin : Module.Finite A' (extendScalars hA'B)
  swap
  · refine ⟨0, fun Q => ?_⟩
    rw [Module.finrank_of_not_finite hfin]; simp
  have : Module.Free A' (extendScalars hA'B) := Module.Free.of_divisionRing _ _
  set s := Module.finrank A' (extendScalars hA'B)
  let b := Module.finBasis A' (extendScalars hA'B)
  have hmem : ∀ i, ((b i : extendScalars hA'B) : Ω) ∈ B := fun i => (b i).2
  choose P indexed_series_transform hPQ using fun i => (mem_adjoin_range_iff k t _).1 (hmem i)
  have hne_101 : ∀ i, ((b i : extendScalars hA'B) : Ω) ≠ 0 := fun i h0 => b.ne_zero i (Subtype.ext h0)
  have hQ : ∀ i, aeval t (indexed_series_transform i) ≠ 0 := fun i h0 => hne_101 i (by rw [hPQ i, h0, div_zero])
  set Δ := ∏ i, aeval t (indexed_series_transform i) with hΔ
  have h_ne_zero_829 : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  let R : Fin s → MvPolynomial (Fin m ⊕ Fin m) k := fun i => P i * ∏ j ∈ Finset.univ.erase i, indexed_series_transform j
  have hR : ∀ i, aeval t (R i) = Δ * (b i : Ω) := by
    intro i
    have h1 : aeval t (P i) = (b i : Ω) * aeval t (indexed_series_transform i) := by
      rw [hPQ i, div_mul_cancel₀ _ (hQ i)]
    simp only [R, map_mul, map_prod, h1, hΔ]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval t (indexed_series_transform j)) (Finset.mem_univ i)]
    ring
  refine ⟨Finset.univ.sup fun i => (R i).totalDegree, fun Q => ?_⟩
  set S := (Finset.range (Q + 1)).biUnion fun j => (Finset.univ : Finset (Fin m)).finsuppAntidiag j with hS
  have h_le_8298 : ∀ α : Fin m →₀ ℕ, aeval u' (monomial α (1 : k)) ∈ A' := fun α =>
    (mem_adjoin_range_iff k u' _).2 ⟨monomial α 1, 1, by simp⟩
  have h_linIndep_71 : LinearIndependent k (fun α : Fin m →₀ ℕ => aeval u' (monomial α (1 : k))) := by
    have := (basisMonomials (Fin m) k).linearIndependent.map' (aeval u').toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hu'))
    exact this
  have h_monic_17 : LinearIndependent k (fun α : S => (⟨aeval u' (monomial (α : Fin m →₀ ℕ) (1 : k)), h_le_8298 _⟩ : A')) := by
    apply LinearIndependent.of_comp (A'.val.toLinearMap)
    exact h_linIndep_71.comp _ Subtype.val_injective
  have hc : LinearIndependent A' (fun i => aeval t (R i)) := by
    have h2 := (b.linearIndependent.map' (extendScalars hA'B).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft A' Δ)
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h_ne_zero_829))
    convert h2 using 1
    funext i
    simp [hR]
  have height_bound_prod := linearIndependent_smul h_monic_17 hc
  set V := Submodule.span k {a | ∃ P : MvPolynomial (Fin m ⊕ Fin m) k,
    P.totalDegree ≤ Q + Finset.univ.sup (fun i => (R i).totalDegree) ∧ a = aeval (Sum.elim u u') P} with hV
  have exists_weighted_homogeneous_monic_relation : ∀ p : S × Fin s, (rename Sum.inr (monomial (p.1 : Fin m →₀ ℕ) (1 : k)) * R p.2).totalDegree ≤
      Q + Finset.univ.sup (fun i => (R i).totalDegree) := by
    rintro ⟨⟨α, hα⟩, i⟩
    refine (totalDegree_mul _ _).trans (add_le_add ?_ (Finset.le_sup (f := fun i => (R i).totalDegree)
      (Finset.mem_univ i)))
    refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ one_ne_zero]
    obtain ⟨j, hj, h_measurable_6⟩ := Finset.mem_biUnion.1 hα
    rw [Finset.mem_finsuppAntidiag] at h_measurable_6
    rw [Finset.mem_range] at hj
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), h_measurable_6.1]
    omega
  have exi_115 : ∀ p : S × Fin s, aeval t (rename Sum.inr (monomial (p.1 : Fin m →₀ ℕ) (1 : k)) * R p.2) =
      (⟨aeval u' (monomial (p.1 : Fin m →₀ ℕ) (1 : k)), h_le_8298 _⟩ : A') • aeval t (R p.2) := by
    intro p
    rw [map_mul, aeval_rename, ht, Sum.elim_comp_inr]
    rfl
  let g : S × Fin s → V := fun p => ⟨_, Submodule.subset_span ⟨_, exists_weighted_homogeneous_monic_relation p, (exi_115 p).symm⟩⟩
  have hg : LinearIndependent k g := by
    apply LinearIndependent.of_comp V.subtype
    exact height_bound_prod
  have hcard := hg.cardinal_le_rank
  refine le_trans ?_ hcard
  rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have := choose_le_card_bounded_multiindices m Q
  exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_right s this)

theorem finite_conjugates_of_integral_tuple {m : ℕ} (u u' : Fin m → Ω) (hu : AlgebraicIndependent k u) (E : IntermediateField k Ω) (h₁ : ∀ a, u a ∈ E)
    (h₂ : ∀ a, u' a ∈ E) (hE : 0 < (adjoin k (Set.range u)).relfinrank E)
    (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O u' ≤ max 1 (sup_coordinate_valuation O u)) :
    (adjoin k (Set.range u')).relfinrank E ≤ (adjoin k (Set.range u)).relfinrank E := by
  set t : Fin m ⊕ Fin m → Ω := Sum.elim u u' with ht
  have hAB : adjoin k (Set.range u) ≤ adjoin k (Set.range t) :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  have hA'B : adjoin k (Set.range u') ≤ adjoin k (Set.range t) :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inr a, rfl⟩)
  have h_loc_14001 : adjoin k (Set.range t) ≤ E := adjoin_le_iff.2 (by rintro _ ⟨(a | a), rfl⟩; exacts [h₁ a, h₂ a])
  rw [← relfinrank_mul_relfinrank hA'B h_loc_14001, ← relfinrank_mul_relfinrank hAB h_loc_14001]
  apply Nat.mul_le_mul_right
  by_cases hs : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t)) = 0
  · rw [hs]; exact Nat.zero_le _
  have hu' := algebraic_independent_of_relative_finrank u u' hu (adjoin k (Set.range t)) (fun a => subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
    (fun a => subset_adjoin k _ ⟨Sum.inr a, rfl⟩) (Nat.pos_of_ne_zero hs)
  obtain ⟨D, hD⟩ := choose_mul_degree_le_span_rank u u' hu'
  have hvt : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) := by
    intro O hO
    apply Finset.sup_le
    rintro (a | a) _
    · exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (u i)) (Finset.mem_univ a))
    · exact (Finset.le_sup (f := fun i => O.valuation (u' i)) (Finset.mem_univ a)).trans (h O hO)
  obtain ⟨c, hc⟩ := exists_rank_bound_of_valuation_le u t hvt
  have hU : Set.range u ∪ Set.range t = Set.range t :=
    Set.union_eq_right.2 (by rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩)
  rw [hU] at hc
  apply le_of_shifted_choose_bounds _ _ m (D + c)
  intro Q
  have h1 := (hD Q).trans (hc (Q + D))
  rw [show Q + D + c + m = Q + (D + c) + m by omega] at h1
  exact_mod_cast h1
theorem relative_finrank_transcendental_power {K L : Type} [Field K] [Field L] [Algebra K L] (t : L)
    (ht : Transcendental K t) (d : ℕ) :
    (adjoin K {t ^ d}).relfinrank (adjoin K {t}) = d := by
  let φ : RatFunc K →ₐ[K] L := (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  have hX : φ RatFunc.X = t := by simp [φ]
  have h1 : (adjoin K {(RatFunc.X : RatFunc K) ^ d}).map φ = adjoin K {t ^ d} := by
    rw [adjoin_map, Set.image_singleton, map_pow, hX]
  have h2 : (adjoin K {(RatFunc.X : RatFunc K)}).map φ = adjoin K {t} := by
    rw [adjoin_map, Set.image_singleton, hX]
  rw [← h1, ← h2, relfinrank_map_map, RatFunc.adjoin_X, relfinrank_top_right,
    RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  simp
def coordinate_intermediate_field_3 {m : ℕ} (u : Fin m → Ω) (d j : ℕ) : IntermediateField k Ω :=
  adjoin k (Set.range fun b : Fin m => if (b : ℕ) < j then u b else u b ^ d)

theorem coordinate_pow_mem_1 {m : ℕ} (u : Fin m → Ω) (d j : ℕ) (b : Fin m) :
    u b ^ d ∈ coordinate_intermediate_field_3 (k := k) u d j := by
  by_cases hb : (b : ℕ) < j
  · have : u b ∈ coordinate_intermediate_field_3 (k := k) u d j :=
      subset_adjoin k _ ⟨b, by simp [hb]⟩
    exact pow_mem this d
  · exact subset_adjoin k _ ⟨b, by simp [hb]⟩

theorem graded_coordinate_power_relation {m : ℕ} (u : Fin m → Ω) (d j : ℕ) :
    coordinate_intermediate_field_3 (k := k) u d j ≤ coordinate_intermediate_field_3 (k := k) u d (j + 1) := by
  rw [coordinate_intermediate_field_3, adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  by_cases hb : (b : ℕ) < j
  · simp only [hb, ↓reduceIte]
    exact subset_adjoin k _ ⟨b, by simp [Nat.lt_succ_of_lt hb]⟩
  · simp only [hb, ↓reduceIte]
    exact coordinate_pow_mem_1 u d (j + 1) b

theorem independent_coordinate_power_relation {m : ℕ} (u : Fin m → Ω) (hu : AlgebraicIndependent k u) (d : ℕ) (a : Fin m) :
    (coordinate_intermediate_field_3 (k := k) u d a).relfinrank (coordinate_intermediate_field_3 (k := k) u d (a + 1)) = d := by
  set S : Set Ω := (fun b : Fin m => if (b : ℕ) < a then u b else u b ^ d) '' {a}ᶜ with hS
  have eva_108 : ∀ b : Fin m, b ≠ a → ((b : ℕ) < a ↔ (b : ℕ) < a + 1) := by
    intro b hb
    have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    omega
  have e1 : coordinate_intermediate_field_3 (k := k) u d a = (adjoin (adjoin k S) {u a ^ d}).restrictScalars k := by
    rw [adjoin_adjoin_left, coordinate_intermediate_field_3]
    congr 1
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = a
      · subst hb; right; simp
      · left; exact ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | hx)
      · exact ⟨b, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨a, by simp [hx]⟩
  have e2 : coordinate_intermediate_field_3 (k := k) u d (a + 1) = (adjoin (adjoin k S) {u a}).restrictScalars k := by
    rw [adjoin_adjoin_left, coordinate_intermediate_field_3]
    congr 1
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = a
      · subst hb; right; simp
      · left; exact ⟨b, hb, by simp only; rw [if_congr (eva_108 b hb) rfl rfl]⟩
    · rintro (⟨b, hb, rfl⟩ | hx)
      · exact ⟨b, by simp only; rw [if_congr (eva_108 b hb) rfl rfl]⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨a, by simp [hx]⟩
  have ht : Transcendental (adjoin k S) (u a) := by
    rw [IntermediateField.transcendental_adjoin_iff]
    have h0 : Transcendental (Algebra.adjoin k (u '' {a}ᶜ)) (u a) :=
      hu.transcendental_adjoin (by simp)
    refine Transcendental.of_tower_top_of_subalgebra_le ?_ h0
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, hb, rfl⟩
    by_cases hb' : (b : ℕ) < a
    · simp only [hb', ↓reduceIte]
      exact Algebra.subset_adjoin ⟨b, hb, rfl⟩
    · simp only [hb', ↓reduceIte]
      exact pow_mem (Algebra.subset_adjoin ⟨b, hb, rfl⟩ : u b ∈ Algebra.adjoin k (u '' {a}ᶜ)) d
  rw [e1, e2]
  exact relative_finrank_transcendental_power (u a) ht d

theorem relfinrank_adjoin_powers {m : ℕ} (u : Fin m → Ω) (hu : AlgebraicIndependent k u) {d : ℕ} (hd : 0 < d) :
    (adjoin k (Set.range fun a => u a ^ d)).relfinrank (adjoin k (Set.range u)) = d ^ m := by
  have h0 : adjoin k (Set.range fun a => u a ^ d) = coordinate_intermediate_field_3 (k := k) u d 0 := by
    simp [coordinate_intermediate_field_3]
  have hm : adjoin k (Set.range u) = coordinate_intermediate_field_3 (k := k) u d m := by
    simp [coordinate_intermediate_field_3]
  have key : ∀ j, j ≤ m → (coordinate_intermediate_field_3 (k := k) u d 0).relfinrank (coordinate_intermediate_field_3 (k := k) u d j) = d ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hle : coordinate_intermediate_field_3 (k := k) u d 0 ≤ coordinate_intermediate_field_3 (k := k) u d j := by
        rw [coordinate_intermediate_field_3, adjoin_le_iff]
        rintro _ ⟨b, rfl⟩
        simpa using coordinate_pow_mem_1 (k := k) u d j b
      rw [← relfinrank_mul_relfinrank hle (graded_coordinate_power_relation u d j), ih (by omega), pow_succ]
      have := independent_coordinate_power_relation (k := k) u hu d ⟨j, by omega⟩
      simp only at this
      rw [this]
  rw [h0, hm]
  exact key m le_rfl
open IntermediateField.algebraAdjoinAdjoin in
theorem integral_closure_finite_over_adjoin_1 [Fintype ι] (t : ι → Ω) (ht : AlgebraicIndependent k t)
    [FiniteDimensional (adjoin k (Set.range t)) Ω] [Algebra.IsSeparable (adjoin k (Set.range t)) Ω] :
    Module.Finite (Algebra.adjoin k (Set.range t)) (integralClosure (Algebra.adjoin k (Set.range t)) Ω) := by
  have e := ht.aevalEquiv
  have : IsNoetherianRing (Algebra.adjoin k (Set.range t)) :=
    isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) :=
    IsIntegrallyClosed.of_equiv e.toRingEquiv
  exact IsIntegralClosure.finite (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range t)) Ω
    (integralClosure (Algebra.adjoin k (Set.range t)) Ω)

theorem exists_finite_integrality_witnesses [Fintype ι] (t : ι → Ω) (ht : AlgebraicIndependent k t) [FiniteDimensional (adjoin k (Set.range t)) Ω]
    [Algebra.IsSeparable (adjoin k (Set.range t)) Ω] : ∃ Z : Finset Ω, ∀ g, IsIntegral (Algebra.adjoin k (Set.range t)) g ↔
      g ∈ Submodule.span (Algebra.adjoin k (Set.range t)) (Z : Set Ω) := by
  classical
  have hfin := integral_closure_finite_over_adjoin_1 t ht
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨S.image Subtype.val, fun g => ?_⟩
  have hlo_136 : Submodule.span (Algebra.adjoin k (Set.range t)) ((S.image Subtype.val : Finset Ω) : Set Ω) =
      (integralClosure (Algebra.adjoin k (Set.range t)) Ω).toSubmodule := by
    have := Submodule.span_image (R := Algebra.adjoin k (Set.range t))
      ((integralClosure (Algebra.adjoin k (Set.range t)) Ω).val.toLinearMap.restrictScalars
        (Algebra.adjoin k (Set.range t))) (s := (S : Set _))
    rw [Finset.coe_image]
    refine (this.trans ?_)
    rw [hS, Submodule.map_top]
    ext x
    simp
  rw [hlo_136, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
open WithZero in
theorem valuation_eq_of_subring_eq {F : Type} [Field F] (v₁ v₂ : Valuation F ℤᵐ⁰) (h₁ : Function.Surjective v₁)
    (h₂ : Function.Surjective v₂) (h : v₁.valuationSubring = v₂.valuationSubring) : v₁ = v₂ := by
  have he : v₁.IsEquiv v₂ := (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2 h
  obtain ⟨π₁, hπ₁⟩ := h₁ (exp 1)
  obtain ⟨π₂, hπ₂⟩ := h₂ (exp 1)
  have one_lt : (1 : ℤᵐ⁰) < exp 1 := by rw [← exp_zero, exp_lt_exp]; norm_num
  have key : v₂ π₁ = exp 1 := by
    have a1 : 1 < v₂ π₁ := by
      have : v₁ 1 < v₁ π₁ := by rw [map_one, hπ₁]; exact one_lt
      simpa using (he.lt_iff_lt).1 this
    have a2 : 1 < v₁ π₂ := by
      have : v₂ 1 < v₂ π₂ := by rw [map_one, hπ₂]; exact one_lt
      simpa using (he.lt_iff_lt).2 this
    have hne2 : v₁ π₂ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a2)
    have a3 : v₁ π₁ ≤ v₁ π₂ := by
      rw [hπ₁, ← exp_log hne2, exp_le_exp]
      rw [← exp_log hne2, ← exp_zero, exp_lt_exp] at a2
      omega
    have le_one_sub_inv_mul : v₂ π₁ ≤ v₂ π₂ := (he.le_iff_le).1 a3
    rw [hπ₂] at le_one_sub_inv_mul
    have eva_108 : v₂ π₁ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a1)
    rw [← exp_log eva_108] at a1 le_one_sub_inv_mul ⊢
    rw [← exp_zero, exp_lt_exp] at a1
    rw [exp_le_exp] at le_one_sub_inv_mul
    congr 1
    omega
  have uniformizer_ne_zero_1 : π₁ ≠ 0 := by
    rintro rfl
    simp at hπ₁
    exact exp_ne_zero hπ₁.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have eva_108 : v₁ x ≠ 0 := by simpa using hx
  set n := log (v₁ x) with hn
  have hy : v₁ (x * (π₁ ^ n)⁻¹) = v₁ 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ₁, map_one, ← exp_zsmul, ← exp_log eva_108, ← hn]
    simp [← exp_neg, ← exp_add]
  have hy2 : v₂ (x * (π₁ ^ n)⁻¹) = v₂ 1 :=
    le_antisymm ((he.le_iff_le).1 hy.le) ((he.le_iff_le).1 hy.ge)
  rw [map_mul, map_inv₀, map_zpow₀, key, map_one] at hy2
  have hz : (exp 1 : ℤᵐ⁰) ^ n ≠ 0 := by simp
  rw [← exp_log eva_108, ← hn]
  rw [mul_inv_eq_one₀ hz] at hy2
  rw [hy2, ← exp_zsmul]
  simp

open WithZero in
theorem is_unit_iff_valuation_eq_one_3 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (a : place_valuation_subring v) : IsUnit a ↔ v.val (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : place_valuation_subring v) : K) * (((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v) : K) = 1 := by
      rw [← MulMemClass.coe_mul, u.mul_inv]
      rfl
    have ha : v.val ((u : place_valuation_subring v) : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : place_valuation_subring v).2
    have hb : v.val (((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v).2
    have h1 := congrArg v.val hu
    rw [map_mul, map_one] at h1
    refine le_antisymm ha ?_
    calc (1 : ℤᵐ⁰) = _ := h1.symm
      _ ≤ v.val ((u : place_valuation_subring v) : K) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    let b : place_valuation_subring v := ⟨(a : K)⁻¹, by rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]⟩
    exact IsUnit.of_mul_eq_one (b := b) (Subtype.ext (by simp [b, mul_inv_cancel₀ ha0]))

open WithZero in
theorem valuation_subring_dvr {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) : IsDiscreteValuationRing (place_valuation_subring v) := by
  obtain ⟨π, hπ⟩ := v.surj (exp (-1))
  have h_mem_1101 : π ∈ place_valuation_subring v := by
    rw [Valuation.mem_valuationSubring_iff, hπ, ← exp_zero, exp_le_exp]
    norm_num
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le π = 1 := by simp [Place_1.valuation_pow_degree_le_of_total_degree_le, hπ]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, h_mem_1101⟩, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
    · rw [is_unit_iff_valuation_eq_one_3] at hu
      simp only at hu
      rw [hu, ← exp_zero] at hπ
      have := exp_injective hπ
      norm_num at this
    · rw [is_unit_iff_valuation_eq_one_3, is_unit_iff_valuation_eq_one_3]
      have h1 : v.val (a : K) * v.val (b : K) = exp (-1) := by
        rw [← map_mul, ← MulMemClass.coe_mul, ← hab]
        exact hπ
      have ha : v.val (a : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
      have hb : v.val (b : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 b.2
      have ha0 : v.val (a : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact exp_ne_zero h1.symm
      have analytic_polynomial_condition_of_special_linear : v.val (b : K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact exp_ne_zero h1.symm
      rw [← exp_log ha0, ← exp_log analytic_polynomial_condition_of_special_linear, ← exp_add] at h1
      have h2 := exp_injective h1
      rw [← exp_log ha0, ← exp_zero, exp_le_exp] at ha
      rw [← exp_log analytic_polynomial_condition_of_special_linear, ← exp_zero, exp_le_exp] at hb
      rw [← exp_log ha0, ← exp_log analytic_polynomial_condition_of_special_linear, ← exp_zero]
      by_cases hA : log (v.val (a : K)) = 0
      · left
        rw [hA]
      · right
        congr 1
        omega
  · intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hxo : 0 ≤ v.valuation_pow_degree_le_of_total_degree_le (x : K) := by
      rw [← v.domain_condition_iff_valuation_le hx0, v.domain_zero_iff_valuation_le_one]
      exact (Valuation.mem_valuationSubring_iff _ _).1 x.2
    refine ⟨(v.valuation_pow_degree_le_of_total_degree_le (x : K)).toNat, ?_⟩
    have hpn : π ^ (v.valuation_pow_degree_le_of_total_degree_le (x : K)).toNat ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
    have com_102 : v.val ((x : K) / π ^ (v.valuation_pow_degree_le_of_total_degree_le (x : K)).toNat) = 1 := by
      have hq : (x : K) / π ^ (v.valuation_pow_degree_le_of_total_degree_le (x : K)).toNat ≠ 0 := div_ne_zero hx0 hpn
      rw [v.transfer_of_surjective_reindexing hq, v.ord_div hx0 hpn, Place_1.valuation_exponent_pow, h_loc_11950, Int.toNat_of_nonneg hxo]
      simp
    let q : place_valuation_subring v := ⟨(x : K) / π ^ (v.valuation_pow_degree_le_of_total_degree_le (x : K)).toNat, by
      rw [Valuation.mem_valuationSubring_iff, com_102]⟩
    have hq : IsUnit q := (is_unit_iff_valuation_eq_one_3 v q).2 com_102
    refine ⟨hq.unit, Subtype.ext ?_⟩
    simp [q, mul_div_cancel₀ _ hpn]

theorem place_maximal_ideal_ne_bot {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) : IsLocalRing.maximalIdeal (place_valuation_subring v) ≠ ⊥ := by
  have := valuation_subring_dvr v
  exact IsDiscreteValuationRing.not_a_field _

theorem valuation_le_one_iff_of_compatible_places {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] (v : Place_1 k K)
    (w : Place_1 k L) (e : ℕ) (h : compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e) (a : K) :
    (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  obtain ⟨he, h_loc_11950⟩ := h
  have h1 : w.valuation_pow_degree_le_of_total_degree_le (algebraMap K L a) = e * v.valuation_pow_degree_le_of_total_degree_le a := by simpa using h_loc_11950 a
  have h0 : algebraMap K L a = 0 ↔ a = 0 := map_eq_zero_iff _ (algebraMap K L).injective
  have h_lt_18 : (0:ℤ) < e := by exact_mod_cast he
  constructor
  · rw [← v.domain_zero_iff_valuation_le_one, ← w.domain_zero_iff_valuation_le_one, v.order_condition_iff_div_uniformizer, w.order_condition_iff_div_uniformizer, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith
  · rw [← v.order_sub_const_iff, ← w.order_sub_const_iff, v.order_condition_iff_div_uniformizer, w.order_condition_iff_div_uniformizer, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith

theorem dedekind_extension_valuation_subring {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] (v : Place_1 k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (place_valuation_subring v) S] [Algebra (place_valuation_subring v) L] [IsScalarTower (place_valuation_subring v) K L] [IsScalarTower (place_valuation_subring v) S L]
    [IsIntegralClosure S (place_valuation_subring v) L] (w : Place_1 k L) (e : ℕ) (h : compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e) :
    ∃ P : IsDedekindDomain.HeightOneSpectrum S, w.val = P.valuation L ∧
      P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (place_valuation_subring v)) := by
  have wed_100 := valuation_le_one_iff_of_compatible_places v w e h
  have hequiv : ∀ x : L, w.val x < 1 ↔ (place_valuation_subring w).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring w.val)
  have h_loc_14987 : ∀ x : K, v.val x < 1 ↔ (place_valuation_subring v).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
  have h_mem_2305 : ∀ r : place_valuation_subring v, algebraMap S L (algebraMap (place_valuation_subring v) S r) = algebraMap K L (r : K) := by
    intro r
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (place_valuation_subring v) K L]
    rfl
  have hR : ∀ r : place_valuation_subring v, algebraMap (place_valuation_subring v) L r ∈ place_valuation_subring w := by
    intro r
    rw [IsScalarTower.algebraMap_apply (place_valuation_subring v) K L]
    exact (wed_100 (r : K)).1.1 r.2
  let base_change_morphism : place_valuation_subring v →+* place_valuation_subring w := (algebraMap (place_valuation_subring v) L).codRestrict (place_valuation_subring w) hR
  have hS : ∀ s : S, algebraMap S L s ∈ place_valuation_subring w := by
    intro s
    have hi : IsIntegral (place_valuation_subring v) s := IsIntegralClosure.isIntegral (place_valuation_subring v) L s
    have norm_inv_two_mul_i_le_one : IsIntegral (place_valuation_subring w) (algebraMap S L s) :=
      IsIntegral.map_of_comp_eq base_change_morphism (algebraMap S L)
        (RingHom.ext fun r => IsScalarTower.algebraMap_apply (place_valuation_subring v) S L r) hi
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp norm_inv_two_mul_i_le_one
    exact hy ▸ y.2
  let σ : S →+* place_valuation_subring w := (algebraMap S L).codRestrict (place_valuation_subring w) hS
  let P0 : Ideal S := (IsLocalRing.maximalIdeal (place_valuation_subring w)).comap σ
  have hmem : ∀ s, s ∈ P0 ↔ w.val (algebraMap S L s) < 1 := fun s => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hequiv]
    rfl
  have hprime : P0.IsPrime := Ideal.comap_isPrime σ _
  have h_le_1851 : v.val v.eventually_norm_sub_fderiv_le_second_variable ≤ 1 := v.domain_zero_iff_valuation_le_one.1 (v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp)))
  have h_lt_491 : v.val v.eventually_norm_sub_fderiv_le_second_variable < 1 := v.order_sub_const_iff.1 (v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp)))
  have eva_108 : P0 ≠ ⊥ := by
    intro hbot
    have hm : algebraMap (place_valuation_subring v) S ⟨v.eventually_norm_sub_fderiv_le_second_variable, h_le_1851⟩ ∈ P0 := by
      rw [hmem, h_mem_2305]
      exact (wed_100 v.eventually_norm_sub_fderiv_le_second_variable).2.1 h_lt_491
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (algebraMap S L) hm
    rw [h_mem_2305, map_zero, map_eq_zero_iff _ (algebraMap K L).injective] at this
    exact v.valuation_gap_ne_zero this
  let P : IsDedekindDomain.HeightOneSpectrum S := ⟨P0, hprime, eva_108⟩
  have h_loc_24063 : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (place_valuation_subring v)) := by
    constructor
    ext r
    show r ∈ IsLocalRing.maximalIdeal (place_valuation_subring v) ↔ algebraMap (place_valuation_subring v) S r ∈ P0
    rw [hmem, h_mem_2305, ValuationSubring.valuation_lt_one_iff, ← h_loc_14987]
    exact (wed_100 (r : K)).2
  refine ⟨P, ?_, h_loc_24063⟩
  have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L P ≤ place_valuation_subring w := by
    rintro x ⟨a, s, hs, rfl⟩
    have ha : w.val (algebraMap S L a) ≤ 1 := hS a
    have hs1 : w.val (algebraMap S L s) = 1 := by
      refine le_antisymm (hS s) ?_
      by_contra hc
      push Not at hc
      exact hs ((hmem s).2 hc)
    show w.val _ ≤ 1
    simp only [map_mul, map_inv₀]
    rw [hs1, inv_one, mul_one]
    exact ha
  have hne_top : place_valuation_subring w ≠ ⊤ := by
    intro htop
    have hx : w.eventually_norm_sub_fderiv_le_second_variable⁻¹ ∈ place_valuation_subring w := htop ▸ ValuationSubring.mem_top _
    have h1 : w.domain_vector_condition w.eventually_norm_sub_fderiv_le_second_variable⁻¹ 0 := w.domain_zero_iff_valuation_le_one.2 hx
    rcases w.order_condition_iff_div_uniformizer.1 h1 with h2 | h2
    · exact inv_ne_zero w.valuation_gap_ne_zero h2
    · simp at h2
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hle hne_top
  apply valuation_eq_of_subring_eq w.val (P.valuation L) w.surj (P.valuation_surjective L)
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, heq]


theorem valuation_eq_uniformizer_power {F Γ : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (u : Place_1 k F) (μ : Valuation F Γ) (h : ∀ x, μ x ≤ 1 ↔ u.val x ≤ 1) {x : F} (hx : x ≠ 0) :
    μ x = μ u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x := by
  have hu0 := u.valuation_gap_ne_zero
  have hp0 : u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x ≠ 0 := zpow_ne_zero _ hu0
  have h_loc_8439 : x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hp0)
  have h_loc_13507 : u.valuation_pow_degree_le_of_total_degree_le (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹) = 0 := by
    rw [u.valuation_exponent_mul hx (inv_ne_zero hp0), Place_1.valuation_exponent_inv_3, Place_1.valuation_exponent_zpow_1, Place_1.uniformizer_order]; ring
  have bounded_specialize_integer_variables : u.val (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹) = 1 := by rw [u.transfer_of_surjective_reindexing h_loc_8439, h_loc_13507]; simp
  have h1 : μ (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹) ≤ 1 := (h _).2 bounded_specialize_integer_variables.le
  have h2 : μ (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹)⁻¹ ≤ 1 := (h _).2 (by rw [map_inv₀, bounded_specialize_integer_variables, inv_one])
  have hμ0 : μ (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹) ≠ 0 := (Valuation.ne_zero_iff μ).2 h_loc_8439
  have h3 : μ (x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹) = 1 := by
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hμ0)).1 h2)
  have hx' : x = x * (u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x)⁻¹ * u.eventually_norm_sub_fderiv_le_second_variable ^ u.valuation_pow_degree_le_of_total_degree_le x := by
    rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, h3, one_mul, map_zpow₀]

open WithZero in
theorem exists_uniformizer_avoiding_primes {S : Type} [CommRing S] [IsDedekindDomain S] (T : Finset (Ideal S))
    (P : IsDedekindDomain.HeightOneSpectrum S) (hT : ∀ Q ∈ T, Q.IsPrime ∧ Q ≠ ⊥) :
    ∃ y : S, P.intValuation y = exp (-1) ∧ ∀ Q ∈ T, Q ≠ P.asIdeal → y ∉ Q := by
  classical
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert P.asIdeal T) (fun Q => Q)
    (fun Q => if Q = P.asIdeal then 2 else 1)
    (fun Q hQ => by
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact Ideal.prime_of_isPrime P.ne_bot P.isPrime
      · exact Ideal.prime_of_isPrime (hT Q hQ).2 (hT Q hQ).1)
    (fun i _ j _ hij => hij) (fun Q => if Q.1 = P.asIdeal then π else 1)
  refine ⟨y, ?_, fun Q hQ eva_108 h_loc_22216 => ?_⟩
  · have h1 := hy P.asIdeal (Finset.mem_insert_self _ _)
    simp only [ite_true] at h1
    have h2 : P.intValuation (y - π) ≤ exp (-((2 : ℕ) : ℤ)) := (P.intValuation_le_pow_iff_mem _ 2).2 h1
    have h3 : P.intValuation (y - π) < P.intValuation π := by
      rw [hπ]
      refine lt_of_le_of_lt h2 ?_
      rw [exp_lt_exp]
      norm_num
    have h4 : y = (y - π) + π := by ring
    rw [h4, P.intValuation.map_add_eq_of_lt_right h3, hπ]
  · have h1 := hy Q (Finset.mem_insert_of_mem hQ)
    simp only [eva_108, ite_false, pow_one] at h1
    have h5 : (1 : S) ∈ Q := by
      have abv_100 := Q.sub_mem h_loc_22216 h1
      simpa using abv_100
    exact (hT Q hQ).1.ne_top ((Ideal.eq_top_iff_one Q).2 h5)

open WithZero in
theorem valuation_extension_over_separable_field [IsAlgClosed Ω] {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L] (O : ValuationSubring Ω)
    (v : Place_1 k K) (wed_100 : O.comap (algebraMap K Ω) = place_valuation_subring v) (w : Place_1 k L) (e : ℕ)
    (h : compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e) (ψ : BasedComparisonFamily v →ₐ[k] BasedComparisonFamily w)
    (hψ : ∀ a, ψ (dist_le_of_rare_residue_error v a) = dist_le_of_rare_residue_error w (algebraMap K L a))
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (place_valuation_subring v) S] [Algebra (place_valuation_subring v) L] [IsScalarTower (place_valuation_subring v) K L] [IsScalarTower (place_valuation_subring v) S L]
    [IsIntegralClosure S (place_valuation_subring v) L] [Module.IsTorsionFree (place_valuation_subring v) S]
    (s : Finset (Place_1 k L)) (f : Place_1 k L → ℕ)
    (hs : ∀ w, w ∈ s ↔ ∃ e, compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e)
    (hf : ∀ w ∈ s, ∀ ψ : BasedComparisonFamily v →ₐ[k] BasedComparisonFamily w, (∀ a, ψ (dist_le_of_rare_residue_error v a) = dist_le_of_rare_residue_error w (algebraMap K L a)) → exi_111 ψ = f w) :
    {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = place_valuation_subring w}.ncard = e * exi_111 ψ := by
  classical
  have hp0 := place_maximal_ideal_ne_bot v
  obtain ⟨TupleClosureAxioms, h_loc_2631, -⟩ := dedekind_extension_valuation_subring v (S := S) w e h
  have h_loc_11827 : ∀ Q, Q ∈ IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (place_valuation_subring v)) S ↔
      Q.IsPrime ∧ Q.LiesOver (IsLocalRing.maximalIdeal (place_valuation_subring v)) := fun Q => by
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  obtain ⟨y, h_loc_22316, h_loc_22216⟩ := exists_uniformizer_avoiding_primes (IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (place_valuation_subring v)) S)
    TupleClosureAxioms (fun Q hQ => ⟨((h_loc_11827 Q).1 hQ).1, by
      have := ((h_loc_11827 Q).1 hQ).2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q⟩)
  have hyv : TupleClosureAxioms.valuation L (algebraMap S L y) = exp (-1) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, h_loc_22316]
  have hy0 : algebraMap S L y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hyv
    exact exp_ne_zero hyv.symm
  have hwy : w.valuation_pow_degree_le_of_total_degree_le (algebraMap S L y) = 1 := by
    simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h_loc_2631, hyv]
  have h_loc_11950 : ∀ w' ∈ s, w' ≠ w → w'.valuation_pow_degree_le_of_total_degree_le (algebraMap S L y) = 0 := by
    intro w' hw' eva_108
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := (hs w').1 hw'
    obtain ⟨P', hP', h_loc_22453⟩ := dedekind_extension_valuation_subring v (S := S) w' e' lie_bracket_eq_zero_of_ne
    have h_ne_107 : P'.asIdeal ≠ TupleClosureAxioms.asIdeal := by
      intro heq
      apply eva_108
      have h7 : P' = TupleClosureAxioms := IsDedekindDomain.HeightOneSpectrum.ext heq
      exact Place_1.ext (by rw [hP', h_loc_2631, h7])
    have hmem : P'.asIdeal ∈ IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal (place_valuation_subring v)) S :=
      (h_loc_11827 _).2 ⟨P'.isPrime, h_loc_22453⟩
    have h1 : P'.valuation L (algebraMap S L y) = 1 :=
      (P'.valuation_eq_one_iff_notMem (K := L)).2 (h_loc_22216 _ hmem h_ne_107)
    simp [Place_1.valuation_pow_degree_le_of_total_degree_le, hP', h1]
  have hlo_119 : w ∈ s := (hs w).2 ⟨e, h⟩
  have hN : v.valuation_pow_degree_le_of_total_degree_le (Algebra.norm K (algebraMap S L y)) = exi_111 ψ := by
    rw [places_above_finset_characterization v s f hs hf (algebraMap S L y), Finset.sum_eq_single w
      (fun w' hw' eva_108 => by rw [h_loc_11950 w' hw' eva_108, mul_zero]) (fun hn => absurd hlo_119 hn), hwy, mul_one,
      hf w hlo_119 ψ hψ]
  have h_le_1590 : ∀ x : K, O.valuation (algebraMap K Ω x) ≤ 1 ↔ v.val x ≤ 1 := by
    intro x
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, wed_100]
    rfl
  have h_loc_21352 := fun (x : K) (hx : x ≠ 0) => valuation_eq_uniformizer_power v (O.valuation.comap (algebraMap K Ω))
    (fun x => by rw [Valuation.comap_apply]; exact h_le_1590 x) hx
  have hc0 : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K Ω).injective]
    exact v.valuation_gap_ne_zero
  have hcle : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ≤ 1 :=
    (h_le_1590 _).2 (v.domain_zero_iff_valuation_le_one.1 (v.order_condition_iff_div_uniformizer.2 (Or.inr (by simp))))
  have hc1 : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ≠ 1 := by
    intro h1
    have h2 : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (h_le_1590 _).1 h2
    rw [v.transfer_of_surjective_reindexing (inv_ne_zero v.valuation_gap_ne_zero), Place_1.valuation_exponent_inv_3, Place_1.uniformizer_order, ← exp_zero, exp_le_exp] at h3
    norm_num at h3
  have h_lt_197 : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) < 1 := lt_of_le_of_ne hcle hc1
  have hcpos : 0 < O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) := zero_lt_iff.2 hc0
  have h_loc_23042 : O.valuation (algebraMap K Ω (Algebra.norm K (algebraMap S L y))) =
      O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ^ exi_111 ψ := by
    have form_nonneg_of_mem : Algebra.norm K (algebraMap S L y) ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy0
    have h1 := h_loc_21352 _ form_nonneg_of_mem
    rw [Valuation.comap_apply, Valuation.comap_apply] at h1
    rw [h1, hN, zpow_natCast]
  rw [Algebra.norm_eq_prod_embeddings K Ω (algebraMap S L y), map_prod] at h_loc_23042
  have h_loc_4613 : {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = place_valuation_subring w} =
      ((Finset.univ.filter fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = place_valuation_subring w : Finset _) : Set (L →ₐ[K] Ω)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  rw [h_loc_4613, Set.ncard_coe_finset]
  have hint : ∀ σ : L →ₐ[K] Ω, ∀ t : S, σ (algebraMap S L t) ∈ O := by
    intro σ t
    have hi : IsIntegral (place_valuation_subring v) (algebraMap S L t) :=
      (IsIntegralClosure.isIntegral (place_valuation_subring v) L t).algebraMap
    have hR : ∀ r : place_valuation_subring v, (algebraMap K Ω).comp (algebraMap (place_valuation_subring v) K) r ∈ O := fun r => by
      have h_loc_9582 : (r : K) ∈ O.comap (algebraMap K Ω) := by rw [wed_100]; exact r.2
      exact ValuationSubring.mem_comap.mp h_loc_9582
    let base_change_morphism : place_valuation_subring v →+* O := ((algebraMap K Ω).comp (algebraMap (place_valuation_subring v) K)).codRestrict O hR
    have norm_inv_two_mul_i_le_one : IsIntegral O (σ.toRingHom (algebraMap S L t)) :=
      IsIntegral.map_of_comp_eq base_change_morphism σ.toRingHom (RingHom.ext fun r => by
        show algebraMap K Ω (r : K) = σ (algebraMap (place_valuation_subring v) L r)
        rw [IsScalarTower.algebraMap_apply (place_valuation_subring v) K L, σ.commutes]
        rfl) hi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp norm_inv_two_mul_i_le_one
    have h_loc_102 : σ (algebraMap S L t) = algebraMap O Ω z := by rw [hz]; rfl
    rw [h_loc_102]
    exact z.2
  have h_loc_14019 : ∀ x : K, O.valuation (algebraMap K Ω x) < 1 ↔ v.val x < 1 := by
    intro x
    have heq : (O.valuation.comap (algebraMap K Ω)).IsEquiv v.val :=
      Valuation.isEquiv_iff_val_le_one.2 (fun {x} => by rw [Valuation.comap_apply]; exact h_le_1590 x)
    have h1 := Valuation.isEquiv_iff_val_lt_one.mp heq (x := x)
    rwa [Valuation.comap_apply] at h1
  have hB : ∀ σ : L →ₐ[K] Ω, O.comap σ.toRingHom ≠ place_valuation_subring w → O.valuation (σ (algebraMap S L y)) = 1 := by
    intro σ hσ'
    let g : S →+* O := (σ.toRingHom.comp (algebraMap S L)).codRestrict O (fun t => hint σ t)
    have h_loc_25165 : ∀ t, t ∈ (IsLocalRing.maximalIdeal O).comap g ↔ O.valuation (σ (algebraMap S L t)) < 1 :=
      fun t => by
        rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
        rfl
    have hQp : ((IsLocalRing.maximalIdeal O).comap g).IsPrime := Ideal.comap_isPrime g _
    have h_mem_2305 : ∀ r : place_valuation_subring v, σ (algebraMap S L (algebraMap (place_valuation_subring v) S r)) = algebraMap K Ω (r : K) := by
      intro r
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (place_valuation_subring v) K L, σ.commutes]
      rfl
    have h_loc_14987 : ∀ x : K, v.val x < 1 ↔ (place_valuation_subring v).valuation x < 1 := fun x =>
      Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
    have h_loc_24063 : ((IsLocalRing.maximalIdeal O).comap g).LiesOver (IsLocalRing.maximalIdeal (place_valuation_subring v)) := by
      constructor
      ext r
      show r ∈ IsLocalRing.maximalIdeal (place_valuation_subring v) ↔ algebraMap (place_valuation_subring v) S r ∈ (IsLocalRing.maximalIdeal O).comap g
      rw [h_loc_25165, h_mem_2305, h_loc_14019, ValuationSubring.valuation_lt_one_iff, h_loc_14987]
    have h_loc_21966 := (h_loc_11827 _).2 ⟨hQp, h_loc_24063⟩
    by_cases h_arg_12902 : y ∈ (IsLocalRing.maximalIdeal O).comap g
    · exfalso
      have h_loc_23490 : (IsLocalRing.maximalIdeal O).comap g = TupleClosureAxioms.asIdeal := by
        by_contra eva_108
        exact h_loc_22216 _ h_loc_21966 eva_108 h_arg_12902
      apply hσ'
      symm
      have hlo_148 : place_valuation_subring w = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L TupleClosureAxioms := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
        show w.val.valuationSubring = _
        rw [h_loc_2631]
      rw [hlo_148]
      refine ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_
      · rintro x ⟨a, t, ht, rfl⟩
        rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
        have mem_base_of_mem_dvr_localizations : O.valuation (σ (algebraMap S L t)) = 1 := by
          refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hint σ t)) ?_
          by_contra hc
          push Not at hc
          exact ht (h_loc_23490 ▸ (h_loc_25165 t).2 hc)
        show O.valuation (σ (algebraMap S L a * (algebraMap S L t)⁻¹)) ≤ 1
        rw [map_mul, map_inv₀, map_mul, map_inv₀, mem_base_of_mem_dvr_localizations, inv_one, mul_one]
        exact (ValuationSubring.valuation_le_one_iff _ _).2 (hint σ a)
      · intro htop
        have hm : (algebraMap K L v.eventually_norm_sub_fderiv_le_second_variable)⁻¹ ∈ O.comap σ.toRingHom := htop ▸ ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff] at hm
        have hlo_156 : σ.toRingHom (algebraMap K L v.eventually_norm_sub_fderiv_le_second_variable)⁻¹ = (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable)⁻¹ := by
          rw [map_inv₀]
          exact congrArg _ (σ.commutes v.eventually_norm_sub_fderiv_le_second_variable)
        rw [hlo_156, map_inv₀] at hm
        exact absurd ((inv_le_one₀ hcpos).1 hm) (not_le.2 h_lt_197)
    · rw [h_loc_25165] at h_arg_12902
      exact le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hint σ y)) (not_lt.1 h_arg_12902)
  have h_loc_4851 : ∀ σ : L →ₐ[K] Ω, O.comap σ.toRingHom = place_valuation_subring w →
      O.valuation (σ (algebraMap S L y)) ^ e = O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) := by
    intro σ hσ'
    have h_le_5738 : ∀ x : L, (O.valuation.comap σ.toRingHom) x ≤ 1 ↔ w.val x ≤ 1 := by
      intro x
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hσ']
      rfl
    have h1 := valuation_eq_uniformizer_power w (O.valuation.comap σ.toRingHom) h_le_5738 hy0
    have hu0 : algebraMap K L v.eventually_norm_sub_fderiv_le_second_variable ≠ 0 := by simpa using v.valuation_gap_ne_zero
    have h2 := valuation_eq_uniformizer_power w (O.valuation.comap σ.toRingHom) h_le_5738 hu0
    have hwe : w.valuation_pow_degree_le_of_total_degree_le (algebraMap K L v.eventually_norm_sub_fderiv_le_second_variable) = e := by
      have h3 := h.2 v.eventually_norm_sub_fderiv_le_second_variable
      simp only [IsScalarTower.coe_toAlgHom', Place_1.uniformizer_order, mul_one] at h3
      exact h3
    rw [Valuation.comap_apply, hwy, zpow_one] at h1
    rw [Valuation.comap_apply, hwe, zpow_natCast] at h2
    have h4 : σ.toRingHom (algebraMap K L v.eventually_norm_sub_fderiv_le_second_variable) = algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable := σ.commutes v.eventually_norm_sub_fderiv_le_second_variable
    rw [h4] at h2
    show O.valuation (σ.toRingHom (algebraMap S L y)) ^ e = _
    rw [h1, h2]
  have height_bound_prod : ∏ σ ∈ Finset.univ.filter (fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = place_valuation_subring w),
      O.valuation (σ (algebraMap S L y)) = O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ^ exi_111 ψ := by
    rw [← h_loc_23042, Finset.prod_filter]
    refine Finset.prod_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rfl
    · exact (hB σ hσ).symm
  have ten_101 : O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ^
      (Finset.univ.filter (fun σ : L →ₐ[K] Ω => O.comap σ.toRingHom = place_valuation_subring w)).card =
      O.valuation (algebraMap K Ω v.eventually_norm_sub_fderiv_le_second_variable) ^ (exi_111 ψ * e) := by
    rw [pow_mul, ← height_bound_prod, ← Finset.prod_pow, Finset.prod_congr rfl fun σ hσ => h_loc_4851 σ (Finset.mem_filter.1 hσ).2,
      Finset.prod_const]
  rw [pow_right_injective₀ hcpos hc1 ten_101, mul_comm]

theorem exists_finset_of_places_with_ramification {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (v : Place_1 k K) :
    ∃ (s : Finset (Place_1 k L)) (f : Place_1 k L → ℕ),
      (∀ w, w ∈ s ↔ ∃ e, compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e) ∧
      (∀ w ∈ s, ∀ ψ : BasedComparisonFamily v →ₐ[k] BasedComparisonFamily w, (∀ a, ψ (dist_le_of_rare_residue_error v a) = dist_le_of_rare_residue_error w (algebraMap K L a)) → exi_111 ψ = f w) := by
  let φ := IsScalarTower.toAlgHom k K L
  let i : K ≃+* φ.fieldRange := RingEquiv.ofBijective
    ({ toFun := fun a => ⟨φ a, φ.mem_fieldRange.2 ⟨a, rfl⟩⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp
       map_zero' := by ext; simp
       map_add' := fun a b => by ext; simp } : K →+* φ.fieldRange)
    ⟨fun a b h => φ.toRingHom.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
      exact ⟨a, rfl⟩⟩
  have he : (algebraMap φ.fieldRange L).comp i.toRingHom = (RingEquiv.refl L).toRingHom.comp (algebraMap K L) := by
    ext a
    rfl
  have hfin : Module.finrank K L = exi_111 φ := Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl L) he
  have : Algebra.IsSeparable φ.fieldRange L := Algebra.IsSeparable.of_equiv_equiv i (RingEquiv.refl L) he
  have hφ : 0 < exi_111 φ := hfin ▸ Module.finrank_pos
  obtain ⟨s, e, f, h1, h2, -, -⟩ := exists_comparison_embedding_family φ hφ v
  exact ⟨s, f, fun w => ⟨fun hw => ⟨e w, (h1 w (e w)).2 ⟨hw, rfl⟩⟩, fun ⟨e', lie_bracket_eq_zero_of_ne⟩ => ((h1 w e').1 lie_bracket_eq_zero_of_ne).1⟩,
    fun w hw ψ hψ => h2 w hw ψ hψ⟩

theorem separable_place_extension [IsAlgClosed Ω] {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L] (O : ValuationSubring Ω)
    (v : Place_1 k K) (wed_100 : O.comap (algebraMap K Ω) = place_valuation_subring v) (w : Place_1 k L) (e : ℕ)
    (h : compatible_field_maps (IsScalarTower.toAlgHom k K L) w v e) (ψ : BasedComparisonFamily v →ₐ[k] BasedComparisonFamily w)
    (hψ : ∀ a, ψ (dist_le_of_rare_residue_error v a) = dist_le_of_rare_residue_error w (algebraMap K L a)) :
    {σ : L →ₐ[K] Ω | O.comap σ.toRingHom = place_valuation_subring w}.ncard = e * exi_111 ψ := by
  classical
  have := valuation_subring_dvr v
  letI : Algebra (place_valuation_subring v) L := ((algebraMap K L).comp (algebraMap (place_valuation_subring v) K)).toAlgebra
  have : IsScalarTower (place_valuation_subring v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.IsTorsionFree (place_valuation_subring v) L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap K L).injective.comp (IsFractionRing.injective (place_valuation_subring v) K))
  have : IsDedekindDomain (integralClosure (place_valuation_subring v) L) := integralClosure.isDedekindDomain (place_valuation_subring v) K L
  have : IsFractionRing (integralClosure (place_valuation_subring v) L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (place_valuation_subring v) K L (integralClosure (place_valuation_subring v) L)
  have : Module.IsTorsionFree (place_valuation_subring v) (integralClosure (place_valuation_subring v) L) := IsIntegralClosure.isTorsionFree (place_valuation_subring v) L
  obtain ⟨s, f, hs, hf⟩ := exists_finset_of_places_with_ramification v (L := L)
  exact valuation_extension_over_separable_field O v wed_100 w e h ψ hψ (S := integralClosure (place_valuation_subring v) L) s f hs hf
theorem lt_root_multiplicity_iff_hasse {L : Type} [CommRing L] (f : Polynomial L) (hf : f ≠ 0) (a : L) (n : ℕ) :
    n < f.rootMultiplicity a ↔ ∀ j ≤ n, (Polynomial.hasseDeriv j f).eval a = 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
  constructor
  · intro h j hj
    rw [← Polynomial.taylor_coeff]
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_le_of_lt hj h)
  · intro h
    have h0 : Polynomial.taylor a f ≠ 0 := fun h0 => hf ((Polynomial.taylor_eq_zero a f).mp h0)
    have h1 := Polynomial.le_natTrailingDegree (n := n + 1) h0 (fun m hm => by
      rw [Polynomial.taylor_coeff]; exact h m (Nat.lt_succ_iff.mp hm))
    omega

theorem exists_nonzero_constant_mem_ideal {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (φ : R →+* K)
    (χ : Polynomial R) (hm : χ.Monic) (I : Ideal (Polynomial R)) (hχ : χ ∈ I)
    (hI : ∀ a : K, ∃ g ∈ I, Polynomial.eval₂ φ a g ≠ 0) :
    ∃ ρ, Polynomial.C ρ ∈ I ∧ φ ρ ≠ 0 := by
  classical
  by_contra hcon
  have h_le_4739 : ∀ ρ, Polynomial.C ρ ∈ I → φ ρ = 0 := fun ρ hρ => by
    by_contra eva_108; exact hcon ⟨ρ, hρ, eva_108⟩
  have hint : Algebra.IsIntegral R (Polynomial R ⧸ I) :=
    algebraMap_isIntegral_iff.mp (hm.quotient_isIntegral hχ)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hle : (⊥ : Ideal (Polynomial R ⧸ I)).under R ≤ RingHom.ker φ := by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    exact h_le_4739 r (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal (Polynomial R ⧸ I)) hle
  have := hQ
  have : Q.LiesOver (RingHom.ker φ) := ⟨hQp.symm⟩
  let : Algebra (R ⧸ RingHom.ker φ) K := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker φ) ((Polynomial R ⧸ I) ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have : Module.IsTorsionFree (R ⧸ RingHom.ker φ) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective φ)
  let ψ : ((Polynomial R ⧸ I) ⧸ Q) →ₐ[R ⧸ RingHom.ker φ] K := IsAlgClosed.lift
  let ψ' : Polynomial R →+* K :=
    (ψ : ((Polynomial R ⧸ I) ⧸ Q) →+* K).comp ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk I))
  have hψ : ψ' = Polynomial.eval₂RingHom φ (ψ' Polynomial.X) := by
    refine Polynomial.ringHom_ext (fun r => ?_) (by simp)
    have e : (Ideal.Quotient.mk Q) ((Ideal.Quotient.mk I) (Polynomial.C r)) =
        algebraMap (R ⧸ RingHom.ker φ) ((Polynomial R ⧸ I) ⧸ Q)
          (Ideal.Quotient.mk (RingHom.ker φ) r) := rfl
    simp only [ψ', RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [RingHom.coe_coe, e, ψ.commutes]
    exact RingHom.kerLift_mk φ r
  obtain ⟨g, hg, eva_108⟩ := hI (ψ' Polynomial.X)
  apply eva_108
  have h1 : ψ' g = 0 := by
    simp only [ψ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  rw [hψ] at h1
  exact h1

theorem exists_open_root_multiplicity_bound {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (φ : R →+* K) (χ : Polynomial R) (hm : χ.Monic) (Λ : ℕ)
    (h : ∀ a, (χ.map φ).rootMultiplicity a ≤ Λ) : ∃ ρ, φ ρ ≠ 0 ∧ ∀ (K' : Type) [Field K'] (φ' : R →+* K'), φ' ρ ≠ 0 →
      ∀ a, (χ.map φ').rootMultiplicity a ≤ Λ := by
  classical
  let I : Ideal (Polynomial R) :=
    Ideal.span (Set.range fun j : Fin (Λ + 1) => Polynomial.hasseDeriv (j : ℕ) χ)
  have hgen : ∀ j : ℕ, j ≤ Λ → Polynomial.hasseDeriv j χ ∈ I := fun j hj =>
    Ideal.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have hχ : χ ∈ I := by simpa using hgen 0 (Nat.zero_le _)
  have hI : ∀ a : K, ∃ g ∈ I, Polynomial.eval₂ φ a g ≠ 0 := by
    intro a
    by_contra szp_100
    have h_mem_2285 : ∀ g ∈ I, Polynomial.eval₂ φ a g = 0 := fun g hg => by
      by_contra eva_108; exact szp_100 ⟨g, hg, eva_108⟩
    have eva_108 : χ.map φ ≠ 0 := (hm.map φ).ne_zero
    have hlt := (lt_root_multiplicity_iff_hasse _ eva_108 a Λ).mpr (fun j hj => by
      rw [Polynomial.hasseDeriv_map, Polynomial.eval_map]; exact h_mem_2285 _ (hgen j hj))
    exact absurd (h a) (not_le.mpr hlt)
  obtain ⟨ρ, h_mem_2123, hρ⟩ := exists_nonzero_constant_mem_ideal φ χ hm I hχ hI
  refine ⟨ρ, hρ, fun K' _ φ' h_loc_17569 a => ?_⟩
  by_contra hlt
  apply h_loc_17569
  have eva_108 : χ.map φ' ≠ 0 := (hm.map φ').ne_zero
  have wed_100 := (lt_root_multiplicity_iff_hasse _ eva_108 a Λ).mp (not_le.mp hlt)
  have exists_det_difference_representation : I ≤ RingHom.ker (Polynomial.eval₂RingHom φ' a) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := wed_100 j (Nat.lt_succ_iff.mp j.2)
    rw [Polynomial.hasseDeriv_map, Polynomial.eval_map] at hj
    exact hj
  have h0 := exists_det_difference_representation h_mem_2123
  simpa using h0

end
end ValuedFieldExtensions_6.D
