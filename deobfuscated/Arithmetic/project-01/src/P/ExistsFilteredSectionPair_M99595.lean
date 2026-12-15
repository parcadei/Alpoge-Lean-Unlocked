import P.ArithmeticAction_M01324
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.K
open MvPolynomial Module Set
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

theorem algebraic_sup_closure_iff_adjoin {z : ι → Ω} {a : Ω} : NaturalScalarFamilyCondition k z a ↔ a ∈ (AlgebraicIndependent.matroid k Ω).closure (range z) := by
  rw [AlgebraicIndependent.matroid_closure_eq]; rfl
theorem NaturalScalarFamilyCondition.trans {t : σ → Ω} {z : ι → Ω} {a : Ω} (ha : NaturalScalarFamilyCondition k z a) (h : ∀ i, NaturalScalarFamilyCondition k t (z i)) : NaturalScalarFamilyCondition k t a :=
  algebraic_sup_closure_iff_adjoin.2 (Matroid.closure_subset_closure_of_subset_closure (range_subset_iff.2 fun i => algebraic_sup_closure_iff_adjoin.1 (h i)) (algebraic_sup_closure_iff_adjoin.1 ha))
theorem parametric_data_aeval (z : ι → Ω) (P : MvPolynomial ι k) : NaturalScalarFamilyCondition k z (aeval z P) :=
  isAlgebraic_algebraMap (R := Algebra.adjoin k (range z)) ⟨_, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩⟩
theorem parametric_polynomial_coordinate (z : ι → Ω) (i : ι) : NaturalScalarFamilyCondition k z (z i) := aeval_X (R := k) z i ▸ parametric_data_aeval z (X i)
theorem algebraic_of_affine_coordinates {t : σ → Ω} {z : ι → Ω} (h : ∀ i, NaturalScalarFamilyCondition k t (z i)) : exi_111 k z ≤ exi_111 k t :=
  (Matroid.eRk_mono _ (range_subset_iff.2 fun i => algebraic_sup_closure_iff_adjoin.1 (h i))).trans_eq (Matroid.eRk_closure_eq _ _)
theorem rank_le_card_of_minor [Fintype σ] (t : σ → Ω) : exi_111 k t ≤ Fintype.card σ := (Matroid.eRk_le_encard _ _).trans (by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp))
theorem algebraic_independent_iff_eval_matrix [Fintype σ] {t : σ → Ω} : AlgebraicIndependent k t ↔ (Fintype.card σ : ℕ∞) ≤ exi_111 k t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [exi_111, Matroid.Indep.eRk_eq_encard (M := AlgebraicIndependent.matroid k Ω) h.to_subtype_range, ← image_univ,
      h.injective.encard_image]
    simp
  · have e : (t '' univ).encard = (univ : Set σ).encard := (encard_image_le _ _).antisymm (by
      rw [image_univ]; exact le_trans (by simp) (h.trans (Matroid.eRk_le_encard _ _)))
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq e))
      ((Matroid.indep_iff_eRk_eq_encard_of_finite (M := AlgebraicIndependent.matroid k Ω) (finite_range t)).2
        ((Matroid.eRk_le_encard _ _).antisymm (le_trans ?_ h)))
    rw [← image_univ, e]; simp
theorem exists_filtered_section_pair [Fintype ι] (z : ι → Ω) {J : Finset ι} (h : AlgebraicIndependent k fun i : J => z i) :
    ∃ I : Finset ι, J ⊆ I ∧ (AlgebraicIndependent k fun i : I => z i) ∧ ∀ i, NaturalScalarFamilyCondition k (fun i : I => z i) (z i) := by
  classical
  obtain ⟨I, a, b⟩ := (toFinite {I : Finset ι | AlgebraicIndependent k fun i : I => z i}).exists_le_maximal h
  refine ⟨I, a, b.1, fun i => by_contra fun n => ?_⟩
  have hi : i ∉ I := fun hi => n (parametric_polynomial_coordinate (fun i : I => z i) ⟨i, hi⟩)
  have := (AlgebraicIndepOn.insert_iff (x := z) (s := I) hi).2 ⟨b.1, by rw [image_eq_range]; exact n⟩
  rw [← Finset.coe_insert] at this
  exact hi (b.2 this (Finset.subset_insert i I) (Finset.mem_insert_self i I))
theorem algebraic_independent_aeval_transfer {z : ι → Ω} {z' : ι → Ω'} (h : eval_eq_zero_of_mapped_theta_vanishing k z' ≤ eval_eq_zero_of_mapped_theta_vanishing k z) (w : σ → MvPolynomial ι k)
    (hi : AlgebraicIndependent k fun a => aeval z (w a)) : AlgebraicIndependent k fun a => aeval z' (w a) :=
  algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hi P
    ((comp_aeval_apply w (aeval z) P).symm.trans (h ((comp_aeval_apply w (aeval z') P).trans hP)))
theorem ideal_eq_of_evaluation_tests {z : ι → Ω} {P : Ideal (MvPolynomial ι k)} (h : eval_eq_zero_of_mapped_theta_vanishing k z ≤ P) (w : σ → MvPolynomial ι k)
    (ha : ∀ i, NaturalScalarFamilyCondition k (fun a => aeval z (w a)) (z i)) (hP : ∀ c : MvPolynomial σ k, aeval w c ∈ P → aeval w c ∈ eval_eq_zero_of_mapped_theta_vanishing k z) :
    P ≤ eval_eq_zero_of_mapped_theta_vanishing k z := fun g hg => by_contra fun n => by
  haveI : (eval_eq_zero_of_mapped_theta_vanishing k z).IsPrime := RingHom.ker_isPrime _
  obtain ⟨χ, h0, e⟩ := (parametric_data_aeval z g).trans ha
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := (aeval fun a => aeval z (w a) :
    MvPolynomial σ k →ₐ[k] Ω).toRingHom) (χ.map (algebraMap _ Ω))).2 fun i => by
      rw [Polynomial.coeff_map]; exact (Algebra.adjoin_range_eq_range_aeval k _).le (χ.coeff i).2)
  refine (Ideal.comap_lt_comap_of_root_mem_sdiff (f := (aeval w : MvPolynomial σ k →ₐ[k] _).toRingHom) h ⟨hg, n⟩ (p := p)
    (fun e0 => h0 ((Polynomial.map_eq_zero_iff Subtype.val_injective).1 (hp.symm.trans (Polynomial.ext fun i => ?_)))) ?_).not_ge hP
  · rw [Polynomial.coeff_map]
    exact (comp_aeval_apply w (aeval z) _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.1
      ((Polynomial.coeff_map _ i).symm.trans (congrArg (Polynomial.coeff · i) e0)))
  · refine (Polynomial.hom_eval₂ p _ (aeval z : _ →ₐ[k] Ω).toRingHom g).trans (Eq.trans ?_ e)
    rw [← Polynomial.eval_map_algebraMap, ← hp, Polynomial.eval_map]
    exact congrArg (fun f => p.eval₂ f _) (RingHom.ext (comp_aeval_apply w (aeval z)))
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem top_iff_mem_minimal_primes {z : ι → Ω} : Top S z ↔ eval_eq_zero_of_mapped_theta_vanishing k z ∈ (Ideal.span S).minimalPrimes := by
  refine ⟨fun h => ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 h.1⟩, fun P hP le => ?_⟩, fun h => ⟨Ideal.span_le.1 h.1.2,
    fun K _ _ _ z' a b => ?_⟩⟩
  · obtain ⟨K, _, _, _, z', rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hP.1
    obtain ⟨I, -, ist_101, ite_101⟩ := exists_filtered_section_pair (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨I', eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_filtered_section_pair (k := k) z' (J := I) (by simpa using algebraic_independent_aeval_transfer le (fun i : I => X i.1) (by simpa))
    have := ((algebraic_independent_iff_eval_matrix.1 derivation_coordinate_eq_sum).trans (algebraic_of_affine_coordinates fun i => parametric_polynomial_coordinate z' i.1)).trans ((h.2 K z' (Ideal.span_le.1 hP.2) le).trans
      ((algebraic_of_affine_coordinates ite_101).trans (rank_le_card_of_minor _)))
    obtain rfl := Finset.eq_of_subset_of_card_le eventually_eq_of_equal_invariants (by simpa using this)
    refine ideal_eq_of_evaluation_tests le (fun i : I => X i.1) (by simpa using deriv_eq_sub_base_value) fun c hc => ?_
    rw [algebraicIndependent_iff.1 ist_101 c (by simpa using (comp_aeval_apply _ (aeval z) c).symm.trans hc), map_zero]
    exact zero_mem _
  · obtain ⟨I, -, ist_101, ite_101⟩ := exists_filtered_section_pair (k := k) z' (J := ∅) algebraicIndependent_empty_type
    exact ((algebraic_of_affine_coordinates ite_101).trans (rank_le_card_of_minor _)).trans ((algebraic_independent_iff_eval_matrix.1 (algebraic_independent_aeval_transfer (h.2 ⟨RingHom.ker_isPrime _, Ideal.span_le.2 a⟩ b)
      (fun i : I => X i.1) (by simpa))).trans (algebraic_of_affine_coordinates fun i => parametric_data_aeval z _))
theorem homogeneous_ideal_dependence [Infinite k] {m : ℕ} (w : Fin m → Ω) (t : ι → Ω) (h : ∀ i, NaturalScalarFamilyCondition k w (t i)) : ∃ c : Fin m → ι → k,
    ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O fun a => ∑ i, c a i • t i) := by
  obtain ⟨u, h1, h2⟩ := ValuedFieldExtensions_6.D.exists_bounded_coordinate_family_3 (k := k) ⊥
    ((algebraicClosure (adjoin k (range w)) Ω).toSubfield.toIntermediateField fun c =>
      (algebraicClosure (adjoin k (range w)) Ω).algebraMap_mem ⟨c, (bot_le (a := adjoin k (range w))) c.2⟩) m
    (ciSup_le' fun s => by
      have i := ((s.2.map' (f := IntermediateField.val _) Subtype.val_injective).restrictScalars (algebraMap k _).injective)
      have := (Matroid.Indep.eRk_eq_encard (M := AlgebraicIndependent.matroid k Ω) i.to_subtype_range).ge.trans
        ((algebraic_of_affine_coordinates (t := w) fun a => IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 a.1.2)).trans
          (rank_le_card_of_minor w))
      rw [← Cardinal.mk_range_eq _ i.injective, ← Cardinal.toENat_le_natCast]
      rwa [Fintype.card_fin] at this) _ ι t le_rfl
    fun i => mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (h i))
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (h1 a)
  refine ⟨c, fun O hO => (funext hc : _ = u) ▸ h2 O fun x => ?_⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2
  exact (hy ▸ hO y : (x : Ω) ∈ O)
theorem valuation_le_sup_1 (O : ValuationSubring Ω) (t : ι → Ω) (i : ι) : O.valuation (t i) ≤ sup_coordinate_valuation O t :=
  Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
theorem mem_of_sup_coordinate_le [Fintype σ] {O : ValuationSubring Ω} {t : ι → Ω} {u : σ → Ω} (h : sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u))
    (hu : ∀ a, u a ∈ O) (i : ι) : t i ∈ O := (O.valuation_le_one_iff _).1 (((valuation_le_sup_1 O t i).trans h).trans
      (max_le le_rfl (Finset.sup_le fun a _ => (O.valuation_le_one_iff _).2 (hu a))))
theorem is_integral_adjoin_of_change_generators [Fintype σ] {t : ι → Ω} {u : σ → Ω} (h : ∀ O, Over k O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u)) {a : Ω}
    (ha : IsIntegral (Algebra.adjoin k (range t)) a) : IsIntegral (Algebra.adjoin k (range u)) a :=
  (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).2 fun O hO => (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).1 ha O fun b hb => by
    have o : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k t).le hb
    exact ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs o (mem_of_sup_coordinate_le (h O o) fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)) P
theorem finite_place_sum_aeval (z : ι → Ω) {P : MvPolynomial ι k} (h : P.totalDegree ≤ T) : finite_place_sum k z T (aeval z P) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _))).trans ((Finset.prod_le_prod' fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left' ((valuation_le_sup_1 O z i).trans (le_max_right 1 _)) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hd).trans h)
theorem exists_minimal_prime_separators {I p : Ideal (MvPolynomial ι k)} (hp : p ∈ I.minimalPrimes) (c : MvPolynomial ι k → Prop)
    (h : ∀ Q ∈ I.minimalPrimes, ¬ Q ≤ p → ∃ r ∈ Q, r ∉ p ∧ c r) : ∃ (s : Finset (Ideal (MvPolynomial ι k))) (r : _ → MvPolynomial ι k),
      ↑s ⊆ I.minimalPrimes ∧ (∀ Q ∈ s, c (r Q)) ∧ ∏ Q ∈ s, r Q ∉ p ∧ ∀ P, P.IsPrime → I ≤ P → ∏ Q ∈ s, r Q ∉ P → p ≤ P := by
  classical
  choose! r r1 r2 add_le_mul_add_div using h
  haveI := hp.1.1
  have m : ∀ Q, Q ∈ (I.finite_minimalPrimes_of_isNoetherianRing _).toFinset.filter (¬ · ≤ p) ↔ Q ∈ I.minimalPrimes ∧ ¬ Q ≤ p :=
    fun Q => by simp
  refine ⟨_, r, fun Q hQ => ((m Q).1 hQ).1, fun Q hQ => add_le_mul_add_div Q ((m Q).1 hQ).1 ((m Q).1 hQ).2, fun e => ?_, fun P _ le n => ?_⟩
  · obtain ⟨Q, hQ, e⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact r2 Q ((m Q).1 hQ).1 ((m Q).1 hQ).2 e
  · obtain ⟨Q, hQ, e⟩ := Ideal.exists_minimalPrimes_le le
    exact (hp.2 hQ.1 (by_contra fun k => n (Ideal.prod_mem _ ((m Q).2 ⟨hQ, k⟩) (e (r1 Q hQ k))))).trans e
theorem zariski_main_of_parametric {z : ι → Ω} (f : τ → MvPolynomial ι k) (w : σ → MvPolynomial ι k)
    (hz : eval_eq_zero_of_mapped_theta_vanishing k z ∈ (Ideal.span (range f)).minimalPrimes) (ha : ∀ i, NaturalScalarFamilyCondition k (fun a => aeval z (w a)) (z i)) :
    Algebra.ZariskisMainProperty (Algebra.adjoin k (range (Sum.elim f w))) (eval_eq_zero_of_mapped_theta_vanishing k z) := by
  obtain ⟨s, r, -, -, r1, r2⟩ := exists_minimal_prime_separators hz (fun _ => True) fun Q _ h => by simpa using SetLike.not_le_iff_exists.1 h
  haveI := hz.1.1
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k (Algebra.adjoin k (range (Sum.elim f w))) (MvPolynomial ι k)
  haveI := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := Algebra.adjoin k (range (Sum.elim f w))) ⟨eval_eq_zero_of_mapped_theta_vanishing k z, hz.1.1⟩
    ⟨_, (PrimeSpectrum.basicOpen (∏ Q ∈ s, r Q)).2, Set.ext fun P => ⟨fun h => by
      have e : ∀ a ∈ Algebra.adjoin k (range (Sum.elim f w)), a ∈ P.1.1 ↔ a ∈ eval_eq_zero_of_mapped_theta_vanishing k z := fun a ha =>
        SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal P.2) ⟨a, ha⟩
      have le := r2 _ P.1.2 (Ideal.span_le.2 (range_subset_iff.2 fun j => (e _ (Algebra.subset_adjoin ⟨.inl j, rfl⟩)).2
        (hz.1.2 (Ideal.subset_span ⟨j, rfl⟩)))) h
      exact Subtype.ext (PrimeSpectrum.ext ((ideal_eq_of_evaluation_tests le w ha fun c => (e _ (Algebra.adjoin_mono (range_comp_subset_range
        Sum.inr (Sum.elim f w)) ((Algebra.adjoin_range_eq_range_aeval k w).ge ⟨c, rfl⟩))).1).antisymm le)), by rintro rfl; exact r1⟩⟩
  exact .of_finiteType _

end
end AlgebraicCoordinates_1.K
