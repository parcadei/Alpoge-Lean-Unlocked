import P.PowDvdOfMemSupSpan_M95212
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.K
open MvPolynomial Module Set
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem mem_vanishing_ideal_iff_aeval_eq_zero {y : ι → Ω} {P : MvPolynomial ι k} : P ∈ eval_eq_zero_of_mapped_theta_vanishing k y ↔ aeval y P = 0 := RingHom.mem_ker
theorem exists_irreducible_mem_prime {I : Ideal (MvPolynomial ι k)} (hI : I.IsPrime) {P} (h : P ∈ I) (h0 : P ≠ 0) : ∃ R ∈ I, Irreducible R :=
  (hI.exists_mem_prime_of_ne_bot fun e => h0 (e.le h)).imp fun _ h => ⟨h.1, h.2.irreducible⟩
omit [Fintype ι] in
theorem degree_of_le_of_dvd {R P : MvPolynomial σ k} (h : R ∣ P) (h0 : P ≠ 0) (l : σ) : R.degreeOf l ≤ P.degreeOf l := by
  obtain ⟨Q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact Nat.le_add_right _ _
omit [Fintype ι] in
theorem degree_of_rename_outside_range (f : τ → σ) (P : MvPolynomial τ k) {l : σ} (h : ∀ a, f a ≠ l) : (rename f P).degreeOf l = 0 := by
  classical
  refine not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 fun m => ?_)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ m)
  exact h a e
omit [Fintype ι] in
theorem aeval_mem_intermediate_field (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (z : ι → Ω)
    (P : MvPolynomial ι k) : aeval z P ∈ adjoin F (range z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k F]; exact IntermediateField.algebraMap_mem _ _
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
omit [Fintype ι] in
theorem NaturalScalarFamilyCondition.matrix_bound_of_split_map {t : σ → Ω} {a : Ω} (φ : Ω →ₐ[k] Ω') (h : NaturalScalarFamilyCondition k (φ ∘ t) (φ a)) : NaturalScalarFamilyCondition k t a := by
  rw [NaturalScalarFamilyCondition, range_comp, ← AlgHom.map_adjoin] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom h (φ.subalgebraMap_surjective _)
    φ.injective rfl
theorem polynomial_growth_of_independent_eval [CharZero k] [Fintype σ] (hT : 1 ≤ T) (hS : PolynomialGrowthFiltration S T) (y : Option σ → MvPolynomial ι k)
    (hy : ∀ a, (y a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (hi : AlgebraicIndependent k fun a => aeval z (y (some a)))
    (ha : ∀ i, NaturalScalarFamilyCondition k (fun a => aeval z (y (some a))) (z i)) : ∃ R : MvPolynomial (Option σ) k, Irreducible R ∧
      R.totalDegree ≤ (Fintype.card ι + 1) * T ^ Fintype.card ι ∧ ∀ P, aeval (fun a => aeval z (y a)) P = 0 ↔ R ∣ P := by
  classical
  obtain ⟨P₀, p1, p0⟩ : ∃ P : MvPolynomial (Option σ) k, aeval (fun a => aeval z (y a)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    have := (algebraic_independent_iff_eval_matrix.1 (algebraicIndependent_iff.2 h)).trans ((algebraic_of_affine_coordinates fun a => (parametric_data_aeval z _).trans ha).trans (rank_le_card_of_minor _))
    rw [Fintype.card_option] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ := exists_irreducible_mem_prime (I := eval_eq_zero_of_mapped_theta_vanishing k fun a => aeval z (y a)) (RingHom.ker_isPrime _) (mem_vanishing_ideal_iff_aeval_eq_zero.2 p1) p0
  rw [mem_vanishing_ideal_iff_aeval_eq_zero] at tendsto_inv_pow_at_top_zero
  have cd : ∀ l : Option σ, Fintype.card {b // b ≠ l} = Fintype.card σ := fun l => by simp
  have exists_monic_division_degree_bound := (pow_dvd_of_mem_sup_span (y := fun a => aeval z (y a)) none (algebraic_independent_iff_eval_matrix.2 ((Nat.cast_le.2 (cd none).le).trans ((algebraic_independent_iff_eval_matrix.1 hi).trans
    (algebraic_of_affine_coordinates (t := fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) fun a =>
      parametric_polynomial_coordinate (fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) ⟨some a, Option.some_ne_none a⟩)))) hR tendsto_inv_pow_at_top_zero).1
  refine ⟨R, hR, Finset.sup_le fun m hm => ?_, fun P => ⟨exists_monic_division_degree_bound P, fun ⟨Q, e⟩ => by rw [e, map_mul, tendsto_inv_pow_at_top_zero, zero_mul]⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ (T ^ Fintype.card ι) fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans
    (Nat.mul_le_mul_right _ (by
      rw [Finset.card_univ, Fintype.card_option]
      exact Nat.succ_le_succ (Nat.cast_le.1 ((algebraic_independent_iff_eval_matrix.1 hi).trans ((algebraic_of_affine_coordinates fun a => parametric_data_aeval z _).trans (rank_le_card_of_minor z))))))
  by_cases d : R.degreeOf l = 0
  · exact d.trans_le (Nat.zero_le _)
  have rel_index_eq_map_mul_ker : AlgebraicIndependent k fun b : {b // b ≠ l} => aeval z (y b) := algebraicIndependent_iff.2 fun P hP =>
    by_contra fun n => d (Nat.le_zero.1 ((degree_of_le_of_dvd (exists_monic_division_degree_bound (rename Subtype.val P) (by rwa [aeval_rename]))
      (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) l).trans_eq
        (degree_of_rename_outside_range _ _ fun a => a.2)))
  have al : ∀ i, NaturalScalarFamilyCondition k (fun b : {b // b ≠ l} => aeval z (y b)) (z i) := fun i => by_contra fun n => by
    have := (algebraic_independent_iff_eval_matrix.1 (AlgebraicIndependent.option_iff.2 ⟨rel_index_eq_map_mul_ker, n⟩)).trans ((algebraic_of_affine_coordinates (t := fun a => aeval z (y (some a))) (by
      rintro (_ | b); exacts [ha i, (parametric_data_aeval z _).trans ha])).trans (rank_le_card_of_minor _))
    rw [Fintype.card_option, cd] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  let φ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨F, _, _, _, _, f1, f2⟩ := (pow_dvd_of_mem_sup_span (y := φ ∘ fun a => aeval z (y a)) l (rel_index_eq_map_mul_ker.map' φ.injective) hR
    (by rw [ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_comp_alg_hom, tendsto_inv_pow_at_top_zero, map_zero])).2
  obtain ⟨_, map_ring_bifiltration_exp_mul_exp⟩ := parametric_polynomial_of_integral_coordinates hT hS (fun b : {b // b ≠ l} => y b) (fun b => hy b) (hz.map φ)
    (fun i => by simp only [ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_comp_alg_hom]; exact (al i).map φ) F fun b => by rw [ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_comp_alg_hom]; exact f1 b b.2
  have mem := aeval_mem_intermediate_field F (φ ∘ z) (y l)
  rw [ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_comp_alg_hom] at mem
  have := (minpoly.natDegree_le (⟨_, mem⟩ : adjoin F (range (φ ∘ z)))).trans map_ring_bifiltration_exp_mul_exp
  rw [IntermediateField.minpoly_eq] at this
  exact f2.ge.trans this
theorem pow_le_span_bounded_monomials {T : ℕ} (hT : 2 ≤ T) (n : ℕ) : (n + 1) * T ^ n ≤ T ^ (2 * n) := by
  rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hT)

theorem weierstrass_series_ideal_1 : weierstrass_series_ideal := fun ι κ _ _ => ⟨2 * Fintype.card ι, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_filtered_section_pair (k := base_field) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (derivation_coordinate_eq_sum.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, ist_101, ite_101⟩ := exists_filtered_section_pair (k := base_field) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (algebraic_independent_iff_eval_matrix.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((algebraic_independent_iff_eval_matrix.1 derivation_coordinate_eq_sum).trans (algebraic_of_affine_coordinates fun a => parametric_polynomial_coordinate
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := polynomial_growth_of_independent_eval (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz ist_101 fun i => by simpa using ite_101 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have group_action_of_lie_data : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) base_field,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (deriv_eq_sub_base_value l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f group_action_of_lie_data fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degree_of_le_of_dvd ((add_le_mul_add_div (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ group_action_of_lie_data
        (e.trans (map_zero _).symm))) a).trans_eq (degree_of_rename_outside_range _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (pow_le_span_bounded_monomials hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (add_le_mul_add_div _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩

theorem nonempty_algebraic_closure_embedding (F : Type) [Field F] [Algebra F Ω] [Algebra F Ω'] [IsAlgClosed Ω] : Nonempty (algebraicClosure F Ω' →ₐ[F] Ω) :=
  ⟨IsAlgClosed.lift⟩
omit [Fintype ι] in
theorem exists_realization_with_prescribed_basis [IsAlgClosed Ω] {z : ι → Ω'} (e : σ → ι) (hi : AlgebraicIndependent k (z ∘ e)) (ha : ∀ i, NaturalScalarFamilyCondition k (z ∘ e) (z i))
    {t : σ → Ω} (ht : AlgebraicIndependent k t) : ∃ z' : ι → Ω, eval_eq_zero_of_mapped_theta_vanishing k z' = eval_eq_zero_of_mapped_theta_vanishing k z ∧ z' ∘ e = t ∧ ∀ i, NaturalScalarFamilyCondition k t (z' i) := by
  let g : adjoin k (range (z ∘ e)) →ₐ[k] Ω := (IntermediateField.val _).comp (hi.aevalEquivField.symm.trans ht.aevalEquivField).toAlgHom
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (adjoin k (range (z ∘ e))) Ω := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨j⟩ := nonempty_algebraic_closure_embedding (Ω := Ω) (Ω' := Ω') (adjoin k (range (z ∘ e)))
  let v := (algebraicClosure (adjoin k (range (z ∘ e))) Ω').val.restrictScalars k
  let y : ι → algebraicClosure (adjoin k (range (z ∘ e))) Ω' := fun i =>
    ⟨z i, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (ha i))⟩
  have e1 : j.restrictScalars k ∘ y ∘ e = t := funext fun a => by
    have := j.commutes (hi.aevalEquivField (algebraMap (MvPolynomial σ k) _ (X a)))
    refine (congrArg j (Subtype.ext ?_)).trans (this.trans ?_)
    · exact ((hi.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
    · exact (congrArg (fun x => (ht.aevalEquivField x : Ω)) (hi.aevalEquivField.symm_apply_apply _)).trans
        ((ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _))
  refine ⟨j.restrictScalars k ∘ y, (ValuedFieldExtensions_6.spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom _ y).trans (ValuedFieldExtensions_6.spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom v y).symm, e1, fun i => ?_⟩
  rw [← e1]
  exact (NaturalScalarFamilyCondition.matrix_bound_of_split_map (t := y ∘ e) (a := y i) v (ha i)).map (j.restrictScalars k)
theorem card_minimal_primes_le [CharZero k] (hT : 2 ≤ T) (hS : PolynomialGrowthFiltration S T) (s : Finset (Ideal (MvPolynomial ι k)))
    (hs : ↑s ⊆ (Ideal.span S).minimalPrimes) : s.card ≤ T ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨K, _, _, _, x, hx⟩ := ValuedFieldExtensions_6.D.exi_109 (k := k) (ι := ι) Ideal.isPrime_bot
  have h := fun I : Finset ι => symplectic_similitude_product_transport (one_le_two.trans hT) hS (fun i : I => X i.1)
    (fun i => (totalDegree_X _).trans_le (by omega)) fun i : I => x i
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun I => (finite_of_encard_le_coe (h I)).toFinset.image (eval_eq_zero_of_mapped_theta_vanishing k))
    fun Q hQ => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (T ^ Fintype.card ι) fun I _ => Finset.card_image_le.trans
      (Nat.cast_le.1 ((Finite.encard_eq_coe_toFinset_card _).ge.trans (h I)))).trans ?_)
  · obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 (hs hQ).1.1
    obtain ⟨I, -, ist_101, ite_101⟩ := exists_filtered_section_pair (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨z', a, b, c⟩ := exists_realization_with_prescribed_basis (z := z) ((↑) : I → ι) ist_101 ite_101 ((algebraicIndependent_iff.2 fun P h => hx.le (mem_vanishing_ideal_iff_aeval_eq_zero.2 h)).comp
      ((↑) : I → ι) Subtype.val_injective)
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, Finset.mem_image.2 ⟨z', (Finite.mem_toFinset _).2
      ⟨top_iff_mem_minimal_primes.2 (by rw [a]; exact hs hQ), by simp only [aeval_X]; exact b, c⟩, a⟩⟩
  · rw [Finset.card_univ, Fintype.card_finset, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT _)
theorem complex_block_assembly_1 : assemble_complex_blocks := fun ι _ => ⟨2 * Fintype.card ι, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_minimal_primes_le hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (top_iff_mem_minimal_primes.1 hz), fun a ha => by
      haveI : (eval_eq_zero_of_mapped_theta_vanishing base_field a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := eval_eq_zero_of_mapped_theta_vanishing base_field a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, top_iff_mem_minimal_primes.2 hQ, le⟩⟩⟩

end
end AlgebraicCoordinates_1.K
