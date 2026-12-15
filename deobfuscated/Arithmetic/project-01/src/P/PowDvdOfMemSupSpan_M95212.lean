import P.ExistsFilteredSectionPair_M99595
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

theorem exists_invertible_matrix_of_composition [Finite σ] {u : σ → Ω} (h : AlgebraicIndependent k u) : IsIntegrallyClosed (Algebra.adjoin k (range u)) :=
  have : IsIntegrallyClosed (MvPolynomial σ k) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  .of_equiv h.aevalEquiv.toRingEquiv
omit [Fintype ι] in
theorem ev_variable (φ : MvPolynomial ι k →ₐ[k] Ω) (P) : aeval (φ ∘ X) P = φ P := (DFunLike.congr_fun (aeval_unique φ) P).symm
variable (k ι) in
omit [Fintype ι] in
theorem exists_witt_coefficients_of_support_bound : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : MvPolynomial ι k →ₐ[k] L), Function.Injective φ ∧
    adjoin k (range (φ ∘ X)) = ⊤ :=
  ⟨FractionRing (MvPolynomial ι k), _, _, IsScalarTower.toAlgHom k _ _, IsFractionRing.injective _ _, top_unique fun a _ => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι k) a
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨P, Q, by rw [ev_variable, ev_variable]; rfl⟩⟩
theorem algebraic_of_finite_dimensional_extension {m : ℕ} {x u : Fin m → Ω} (reindex_sigma_of_admissible : AlgebraicIndependent k x) (hT : 1 ≤ T) (top : adjoin k (range x) = ⊤)
    (h : ∀ a, finite_place_sum k x T (u a)) : (adjoin k (range u)).relfinrank ⊤ ≤ T ^ m := by
  have dp := ValuedFieldExtensions_6.D.relfinrank_adjoin_powers _ reindex_sigma_of_admissible hT
  rw [top] at dp
  refine (ValuedFieldExtensions_6.D.finite_conjugates_of_integral_tuple (k := k) (fun a => x a ^ T) u (algebraic_independent_iff_eval_matrix.2 ((algebraic_independent_iff_eval_matrix.1 reindex_sigma_of_admissible).trans (algebraic_of_affine_coordinates fun i =>
    IsAlgebraic.of_pow hT (parametric_polynomial_coordinate (fun a => x a ^ T) i)))) ⊤ (fun _ => trivial) (fun _ => trivial)
    (by rw [dp]; positivity) fun O hO => Finset.sup_le fun a _ => (h a O hO).trans ?_).trans dp.le
  refine Finset.sup_induction (p := fun v => max 1 v ^ T ≤ max 1 (sup_coordinate_valuation O fun a => x a ^ T)) (by simp) (fun a p b q => by
    rcases max_choice a b with m | m <;> rwa [m]) fun i _ => ?_
  rcases max_choice 1 (O.valuation (x i)) with m | m <;> rw [m]
  · simp
  · exact le_max_of_le_right ((map_pow _ _ _).ge.trans (valuation_le_sup_1 O (fun a => x a ^ T) i))
theorem degree_bound_of_generating_coordinates [Infinite k] [Fintype τ] (hT : 1 ≤ T) {φ : MvPolynomial ι k →ₐ[k] Ω'} (inj : Function.Injective φ)
    (top : adjoin k (range (φ ∘ X)) = ⊤) {m : ℕ} (e : Fin m ≃ ι) {U : Fin m → MvPolynomial ι k} (hU : ∀ a, (U a).totalDegree ≤ T)
    {p : τ → ι → Ω} (hp : Function.Injective p) {t : Fin m → Ω} (ht : ∀ z a, aeval (p z) (U a) = t a)
    {r : τ → MvPolynomial ι k} {N : τ → ι → ℕ} (r1 : ∀ z, aeval (p z) (r z) ≠ 0)
    (r2 : ∀ z, IsIntegral (Algebra.adjoin k (range (φ ∘ U))) (φ (r z)))
    (add_le_mul_add_div : ∀ z i, IsIntegral (Algebra.adjoin k (range (φ ∘ U))) (φ (r z ^ N z i * X i))) (z₀ : τ) :
    (range p).encard ≤ (T ^ m : ℕ) := by
  have reindex_sigma_of_admissible : AlgebraicIndependent k ((φ ∘ X) ∘ e) := ((algebraicIndependent_X ι k).map' inj).comp _ e.injective
  have tendsto_inv_pow_at_top_zero : φ (r z₀) ≠ 0 := fun h => r1 z₀ (by rw [inj (h.trans (map_zero φ).symm), map_zero])
  have ex : ∀ i, φ (X i) = (φ (r z₀) ^ N z₀ i)⁻¹ * φ (r z₀ ^ N z₀ i * X i) := fun i => by
    rw [map_mul, map_pow, inv_mul_cancel_left₀ (pow_ne_zero _ tendsto_inv_pow_at_top_zero)]
  have valuation_int_eq_one_of_not_dvd_1 : AlgebraicIndependent k (φ ∘ U) := algebraic_independent_iff_eval_matrix.2 ((algebraic_independent_iff_eval_matrix.1 reindex_sigma_of_admissible).trans (algebraic_of_affine_coordinates fun i => by
    show NaturalScalarFamilyCondition k _ (φ (X _))
    rw [ex]; exact ((r2 _).pow _).isAlgebraic.inv.mul (add_le_mul_add_div _ _).isAlgebraic))
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y : Fin m ⊕ τ × Option ι → MvPolynomial ι k, (∀ a, Y (.inl a) = U a) ∧
      (∀ z, Y (.inr (z, none)) = r z) ∧ ∀ z i, Y (.inr (z, some i)) = r z ^ N z i * X i :=
    ⟨Sum.elim U fun p => p.2.elim (r p.1) fun i => r p.1 ^ N p.1 i * X i, fun _ => Sum.elim_inl .., fun _ => by
      simp only [Sum.elim_inr, Option.elim_none], fun _ _ => by simp only [Sum.elim_inr, Option.elim_some]⟩
  have map_partial_sum : (fun a => aeval (φ ∘ Y) (X (.inl a) : MvPolynomial _ k)) = φ ∘ U :=
    funext fun a => by simp only [aeval_X, Function.comp_apply, mixed_anticommutator_eq_scaled_delta]
  have key := ValuedFieldExtensions_6.D.integral_adjoin_transfer_1 (k := k) (φ ∘ Y) (fun a => X (.inl a)) (by rw [map_partial_sum]; exact exists_invertible_matrix_of_composition valuation_int_eq_one_of_not_dvd_1) (by
    rw [map_partial_sum]
    rintro (a | ⟨z, _ | i⟩) <;> rw [Function.comp_apply]
    · rw [mixed_anticommutator_eq_scaled_delta]
      exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (range (φ ∘ U))))
    · rw [y2]; exact r2 z
    · rw [h_le_4472]; exact add_le_mul_add_div z i) Ω t
  have m : ∀ j, φ (Y j) ∈ adjoin k (range (φ ∘ Y)) := fun j => IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  rw [map_partial_sum, show adjoin k (range (φ ∘ Y)) = ⊤ from top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2
    (range_subset_iff.2 fun i => by
      rw [Function.comp_apply, ex, ← h_le_4472, ← y2]
      exact mul_mem (inv_mem (pow_mem (m _) _)) (m _))))] at key
  have dl := algebraic_of_finite_dimensional_extension (u := φ ∘ U) reindex_sigma_of_admissible hT (by rwa [e.surjective.range_comp]) fun a => by
    have := finite_place_sum_aeval ((φ ∘ X) ∘ e) ((totalDegree_rename_le e.symm _).trans (hU a))
    rwa [aeval_rename, Function.comp_assoc _ e, e.self_comp_symm, Function.comp_id, ev_variable] at this
  refine ((encard_le_encard_of_injOn (f := fun z j => aeval z (Y j)) ?_ ?_).trans key).trans (Nat.cast_le.2 dl)
  · rintro _ ⟨z, rfl⟩
    refine ⟨fun P hP => (comp_aeval_apply Y (aeval (p z)) P).symm.trans ?_, fun a => by simp only [aeval_X, mixed_anticommutator_eq_scaled_delta, ht]⟩
    rw [inj (((comp_aeval_apply Y φ P).trans hP).trans (map_zero φ).symm), map_zero]
  · rintro _ ⟨z, rfl⟩ z' - h
    funext i
    have h1 := congrFun h (.inr (z, none))
    have h2 := congrFun h (.inr (z, some i))
    simp only [y2, h_le_4472, map_mul, map_pow, aeval_X] at h1 h2
    rw [← h1] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ (r1 z)) h2
theorem symplectic_similitude_product_transport [Infinite k] [Fintype σ] (hT : 1 ≤ T) (hS : PolynomialGrowthFiltration S T) (w : σ → MvPolynomial ι k) (hw : ∀ a, (w a).totalDegree ≤ T)
    (t : σ → Ω) : {z : ι → Ω | Top S z ∧ (fun a => aeval z (w a)) = t ∧ ∀ i, NaturalScalarFamilyCondition k t (z i)}.encard ≤ (T ^ Fintype.card ι : ℕ) := by
  refine not_lt.1 fun hn => ?_
  obtain ⟨Z, int_109, hc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hn)
  rw [← Nat.cast_succ] at hc
  haveI := (finite_of_encard_eq_coe hc).fintype
  obtain ⟨z₀, h₀⟩ := nonempty_of_encard_ne_zero (s := Z) (by rw [hc]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Ideal.span S))
  obtain ⟨f, f1, f2⟩ : ∃ f : s → MvPolynomial ι k, (∀ j, f j ∈ S) ∧ Ideal.span (range f) = Ideal.span S :=
    ⟨(↑), fun j => s1 j.2, (congrArg _ Subtype.range_coe).trans s2.symm⟩
  choose r r1 r2 N add_le_mul_add_div using fun z : Z => Algebra.zariskisMainProperty_iff.1 (zariski_main_of_parametric (z := z.1) f w
    (by rw [f2]; exact top_iff_mem_minimal_primes.1 (int_109 z.2).1) (by rw [(int_109 z.2).2.1]; exact (int_109 z.2).2.2))
  obtain ⟨L, _, _, φ, inj, top⟩ := exists_witt_coefficients_of_support_bound k ι
  obtain ⟨c, hc'⟩ := homogeneous_ideal_dependence (k := k) ((φ ∘ X) ∘ (Fintype.equivFin ι).symm) (φ ∘ Sum.elim f w) fun j => by
    rw [NaturalScalarFamilyCondition, (Equiv.surjective _).range_comp, Function.comp_apply, ← ev_variable]; exact parametric_data_aeval _ _
  rw [show (fun a => ∑ j, c a j • (φ ∘ Sum.elim f w) j) = φ ∘ fun a => ∑ j, c a j • Sum.elim f w j from
    funext fun a => by simp only [Function.comp_apply, map_sum, map_smul]] at hc'
  have int : ∀ g, IsIntegral (Algebra.adjoin k (range (Sum.elim f w))) g → _ := fun g hg => is_integral_adjoin_of_change_generators hc' (a := φ g) (by
    rw [range_comp, ← AlgHom.map_adjoin]
    exact hg.map_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom rfl)
  have h1 : ∀ j, (Sum.elim f w j).totalDegree ≤ T := Sum.forall.2 ⟨fun j => hS _ (f1 j), hw⟩
  have h2 : ∀ (z : Z) j, aeval z.1 (Sum.elim f w j) = aeval z₀ (Sum.elim f w j) := fun z => Sum.forall.2
    ⟨fun j => by rw [Sum.elim_inl, (int_109 z.2).1.1 _ (f1 j), (int_109 h₀).1.1 _ (f1 j)], congrFun ((int_109 z.2).2.1.trans (int_109 h₀).2.1.symm)⟩
  generalize Sum.elim f w = g at r2 add_le_mul_add_div int h1 h2
  have h3 : ∀ a, (∑ j, c a j • g j).totalDegree ≤ T := fun a =>
    totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (h1 j)
  have h4 : ∀ (z : Z) a, aeval z.1 (∑ j, c a j • g j) = ∑ j, c a j • aeval z₀ (g j) := fun z a => by
    simp only [map_sum, map_smul, h2]
  have := degree_bound_of_generating_coordinates hT inj top (Fintype.equivFin ι).symm h3 Subtype.val_injective h4 (N := fun z i => N z (X i))
    (fun z h => r1 z (RingHom.mem_ker.2 h)) (fun z => int _ (r2 z)) (fun z i => int _ (add_le_mul_add_div z (X i))) ⟨z₀, h₀⟩
  rw [Subtype.range_coe, hc] at this
  exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
omit [Fintype ι] in
theorem NaturalScalarFamilyCondition.map {t : σ → Ω} {a : Ω} (h : NaturalScalarFamilyCondition k t a) (φ : Ω →ₐ[k] Ω') : NaturalScalarFamilyCondition k (φ ∘ t) (φ a) := by
  rw [NaturalScalarFamilyCondition, range_comp, ← AlgHom.map_adjoin]
  exact h.ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom
    (fun a b e => Subtype.ext (φ.injective (congrArg Subtype.val e))) rfl
theorem Top.map {z : ι → Ω} (h : Top S z) (φ : Ω →ₐ[k] Ω') : Top S (φ ∘ z) := by
  rwa [top_iff_mem_minimal_primes, ValuedFieldExtensions_6.spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom, ← top_iff_mem_minimal_primes]
theorem parametric_polynomial_of_integral_coordinates [CharZero k] [IsAlgClosed Ω] [Fintype σ] (hT : 1 ≤ T) (hS : PolynomialGrowthFiltration S T) (w : σ → MvPolynomial ι k)
    (hw : ∀ a, (w a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (ha : ∀ i, NaturalScalarFamilyCondition k (fun a => aeval z (w a)) (z i))
    (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (hF : ∀ a, aeval z (w a) ∈ range (algebraMap F Ω)) :
    FiniteDimensional F (adjoin F (range z)) ∧ finrank F (adjoin F (range z)) ≤ T ^ Fintype.card ι := by
  haveI := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hi : ∀ i, IsIntegral F (z i) := fun i => by
    let e := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F Ω)
    exact (((ha i).tower_top_of_subalgebra_le (B := (IsScalarTower.toAlgHom k F Ω).range) (Algebra.adjoin_le
      (range_subset_iff.2 hF))).ringHom_of_comp_eq e.symm.toAlgHom.toRingHom (RingHom.id Ω) e.symm.injective
        (RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply a))).isIntegral
  refine ⟨IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 hi), ?_⟩
  rw [← ValuedFieldExtensions_6.D.iterate_relative_rank_bound z fun i => (minpoly.irreducible (hi i)).separable]
  refine ENat.toNat_le_of_le_coe ((encard_le_encard ?_).trans (symplectic_similitude_product_transport hT hS w hw fun a => aeval z (w a)))
  rintro _ ⟨g, rfl⟩
  have e : (g.toAlgHom.restrictScalars k ∘ fun a => aeval z (w a)) = fun a => aeval z (w a) := funext fun a => by
    obtain ⟨b, hb⟩ := hF a
    rw [Function.comp, ← hb]; exact g.commutes b
  exact ⟨hz.map (g.toAlgHom.restrictScalars k), (funext fun a => ValuedFieldExtensions_6.spanning_family_vanishing_criterion.aeval_comp_alg_hom (g.toAlgHom.restrictScalars k) z _).trans e,
    fun i => e ▸ (ha i).map (g.toAlgHom.restrictScalars k)⟩
omit [Fintype ι] in
theorem pow_dvd_of_mem_sup_span [Finite σ] {y : σ → Ω} (l : σ) (h : AlgebraicIndependent k fun b : {b // b ≠ l} => y b) {R : MvPolynomial σ k}
    (hR : Irreducible R) (h0 : aeval y R = 0) : (∀ P, aeval y P = 0 → R ∣ P) ∧ ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra F Ω) (_ : IsScalarTower k F Ω), (∀ b, b ≠ l → y b ∈ range (algebraMap F Ω)) ∧
        (minpoly F (y l)).natDegree = R.degreeOf l := by
  classical
  let A := MvPolynomial {b // b ≠ l} k
  obtain ⟨e, he⟩ : ∃ e : MvPolynomial σ k ≃ₐ[k] Polynomial A, ∀ P, e P = optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe l).symm P) := ⟨(renameEquiv k (Equiv.optionSubtypeNe l).symm).trans (optionEquivLeft k _),
      fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : FractionRing A →ₐ[k] Ω, ∀ a : A, j (algebraMap _ _ a) = aeval (fun b : {b // b ≠ l} => y b) a :=
    ⟨IsFractionRing.liftAlgHom (g := aeval fun b : {b // b ≠ l} => y b) h, IsFractionRing.lift_algebraMap h⟩
  letI := j.toRingHom.toAlgebra
  have ev : ∀ P, Polynomial.aeval (y l) ((e P).map (algebraMap A (FractionRing A))) = aeval y P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [show e (C c) = Polynomial.C (C c) from e.commutes c, Polynomial.map_C, Polynomial.aeval_C, aeval_C]
      exact (hj _).trans (aeval_C _ c)
    | add p q a b => simp [a, b]
    | mul_X p i a =>
      rw [map_mul, Polynomial.map_mul, map_mul, a, map_mul, aeval_X]
      congr 1
      rw [he, rename_X]
      by_cases hi : i = l
      · rw [hi, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X]
      · rw [Equiv.optionSubtypeNe_symm_of_ne hi, optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
        exact (hj _).trans (aeval_X _ _)
  have ist_101 : Irreducible (e R) := (MulEquiv.irreducible_iff e.toMulEquiv).2 hR
  have d0 : (e R).natDegree ≠ 0 := fun d => ist_101.ne_zero (by
    have := (ev R).trans h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero d] at this ⊢
    rw [Polynomial.map_C, Polynomial.aeval_C] at this
    rw [algebraicIndependent_iff.1 h _ ((hj _).symm.trans this), map_zero])
  have pr := ist_101.isPrimitive d0
  have ite_101 := (pr.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).1 ist_101
  have m := minpoly.eq_of_irreducible ite_101 ((ev R).trans h0)
  refine ⟨fun P hP => (map_dvd_iff e).1 (pr.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A)
    ((Dvd.intro _ m).trans (minpoly.dvd _ _ ((ev P).trans hP)))), FractionRing A, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun c => (j.commutes c).symm, fun b hb => ⟨_, (hj (X ⟨b, hb⟩)).trans (aeval_X _ _)⟩, ?_⟩
  rw [← m, Polynomial.natDegree_mul_leadingCoeff_inv _ ite_101.ne_zero,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  rw [he, natDegree_optionEquivLeft, ← degreeOf_rename_of_injective (Equiv.optionSubtypeNe l).symm.injective l,
    Equiv.optionSubtypeNe_symm_self]

end
end AlgebraicCoordinates_1.K
