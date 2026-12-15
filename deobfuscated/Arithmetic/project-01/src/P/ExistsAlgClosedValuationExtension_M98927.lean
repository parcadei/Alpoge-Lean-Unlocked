import P.IsIntegralOfPrimeLocalTests_M33616
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ValuedFieldExtensions_6.ValuationExtension_4
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω K ι σ τ : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]

variable (k) in
def exists_countable_algebraic_closure (s : Set Ω) : IntermediateField k Ω := (algebraicClosure (adjoin k s) Ω).restrictScalars k
theorem mem_algebraic_closure_iff_3 {s : Set Ω} {a : Ω} : a ∈ exists_countable_algebraic_closure k s ↔ IsAlgebraic (adjoin k s) a := mem_algebraicClosure_iff
instance inst_is_alg_closed_countable_closure [IsAlgClosed Ω] (s : Set Ω) : IsAlgClosed (exists_countable_algebraic_closure k s) :=
  (algebraicClosure.isAlgClosure (adjoin k s) Ω).isAlgClosed
theorem algebraic_closure_le {s s' : Set Ω} (h : s ⊆ exists_countable_algebraic_closure k s') : exists_countable_algebraic_closure k s ≤ exists_countable_algebraic_closure k s' := by
  intro a ha
  rw [mem_algebraic_closure_iff_3] at ha ⊢
  have hle : adjoin k s ≤ exists_countable_algebraic_closure k s' := adjoin_le_iff.mpr h
  have h1 : IsAlgebraic (exists_countable_algebraic_closure k s') a :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra) (B := (exists_countable_algebraic_closure k s').toSubalgebra) hle ha
  have h2 : IsAlgebraic (algebraicClosure (adjoin k s') Ω) a := h1
  exact h2.restrictScalars (adjoin k s')
theorem mem_algebraic_closure_image_iff (j : Ω →ₐ[k] K) (s : Set Ω) (a : Ω) : j a ∈ exists_countable_algebraic_closure k (j '' s) ↔ a ∈ exists_countable_algebraic_closure k s := by
  rw [mem_algebraic_closure_iff_3, mem_algebraic_closure_iff_3, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap (adjoin k s) j) j j.injective (by ext; rfl)
theorem automorphic_translation_sign (j : Ω →ₐ[k] K) (s : Set Ω) : trdeg_of_independent_coordinate_polynomials k (j '' s) = trdeg_of_independent_coordinate_polynomials k s := by
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ← adjoin_map]
  exact ((adjoin k s).equivMap j).trdeg_eq.symm
theorem exists_nat_height_of_finite {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, trdeg_of_independent_coordinate_polynomials k s = n := by
  have : Algebra.EssFiniteType k (adjoin k s) := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (adjoin k s))
theorem valuation_bound_union (s s' : Set Ω) : trdeg_of_independent_coordinate_polynomials k (s ∪ s') = trdeg_of_independent_coordinate_polynomials k s + trdeg_of_independent_coordinate_polynomials (adjoin k s) s' := by
  have : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) s') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  unfold trdeg_of_independent_coordinate_polynomials
  rw [trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) s'), ← adjoin_adjoin_left]
  rfl
theorem valuation_bound_mono_of_closure {s s' : Set Ω} (h : s ⊆ exists_countable_algebraic_closure k s') : trdeg_of_independent_coordinate_polynomials k s ≤ trdeg_of_independent_coordinate_polynomials k s' := by
  let E := adjoin k s'
  let L := algebraicClosure E Ω
  have hle : ∀ x ∈ adjoin k s, x ∈ L := fun _ hx => (adjoin_le_iff.mpr h : adjoin k s ≤ exists_countable_algebraic_closure k s') hx
  let f : adjoin k s →ₐ[k] L :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  have h1 : trdeg_of_independent_coordinate_polynomials k s ≤ Algebra.trdeg k L := trdeg_le_of_injective f hf
  have : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E L = Algebra.trdeg k L := trdeg_add_eq k E
  rw [trdeg_eq_zero (R := E) (A := L), add_zero] at h2
  exact h1.trans h2.ge
theorem height_antitone_base {E E' : IntermediateField k Ω} (h : E ≤ E') (s : Set Ω) : trdeg_of_independent_coordinate_polynomials E' s ≤ trdeg_of_independent_coordinate_polynomials E s := by
  set A := adjoin E' s
  let t : Set A := Subtype.val ⁻¹' s
  have htop : adjoin E' t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact le_antisymm (adjoin_le_iff.mpr fun x hx => subset_adjoin E' s hx.1)
      (adjoin_le_iff.mpr fun x hx => subset_adjoin E' _ ⟨hx, subset_adjoin E' s hx⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin E' t) A := by
    rw [← isAlgebraic_adjoin_iff_top]
    constructor
    intro x
    have hx : x ∈ adjoin E' t := htop ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin E' t)
  have : FaithfulSMul E' A := (faithfulSMul_iff_algebraMap_injective E' A).mpr (algebraMap E' A).injective
  obtain ⟨b, hbt, hb⟩ := exists_isTranscendenceBasis_subset (R := E') t
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_mem_2487 : AlgebraicIndependent E (fun x : b => ((x : A) : Ω)) :=
    (hb.1.map' (f := A.val) Subtype.val_injective).restrictScalars (RingHom.injective _)
  let f : b → adjoin E s := fun x => ⟨((x : A) : Ω), subset_adjoin E s (hbt x.2)⟩
  have hf : AlgebraicIndependent E f := AlgebraicIndependent.of_comp (adjoin E s).val h_mem_2487
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ← hb.cardinalMk_eq_trdeg]
  exact hf.cardinalMk_le_trdeg
theorem trdeg_eq_of_algebraic_base (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := R) (A := S), zero_add]

theorem trdeg_eq_of_algebraic (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R S = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem valuation_bound_adjoin_eq (s₀ s : Set Ω) : trdeg_of_independent_coordinate_polynomials (exists_countable_algebraic_closure k s₀) s = trdeg_of_independent_coordinate_polynomials (adjoin k s₀) s := by
  set E := adjoin k s₀
  set L := exists_countable_algebraic_closure k s₀
  have h_loc_24591 : E ≤ L := fun x hx => mem_algebraic_closure_iff_3.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  let _ : Algebra E L := (IntermediateField.inclusion h_loc_24591).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E L := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E L Ω) Subtype.val_injective).1 (mem_algebraic_closure_iff_3.1 x.2)⟩
  set F := IntermediateField.adjoin L s
  set F' := IntermediateField.adjoin E s
  have hle : F' ≤ F.restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L s hx
  let _ : Algebra F' F := ((IntermediateField.inclusion hle).toRingHom : F' →+* F).toAlgebra
  have : IsScalarTower E F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : F.toSubfield ≤ (algebraicClosure F' Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨y, rfl⟩ | hx)
    · exact mem_algebraicClosure_iff.2 ((mem_algebraic_closure_iff_3.1 y.2).tower_top F')
    · exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E s hx⟩ : F'))
  have : Algebra.IsAlgebraic F' F := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F' F Ω) Subtype.val_injective).1
      (mem_algebraicClosure_iff.1 (hF z.2))⟩
  unfold trdeg_of_independent_coordinate_polynomials
  rw [trdeg_eq_of_algebraic_base E L F, ← trdeg_eq_of_algebraic E F' F]
theorem subset_countable_algebraic_closure (s : Set Ω) : s ⊆ exists_countable_algebraic_closure k s := fun a ha =>
  mem_algebraic_closure_iff_3.2 (isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s))

theorem eq_zero_of_nat_add_le {n : ℕ} {x : Cardinal} (h : (n : Cardinal) + x ≤ n) : x = 0 := by
  have hx : x < Cardinal.aleph0 := (le_add_self.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have : n + m ≤ n := by exact_mod_cast h
  have : m = 0 := by omega
  simp [this]

theorem algebraic_closure_eq_of_height {s s' : Set Ω} (hs' : s'.Finite) (h : s ⊆ exists_countable_algebraic_closure k s') (ht : trdeg_of_independent_coordinate_polynomials k s' ≤ trdeg_of_independent_coordinate_polynomials k s) : exists_countable_algebraic_closure k s = exists_countable_algebraic_closure k s' := by
  refine le_antisymm (algebraic_closure_le h) (algebraic_closure_le ?_)
  obtain ⟨n, hn⟩ := exists_nat_height_of_finite (k := k) hs'
  have hss : trdeg_of_independent_coordinate_polynomials k s = n := le_antisymm (hn ▸ valuation_bound_mono_of_closure h) (hn ▸ ht)
  have hu : trdeg_of_independent_coordinate_polynomials k (s ∪ s') ≤ trdeg_of_independent_coordinate_polynomials k s' :=
    valuation_bound_mono_of_closure (Set.union_subset h (subset_countable_algebraic_closure s'))
  rw [valuation_bound_union, hss, hn] at hu
  have h0 : trdeg_of_independent_coordinate_polynomials (adjoin k s) s' = 0 := eq_zero_of_nat_add_le hu
  have halg : Algebra.IsAlgebraic (adjoin k s) (adjoin (adjoin k s) s') :=
    trdeg_eq_zero_iff.1 h0
  intro a ha
  exact mem_algebraic_closure_iff_3.2 ((IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).1 halg a ha)
theorem mem_range_of_fixed_by_aut_1 [CharZero k] [IsAlgClosed Ω] (E : IntermediateField k Ω) {a : Ω} (ha : IsAlgebraic E a)
    (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → φ a = a) : a ∈ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hsep : IsSeparable E a := (minpoly.irreducible ha.isIntegral).separable
  have hc := ValuedFieldExtensions_6.D.iterate_relative_rank_bound (k := E) (Ω := Ω) (fun _ : Unit => a) (fun _ => hsep)
  have h_loc_4613 : {y' : Unit → Ω | ∃ τ : Ω ≃ₐ[E] Ω, y' = τ ∘ fun _ => a} = {fun _ => a} := by
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      funext u
      exact h (τ.restrictScalars k) fun x hx => τ.commutes ⟨x, hx⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  rw [h_loc_4613, Set.ncard_singleton, Set.range_const] at hc
  have hbot : adjoin E {a} = ⊥ := IntermediateField.finrank_eq_one_iff.mp hc.symm
  have ha' : a ∈ (⊥ : IntermediateField E Ω) := hbot ▸ mem_adjoin_simple_self E a
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp ha'
  exact x.2
theorem exists_aut_of_minpoly_root [IsAlgClosed Ω] (E : IntermediateField k Ω) {g r : Ω} (hg : IsAlgebraic E g)
    (hr : Polynomial.aeval r (minpoly E g) = 0) : ∃ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) ∧ φ g = r := by
  let L := algebraicClosure E Ω
  have : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have h_mem_2490 : g ∈ L := mem_algebraicClosure_iff.2 hg
  have h_lt_1324 : r ∈ L :=
    mem_algebraicClosure_iff.2 ⟨minpoly E g, minpoly.ne_zero hg.isIntegral, hr⟩
  have stable_subspace_of_commuting_span : minpoly E (⟨g, h_mem_2490⟩ : L) = minpoly E g :=
    (minpoly.algebraMap_eq (algebraMap L Ω).injective _).symm
  have h_loc_1032 : Polynomial.aeval (⟨r, h_lt_1324⟩ : L) (minpoly E (⟨g, h_mem_2490⟩ : L)) = 0 := by
    rw [stable_subspace_of_commuting_span]
    apply (algebraMap L Ω).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hr
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := L) (K := L)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) h_loc_1032
  let τ : L ≃ₐ[E] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  obtain ⟨τ', hτ'⟩ := D.exists_extension_intermediate_field_aut L τ
  refine ⟨τ'.restrictScalars k, fun x hx => ?_, ?_⟩
  · simpa using τ'.commutes ⟨x, hx⟩
  · have := hτ' ⟨g, h_mem_2490⟩
    simp only [τ, AlgEquiv.ofBijective_apply, hψ] at this
    simpa using this
theorem exists_valuation_representative_1 [IsAlgClosed Ω] (E : IntermediateField k Ω) {g : Ω} (hg : IsAlgebraic E g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (g' : Ω), 0 < n ∧ g' ∈ E ∧ g' ≠ 0 ∧ ∀ O : ValuationSubring Ω,
      (∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → O.valuation (φ g) = O.valuation g) → O.valuation g' = O.valuation g ^ n := by
  classical
  have hi : IsIntegral E g := hg.isIntegral
  set p := (minpoly E g).map (algebraMap E Ω) with hp
  have commuting_matrix_polynomial_relation : p.Splits := IsAlgClosed.splits p
  refine ⟨(minpoly E g).natDegree, algebraMap E Ω ((minpoly E g).coeff 0), minpoly.natDegree_pos hi,
    SetLike.coe_mem _, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (algebraMap E Ω).injective).2 (minpoly.coeff_zero_ne_zero hi h0)
  intro O hO
  have scaled_root_bound : ∀ r ∈ p.roots, O.valuation r = O.valuation g := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly E g) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.1 hr).2
    obtain ⟨φ, h_loc_18430, hφ⟩ := exists_aut_of_minpoly_root E hg hr'
    rw [← hφ]
    exact hO φ h_loc_18430
  have hc : algebraMap E Ω ((minpoly E g).coeff 0) = (-1) ^ p.natDegree * p.roots.prod := by
    rw [← Polynomial.coeff_map]
    exact commuting_matrix_polynomial_relation.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hcard : Multiset.card p.roots = (minpoly E g).natDegree := by
    rw [← commuting_matrix_polynomial_relation.natDegree_eq_card_roots, hp, Polynomial.natDegree_map]
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl scaled_root_bound, Multiset.map_const', Multiset.prod_replicate, hcard]

theorem finite_frame_representatives [Finite ι] (y : ι → Ω) : (exists_intermediate_field_with_indep_generators y).Finite :=
  (Set.finite_range fun p : ι × ι => y p.1 / y p.2).subset fun _ ⟨i, j, h⟩ => ⟨(i, j), h.symm⟩
theorem cartier_image_smul (y : ι → Ω) {c : Ω} (hc : c ≠ 0) : exists_intermediate_field_with_indep_generators (c • y) = exists_intermediate_field_with_indep_generators y := by
  ext a
  simp only [exists_intermediate_field_with_indep_generators, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
theorem representatives_comp_embedding (j : Ω →ₐ[k] K) (y : ι → Ω) : exists_intermediate_field_with_indep_generators (j ∘ y) = j '' exists_intermediate_field_with_indep_generators y := by
  ext a
  simp only [exists_intermediate_field_with_indep_generators, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, i', rfl⟩
    exact ⟨y i / y i', ⟨i, i', rfl⟩, map_div₀ j _ _⟩
  · rintro ⟨b, ⟨i, i', rfl⟩, rfl⟩
    exact ⟨i, i', map_div₀ j _ _⟩
theorem exists_scalar_of_fixed_ratios (φ : Ω →ₐ[k] Ω) (y : ι → Ω) (h : ∀ a ∈ exists_intermediate_field_with_indep_generators y, φ a = a) :
    ∃ t : Ω, t ≠ 0 ∧ φ ∘ y = t • y := by
  by_cases hy : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hy
    have h_ne_zero_746 : φ (y j) ≠ 0 := (map_ne_zero φ).mpr hj
    refine ⟨φ (y j) / y j, div_ne_zero h_ne_zero_746 hj, ?_⟩
    funext i
    have hi : φ (y i / y j) = y i / y j := h _ ⟨i, j, rfl⟩
    rw [map_div₀] at hi
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_div_iff h_ne_zero_746 hj] at hi
    field_simp
    linear_combination hi
  · push Not at hy
    refine ⟨1, one_ne_zero, ?_⟩
    funext i
    simp [hy i]
theorem eval_zero_of_mem_annihilator {L : Type} [Field L] [Algebra k L] {y : σ → L}
    {a : MvPolynomial σ k} (ha : a ∈ eval_eq_zero_of_mapped_theta_vanishing k y) : aeval y a = 0 :=
  RingHom.mem_ker.mp ha

theorem quotient_aeval_injective {L : Type} [Field L] [Algebra k L] (y : σ → L) :
    Function.Injective
      (Ideal.Quotient.liftₐ (eval_eq_zero_of_mapped_theta_vanishing k y) (aeval y) fun _ => eval_zero_of_mem_annihilator) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)

theorem quotient_aeval_mk_variable {L : Type} [Field L] [Algebra k L] (y : σ → L) (s : σ) :
    Ideal.Quotient.liftₐ (eval_eq_zero_of_mapped_theta_vanishing k y) (aeval y) (fun _ => eval_zero_of_mem_annihilator)
      (Ideal.Quotient.mk _ (X s)) = y s :=
  aeval_X y s

theorem exists_common_field_of_same_relations {x : σ → Ω} {x' : σ → K} (h : eval_eq_zero_of_mapped_theta_vanishing k x = eval_eq_zero_of_mapped_theta_vanishing k x') : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra k K₀)
    (x₀ : σ → K₀) (j : K₀ →ₐ[k] Ω) (j' : K₀ →ₐ[k] K), j ∘ x₀ = x ∧ j' ∘ x₀ = x' := by
  have : (eval_eq_zero_of_mapped_theta_vanishing k x).IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientEquivAlgOfEq k h
  let g := (Ideal.Quotient.liftₐ (eval_eq_zero_of_mapped_theta_vanishing k x') (aeval x')
    fun _ => eval_zero_of_mem_annihilator).comp e.toAlgHom
  have hg : Function.Injective g := by
    rw [AlgHom.coe_comp]
    exact (quotient_aeval_injective x').comp e.injective
  refine ⟨FractionRing (MvPolynomial σ k ⧸ eval_eq_zero_of_mapped_theta_vanishing k x), inferInstance, inferInstance,
    fun s => algebraMap (MvPolynomial σ k ⧸ eval_eq_zero_of_mapped_theta_vanishing k x) (FractionRing (MvPolynomial σ k ⧸ eval_eq_zero_of_mapped_theta_vanishing k x))
      (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing k x) (X s)),
    IsFractionRing.liftAlgHom (quotient_aeval_injective x), IsFractionRing.liftAlgHom hg, ?_, ?_⟩
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact quotient_aeval_mk_variable x s
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change g (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing k x) (X s)) = x' s
    simp only [g, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk]
    exact quotient_aeval_mk_variable x' s

theorem exists_alg_closed_valuation_extension [IsAlgClosed K] {x : σ → Ω} {x' : σ → K} (h : eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k x') : ∃ (O : ValuationSubring Ω) (hO : Over k O)
    (hx : ∀ s, x s ∈ O) (ξ : O →+* K), (∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ s, ξ ⟨x s, hx s⟩ = x' s) ∧
      ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial σ k →+* Ω := (aeval x : MvPolynomial σ k →ₐ[k] Ω).toRingHom
  have exists_det_difference_representation : RingHom.ker f ≤ RingHom.ker (aeval x' : MvPolynomial σ k →ₐ[k] K).toRingHom := h
  let g : MvPolynomial σ k ⧸ RingHom.ker f →+* K := Ideal.Quotient.lift _ (aeval x').toRingHom exists_det_difference_representation
  let h_loc_13854 : f.range →+* K := g.comp (RingHom.quotientKerEquivRange f).symm.toRingHom
  have h_loc_7967 : ∀ P, h_loc_13854 ⟨f P, f.mem_range_self P⟩ = aeval x' P := by
    intro P
    have hP : (RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩ = Ideal.Quotient.mk _ P := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change g ((RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩) = _
    rw [hP]
    rfl
  obtain ⟨O, hR, ξ, hξ, hmax⟩ := exists_residue_map f.range h_loc_13854
  have hO : Over k O := fun c => by
    have := hR (f.mem_range_self (C c))
    simpa [f] using this
  have hx : ∀ s, x s ∈ O := fun s => by
    have := hR (f.mem_range_self (X s))
    simpa [f] using this
  refine ⟨O, hO, hx, ξ, fun c => ?_, fun s => ?_, hmax⟩
  · have := hξ ⟨f (C c), f.mem_range_self (C c)⟩
    rw [h_loc_7967] at this
    simpa [f] using this
  · have := hξ ⟨f (X s), f.mem_range_self (X s)⟩
    rw [h_loc_7967] at this
    simpa [f] using this
theorem residue_polynomial_evaluation {O : ValuationSubring Ω} (hO : Over k O) (ξ : O →+* K) (hξ : ∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c)
    {x : σ → Ω} (hx : ∀ s, x s ∈ O) (P : MvPolynomial σ k) :
    ∃ h : aeval x P ∈ O, ξ ⟨_, h⟩ = aeval (fun s => ξ ⟨x s, hx s⟩) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval x (C c : MvPolynomial σ k) ∈ O := by rw [aeval_C]; exact hO c
    refine ⟨hc, ?_⟩
    have e : (⟨aeval x (C c : MvPolynomial σ k), hc⟩ : O) = ⟨_, hO c⟩ := Subtype.ext (aeval_C _ _)
    rw [e, hξ, aeval_C]
  | add p q ihp ihq =>
    obtain ⟨hp, f670928⟩ := ihp
    obtain ⟨hq, eq⟩ := ihq
    have hpq : aeval x (p + q) ∈ O := by rw [map_add]; exact add_mem hp hq
    refine ⟨hpq, ?_⟩
    have e : (⟨aeval x (p + q), hpq⟩ : O) = ⟨_, hp⟩ + ⟨_, hq⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, f670928, eq, map_add]
  | mul_X p n ihp =>
    obtain ⟨hp, f670928⟩ := ihp
    have hpn : aeval x (p * X n) ∈ O := by rw [map_mul, aeval_X]; exact mul_mem hp (hx n)
    refine ⟨hpn, ?_⟩
    have e : (⟨aeval x (p * X n), hpn⟩ : O) = ⟨_, hp⟩ * ⟨x n, hx n⟩ := by
      apply Subtype.ext; simp only [map_mul, aeval_X]; rfl
    rw [e, map_mul, f670928, map_mul, aeval_X]
theorem exists_extrema_of_bounded_zpow (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra Ω K)
    (_ : IsScalarTower k Ω K) (_ : IsAlgClosed K) (t : Fin 2 → K), AlgebraicIndependent Ω t := by
  let R := MvPolynomial (Fin 2) Ω
  let L := FractionRing R
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom Ω R (AlgebraicClosure L) ∘ X, ?_⟩
  refine (MvPolynomial.algebraicIndependent_X (R := Ω) (σ := Fin 2)).map' ?_
  have h : (algebraMap R (AlgebraicClosure L) : R → AlgebraicClosure L) =
      algebraMap L (AlgebraicClosure L) ∘ algebraMap R L := by
    rw [IsScalarTower.algebraMap_eq R L (AlgebraicClosure L), RingHom.coe_comp]
  rw [IsScalarTower.coe_toAlgHom', h]
  exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective R L)

section val
variable [Fintype ι] [Fintype σ]
theorem sup_valuation_smul_1 (O : ValuationSubring Ω) (c : Ω) (y : ι → Ω) : sup_coordinate_valuation O (c • y) = O.valuation c * sup_coordinate_valuation O y := by
  have hmono : Monotone fun x : O.ValueGroup => O.valuation c * x := fun _ _ h => by
    simp only
    gcongr
  simp only [sup_coordinate_valuation, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Finset.apply_sup_eq_sup_comp (fun x : O.ValueGroup => O.valuation c * x)
    (fun _ _ => hmono.map_max) (mul_zero _)).symm
theorem exists_coordinate_attaining_sup_valuation (O : ValuationSubring Ω) {y : ι → Ω} (hy : y ≠ 0) : ∃ j, y j ≠ 0 ∧ sup_coordinate_valuation O y = O.valuation (y j) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => O.valuation (y i))
  refine ⟨j, fun h0 => hi₀ ?_, hj⟩
  have hle : O.valuation (y i₀) ≤ O.valuation (y j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i₀)
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
theorem exists_strict_mono_of_equiv_valuation {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation K Γ) (w : Valuation K Γ')
    (wed_100 : Function.Surjective v) (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    ∃ f : Γ →*₀ Γ', StrictMono f ∧ ∀ a, f (v a) = w a := by
  choose s hs using wed_100
  have hf : ∀ a, w (s (v a)) = w a := fun a =>
    le_antisymm ((h _ _).1 (hs (v a)).le) ((h _ _).1 (hs (v a)).ge)
  refine ⟨{ toFun := fun x => w (s x), map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, ?_, hf⟩
  · simpa using hf 0
  · simpa using hf 1
  · intro x y
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a * v b)) = w (s (v a)) * w (s (v b))
    rw [← map_mul, hf, hf, hf, map_mul]
  · intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a)) < w (s (v b))
    rw [hf, hf]
    exact not_le.1 fun hle => not_le.2 hxy ((h b a).2 hle)

theorem comap_valuation_le_iff_6 (j : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h_loc_6251 : j b ≠ 0 := (map_ne_zero j).2 hb
    rw [← div_le_one₀ (((O.comap j).valuation.pos_iff).2 hb), ← div_le_one₀ ((O.valuation.pos_iff).2 h_loc_6251),
      ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, map_div₀]

theorem exists_embedding_of_subset (j : K →+* Ω) (O : ValuationSubring Ω) : ∃ f : (O.comap j).ValueGroup →*₀ O.ValueGroup, StrictMono f ∧
    ∀ a, f ((O.comap j).valuation a) = O.valuation (j a) :=
  exists_strict_mono_of_equiv_valuation _ (O.valuation.comap j) (O.comap j).valuation_surjective
    (comap_valuation_le_iff_6 j O)
theorem map_sup_valuation (j : K →+* Ω) (O : ValuationSubring Ω) (f : (O.comap j).ValueGroup →*₀ O.ValueGroup)
    (hf : StrictMono f) (wed_100 : ∀ a, f ((O.comap j).valuation a) = O.valuation (j a)) {ν : Type} [Fintype ν] (a : ν → K) :
    f (sup_coordinate_valuation (O.comap j) a) = sup_coordinate_valuation O (j ∘ a) := by
  have hbot : f ⊥ = ⊥ := by
    have h0 : (⊥ : (O.comap j).ValueGroup) = 0 := le_antisymm bot_le zero_le
    have h1 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
    rw [h0, h1, map_zero]
  unfold sup_coordinate_valuation
  rw [Finset.apply_sup_eq_sup_comp f (fun x y => hf.monotone.map_sup x y) hbot]
  exact Finset.sup_congr rfl fun i _ => wed_100 (a i)

theorem sup_coordinate_valuation_comap_iff (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (a' : σ → K) (p p' : ℕ) (g : K) :
    sup_coordinate_valuation (O.comap j) a' ^ p' = sup_coordinate_valuation (O.comap j) a ^ p * (O.comap j).valuation g ↔
      sup_coordinate_valuation O (j ∘ a') ^ p' = sup_coordinate_valuation O (j ∘ a) ^ p * O.valuation (j g) := by
  obtain ⟨f, hf, wed_100⟩ := exists_embedding_of_subset j O
  rw [← map_sup_valuation j O f hf wed_100 a, ← map_sup_valuation j O f hf wed_100 a', ← wed_100 g, ← map_pow, ← map_pow, ← map_mul]
  exact hf.injective.eq_iff.symm
theorem valuation_sum_smul_le_sup (O : ValuationSubring Ω) (hO : Over k O) (c : ι → k) (t : ι → Ω) :
    O.valuation (∑ i, c i • t i) ≤ sup_coordinate_valuation O t := by
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  calc O.valuation (algebraMap k Ω (c i)) * O.valuation (t i) ≤ 1 * O.valuation (t i) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO (c i))) _
    _ = O.valuation (t i) := one_mul _
    _ ≤ sup_coordinate_valuation O t := Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)

theorem sup_valuation_le_one_iff (O : ValuationSubring Ω) (y : ι → Ω) : sup_coordinate_valuation O y ≤ 1 ↔ ∀ i, y i ∈ O := by
  simp [sup_coordinate_valuation, Finset.sup_le_iff, ValuationSubring.valuation_le_one_iff]

theorem max_one_sup_valuation_pow (O : ValuationSubring Ω) (y : ι → Ω) {d : ℕ} (hd : 0 < d) :
    max 1 (sup_coordinate_valuation O fun i => y i ^ d) = max 1 (sup_coordinate_valuation O y) ^ d := by
  have hmono : Monotone fun x : O.ValueGroup => x ^ d := fun a b h => pow_le_pow_left' h d
  have hsup : sup_coordinate_valuation O (fun i => y i ^ d) = sup_coordinate_valuation O y ^ d := by
    unfold sup_coordinate_valuation
    simp only [map_pow]
    exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ d) hmono
      (by simp [bot_eq_zero, zero_pow hd.ne'])).symm
  rw [hsup, hmono.map_max, one_pow]

theorem sup_valuation_le_max_one (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (b : σ → K) :
    sup_coordinate_valuation (O.comap j) a ≤ max 1 (sup_coordinate_valuation (O.comap j) b) ↔ sup_coordinate_valuation O (j ∘ a) ≤ max 1 (sup_coordinate_valuation O (j ∘ b)) := by
  obtain ⟨f, hf, hfv⟩ := exists_embedding_of_subset j O
  have key : ∀ {τ : Type} [Fintype τ] (y : τ → K), f (sup_coordinate_valuation (O.comap j) y) = sup_coordinate_valuation O (j ∘ y) := by
    intro τ _ y
    unfold sup_coordinate_valuation
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder f hf.monotone (by simp [bot_eq_zero])]
    simp [Function.comp_def, hfv]
  rw [← hf.le_iff_le, hf.monotone.map_max, map_one, key, key]

theorem integral_over_coordinate_adjoin {v : σ → Ω} {t : ι → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O v ≤ 1 →
    sup_coordinate_valuation O t ≤ 1) (i : ι) : IsIntegral (Algebra.adjoin k (Set.range v)) (t i) := by
  refine (D.is_integral_iff_polynomial_expansion _ _).2 fun O hO => ?_
  have hk : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have wed_100 : sup_coordinate_valuation O v ≤ 1 := (sup_valuation_le_one_iff O v).2 fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  exact (sup_valuation_le_one_iff O t).1 (h O hk wed_100) i

theorem independent_of_full_coordinate_rank {m : ℕ} (v : Fin m → Ω) (h : trdeg_of_independent_coordinate_polynomials k (Set.range v) = m) :
    AlgebraicIndependent k v := by
  rw [D.symplectic_transform_formula] at h
  let f := Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  let A := MvPolynomial (Fin m) k ⧸ RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have : Nontrivial A := ⟨⟨0, 1, fun h0 => by simpa using congrArg f h0⟩⟩
  have : NoZeroDivisors A := hf.noZeroDivisors f (map_zero f) (map_mul f)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  let x : Fin m → A := fun a => Ideal.Quotient.mk _ (X a)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, ?_⟩
      have := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)))
      exact (congrArg (fun g : MvPolynomial (Fin m) k →ₐ[k] A => g p) this).symm
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
    (by rw [show Algebra.trdeg k A = m from h]; simp)
  have wed_100 : f ∘ x = v := by
    funext a
    simp [f, x]
  rw [← wed_100]
  exact hb.1.map' hf

theorem coordinate_rank_eq_and_positive {m : ℕ} {v : Fin m → Ω} {t : ι → Ω}
    (wed_100 : ∀ a, v a ∈ adjoin k (Set.range t)) (ht : ∀ i, IsIntegral (Algebra.adjoin k (Set.range v)) (t i)) :
    trdeg_of_independent_coordinate_polynomials k (Set.range v) = trdeg_of_independent_coordinate_polynomials k (Set.range t) ∧ 0 < (adjoin k (Set.range v)).relfinrank (adjoin k (Set.range t)) := by
  have hle : adjoin k (Set.range v) ≤ adjoin k (Set.range t) := adjoin_le_iff.2 (Set.range_subset_iff.2 wed_100)
  have hsub : Algebra.adjoin k (Set.range v) ≤ (adjoin k (Set.range v)).toSubalgebra :=
    algebra_adjoin_le_adjoin k _
  let : Algebra (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) :=
    (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : ∀ i, IsIntegral (adjoin k (Set.range v)) (t i) := fun i => (ht i).tower_top
  refine ⟨le_antisymm (valuation_bound_mono_of_closure ?_) (valuation_bound_mono_of_closure ?_), ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact mem_algebraic_closure_iff_3.2 (isAlgebraic_algebraMap (⟨v a, wed_100 a⟩ : adjoin k (Set.range t)))
  · rintro _ ⟨i, rfl⟩
    exact mem_algebraic_closure_iff_3.2 (hint i).isAlgebraic
  · rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle]
    have : FiniteDimensional (adjoin k (Set.range v)) (adjoin (adjoin k (Set.range v)) (Set.range t)) :=
      finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
    exact Module.finrank_pos

theorem valuation_bound_of_equal_relations [Infinite k] (t t' : ι → Ω) (h : eval_eq_zero_of_mapped_theta_vanishing k t' = eval_eq_zero_of_mapped_theta_vanishing k t) (ht : ∀ i, t' i ∈ adjoin k (Set.range t)) {d M : ℕ}
    (hd : 0 < d) (hM : trdeg_of_independent_coordinate_polynomials k (Set.range t) = M)
    (wed_100 : ∀ O : ValuationSubring Ω, Over k O → max 1 (sup_coordinate_valuation O t') = max 1 (sup_coordinate_valuation O t) ^ d) :
    (adjoin k (Set.range t')).relfinrank (adjoin k (Set.range t)) = d ^ M := by
  classical
  set E := adjoin k (Set.range t) with hE
  have first_period_eq : trdeg_of_independent_coordinate_polynomials (⊥ : IntermediateField k Ω) (Set.range t) = M := by
    have h0 : trdeg_of_independent_coordinate_polynomials k (∅ : Set Ω) = 0 := by
      unfold trdeg_of_independent_coordinate_polynomials
      rw [adjoin_empty]
      exact trdeg_eq_zero
    have := valuation_bound_union (k := k) (∅ : Set Ω) (Set.range t)
    rwa [Set.empty_union, h0, zero_add, adjoin_empty, hM, eq_comm] at this
  obtain ⟨u, h_arg_176, h_arg_4537⟩ := D.exists_span_family_controlling_valuations ⊥ t first_period_eq
  have hu : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O t ≤ max 1 (sup_coordinate_valuation O u) := fun O hO =>
    h_arg_4537 O fun c => by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 c.2
      change (c : Ω) ∈ O
      rw [← hx]
      exact hO x
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (h_arg_176 a)
  let u' : Fin M → Ω := fun a => ∑ i, c a i • t' i
  obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := exists_common_field_of_same_relations h.symm
  let u₀ : Fin M → K₀ := fun a => ∑ i, c a i • x₀ i
  have h_loc_21321 : ⇑j ∘ u₀ = u := by
    funext a
    simp only [Function.comp_apply, u₀, map_sum, map_smul, ← hc a]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj, Function.comp_apply]
  have h_loc_21281 : ⇑j' ∘ u₀ = u' := by
    funext a
    simp only [Function.comp_apply, u₀, u', map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj', Function.comp_apply]
  have hu' : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O t' ≤ max 1 (sup_coordinate_valuation O u') := by
    intro O hO
    let : Algebra K₀ Ω := j.toRingHom.toAlgebra
    obtain ⟨O₁, h_loc_11790, -⟩ := exists_valuation_extension_of_independent (O.comap j'.toRingHom) (Empty.elim : Empty → Ω)
      algebraicIndependent_empty_type
    have hk : Over k O₁ := fun c => by
      have hc₀ : algebraMap k K₀ c ∈ O.comap j'.toRingHom := by
        change j' (algebraMap k K₀ c) ∈ O
        rw [AlgHom.commutes]
        exact hO c
      rw [← h_loc_11790] at hc₀
      change j (algebraMap k K₀ c) ∈ O₁ at hc₀
      rwa [AlgHom.commutes] at hc₀
    have h1 := hu O₁ hk
    rw [← hj, ← h_loc_21321] at h1
    have h2 := (sup_valuation_le_max_one (algebraMap K₀ Ω) O₁ x₀ u₀).2 h1
    rw [h_loc_11790] at h2
    rw [← hj', ← h_loc_21281]
    exact (sup_valuation_le_max_one j'.toRingHom O x₀ u₀).1 h2
  have h_mem_1496 : ∀ i, t i ∈ E := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have h_mem_758 : ∀ a, u a ∈ E := fun a => hc a ▸ sum_mem fun i _ => E.toSubalgebra.smul_mem (h_mem_1496 i) _
  have hut : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O u ≤ 1 → sup_coordinate_valuation O t ≤ 1 := fun O hO h1 =>
    (hu O hO).trans (max_le le_rfl h1)
  obtain ⟨h_arg_12021, h_arg_7558⟩ := coordinate_rank_eq_and_positive h_mem_758 (integral_over_coordinate_adjoin hut)
  have hui : AlgebraicIndependent k u := independent_of_full_coordinate_rank u (h_arg_12021.trans hM)
  let w : Fin M → Ω := fun a => u a ^ d
  have h_le_923 : ∀ a, w a ∈ E := fun a => pow_mem (h_mem_758 a) d
  have hwt : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O w ≤ 1 → sup_coordinate_valuation O t ≤ 1 := fun O hO h1 => by
    refine hut O hO ((sup_valuation_le_one_iff O u).2 fun a => ?_)
    have h2 := (sup_valuation_le_one_iff O w).1 h1 a
    rw [← O.valuation_le_one_iff] at h2 ⊢
    simp only [w, map_pow] at h2
    exact (pow_le_one_iff hd.ne').1 h2
  obtain ⟨h_arg_13249, h_arg_3934⟩ := coordinate_rank_eq_and_positive h_le_923 (integral_over_coordinate_adjoin hwt)
  have hwi : AlgebraicIndependent k w := independent_of_full_coordinate_rank w (h_arg_13249.trans hM)
  have h_mem_2196 : ∀ a, u' a ∈ E := fun a => sum_mem fun i _ => E.toSubalgebra.smul_mem (ht i) _
  have h_loc_22295 : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O u' ≤ 1 → sup_coordinate_valuation O t ≤ 1 := fun O hO h1 => by
    have h2 : max 1 (sup_coordinate_valuation O t) ^ d ≤ 1 := by
      rw [← wed_100 O hO]
      exact max_le le_rfl ((hu' O hO).trans (max_le le_rfl h1))
    exact (le_max_right _ _).trans ((pow_le_one_iff hd.ne').1 h2)
  obtain ⟨h_arg_14194, h_arg_3290⟩ := coordinate_rank_eq_and_positive h_mem_2196 (integral_over_coordinate_adjoin h_loc_22295)
  have h_loc_16227 : AlgebraicIndependent k u' := independent_of_full_coordinate_rank u' (h_arg_14194.trans hM)
  have h_loc_3430 : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O u ≤ sup_coordinate_valuation O t := fun O hO =>
    Finset.sup_le fun a _ => hc a ▸ valuation_sum_smul_le_sup O hO (c a) t
  have h_loc_18284 : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O u' ≤ sup_coordinate_valuation O t' := fun O hO =>
    Finset.sup_le fun a _ => valuation_sum_smul_le_sup O hO (c a) t'
  have hmono : ∀ O : ValuationSubring Ω, Monotone fun x : O.ValueGroup => x ^ d :=
    fun O a b hab => pow_le_pow_left' hab d
  have h1 := D.finite_conjugates_of_integral_tuple w u' hwi E h_le_923 h_mem_2196 h_arg_3934 fun O hO => calc
      sup_coordinate_valuation O u' ≤ max 1 (sup_coordinate_valuation O t') := (h_loc_18284 O hO).trans (le_max_right _ _)
      _ = max 1 (sup_coordinate_valuation O t) ^ d := wed_100 O hO
      _ ≤ max 1 (sup_coordinate_valuation O u) ^ d := hmono O (max_le (le_max_left _ _) (hu O hO))
      _ = max 1 (sup_coordinate_valuation O w) := (max_one_sup_valuation_pow O u hd).symm
  have h2 := D.finite_conjugates_of_integral_tuple u' w h_loc_16227 E h_mem_2196 h_le_923 h_arg_3290 fun O hO => calc
      sup_coordinate_valuation O w ≤ max 1 (sup_coordinate_valuation O w) := le_max_right _ _
      _ = max 1 (sup_coordinate_valuation O u) ^ d := max_one_sup_valuation_pow O u hd
      _ ≤ max 1 (sup_coordinate_valuation O t) ^ d := hmono O (max_le_max le_rfl (h_loc_3430 O hO))
      _ = max 1 (sup_coordinate_valuation O t') := (wed_100 O hO).symm
      _ ≤ max 1 (sup_coordinate_valuation O u') := max_le (le_max_left _ _) (hu' O hO)
  have hwu : adjoin k (Set.range w) ≤ adjoin k (Set.range u) :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => pow_mem (subset_adjoin k (Set.range u) ⟨a, rfl⟩) d)
  have h_mem_2031 : adjoin k (Set.range u) ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 h_mem_758)
  have h_le_3782 : adjoin k (Set.range u') ≤ adjoin k (Set.range t') :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => sum_mem fun i _ =>
      (adjoin k (Set.range t')).toSubalgebra.smul_mem (subset_adjoin k (Set.range t') ⟨i, rfl⟩) _)
  have h_le_2140 : adjoin k (Set.range t') ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 ht)
  have exists_primitive_root_decomposition_1 := relfinrank_mul_relfinrank hwu h_mem_2031
  have exists_primitive_root_and_splitting := relfinrank_mul_relfinrank h_le_3782 h_le_2140
  have hiso : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t')) =
      (adjoin k (Set.range u)).relfinrank E := by
    have e1 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j
    have e2 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j'
    simp only [adjoin_map, ← Set.range_comp, hj, h_loc_21321, hj', h_loc_21281] at e1 e2
    rw [e1, e2]
  rw [D.relfinrank_adjoin_powers u hui hd] at exists_primitive_root_decomposition_1
  rw [hiso] at exists_primitive_root_and_splitting
  apply Nat.eq_of_mul_eq_mul_left h_arg_7558
  rw [exists_primitive_root_and_splitting, ← le_antisymm h2 h1, ← exists_primitive_root_decomposition_1, mul_comm]
end val

theorem joint_relation_ideal_eq [Algebra Ω K] [IsScalarTower k Ω K] {t : Fin 2 → K} (ht : AlgebraicIndependent Ω t) (y : σ → Ω) (q : τ → Ω) :
    eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) = joint_relation_ideal_1 k y q := by
  ext P
  let φ : MvPolynomial (Fin 2) Ω →ₐ[k] K := (MvPolynomial.aeval t).restrictScalars k
  have hφ : ∀ x, φ x = MvPolynomial.aeval t x := fun _ => rfl
  have hcomp : aeval (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) P =
      φ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => aeval g P) (funext fun s => ?_)
    rcases s with i | j
    · simp [hφ, mul_comm]
    · simp [hφ, mul_comm]
  simp only [eval_eq_zero_of_mapped_theta_vanishing, joint_relation_ideal_1, RingHom.mem_ker, hcomp, hφ]
  exact map_eq_zero_iff _ ht
theorem joint_relation_ideal_smul (y : σ → Ω) (q : τ → Ω) {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : joint_relation_ideal_1 k (a • y) (b • q) = joint_relation_ideal_1 k y q := by
  set c : Fin 2 → Ω := ![a, b] with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => by fin_cases i <;> simp [hc, ha, hb]
  let ψ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i) * X i
  let ψ' : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i)⁻¹ * X i
  have hinv : ψ'.comp ψ = AlgHom.id Ω _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0 i), C_1, one_mul]
  have hinj : Function.Injective ψ := by
    intro P P' h
    have := congrArg ψ' h
    simpa [← AlgHom.comp_apply, hinv] using this
  have hcomp : ∀ P : MvPolynomial (σ ⊕ τ) k,
      aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) P =
        ψ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    intro P
    have : (aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) :
          MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω) =
        (ψ.restrictScalars k).comp (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1))) := by
      apply MvPolynomial.algHom_ext
      rintro (i | j) <;>
        simp [ψ, hc, Pi.smul_apply, smul_eq_mul, C_mul, mul_comm, mul_left_comm]
    exact congrArg (fun f => f P) this
  ext P
  simp only [joint_relation_ideal_1, RingHom.mem_ker, hcomp]
  exact map_eq_zero_iff ψ hinj
theorem aeval_sum_scaled_variables (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    aeval (Sum.elim (fun i => MvPolynomial.C ((j ∘ y) i) * X 0) (fun l => MvPolynomial.C ((j ∘ q) l) * X 1) :
        σ ⊕ τ → MvPolynomial (Fin 2) K) P =
      MvPolynomial.map (j : Ω →+* K)
        (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun l => MvPolynomial.C (q l) * X 1) :
          σ ⊕ τ → MvPolynomial (Fin 2) Ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]
    cases i <;> simp

theorem joint_relation_ideal_comp_embedding (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) : joint_relation_ideal_1 k (j ∘ y) (j ∘ q) = joint_relation_ideal_1 k y q := by
  ext P
  simp only [joint_relation_ideal_1, RingHom.mem_ker]
  rw [aeval_sum_scaled_variables j y q P]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (j : Ω →+* K).injective)
theorem algebraic_independent_of_range {L υ : Type} [Field L] [Algebra k L] [Algebra Ω L]
    [IsScalarTower k Ω L] {u : υ → L} (hu : AlgebraicIndependent Ω u) (E : IntermediateField k L)
    (hE : E.toSubalgebra ≤ (IsScalarTower.toAlgHom k Ω L).range) : AlgebraicIndependent E u := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k Ω L) (algebraMap Ω L).injective
  let ψ : E →+* Ω := e.symm.toRingHom.comp (Subalgebra.inclusion hE).toRingHom
  let _ : Algebra E Ω := ψ.toAlgebra
  have _ : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : (e (e.symm (Subalgebra.inclusion hE x)) : L) =
        algebraMap Ω L (e.symm (Subalgebra.inclusion hE x)) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  exact hu.restrictScalars ψ.injective

theorem height_range_of_algebraic_independent {F L υ : Type} [Field F] [Field L] [Algebra F L] {u : υ → L}
    (hu : AlgebraicIndependent F u) : trdeg_of_independent_coordinate_polynomials F (Set.range u) = Cardinal.mk υ := by
  rw [D.symplectic_transform_formula, show eval_eq_zero_of_mapped_theta_vanishing F u = ⊥ from (RingHom.injective_iff_ker_eq_bot _).mp hu,
    (AlgEquiv.quotientBot F (MvPolynomial υ F)).trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

theorem trdeg_joint_quotient {y : σ → Ω} {q : τ → Ω} {i₀ : σ} {j₀ : τ} (hy : y i₀ = 1)
    (hq : q j₀ = 1) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ joint_relation_ideal_1 k y q) = trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators q) + 2 := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := exists_extrema_of_bounded_zpow k Ω
  rw [← joint_relation_ideal_eq ht y q, ← D.symplectic_transform_formula]
  set f := IsScalarTower.toAlgHom k Ω L with hf
  set z := Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q)) with hz
  set A := f '' (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators q) with hA
  have h0 : t 0 ≠ 0 := ht.ne_zero 0
  have h1 : t 1 ≠ 0 := ht.ne_zero 1
  have hgen : adjoin k (Set.range z) = adjoin k (A ∪ Set.range t) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i | j, rfl⟩
      · have hA' : f (y i) ∈ A := ⟨y i, Or.inl ⟨i, i₀, by rw [hy, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
      · have hA' : f (q j) ∈ A := ⟨q j, Or.inr ⟨j, j₀, by rw [hq, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inr, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
    · rw [adjoin_le_iff]
      rintro _ (⟨a, ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩, rfl⟩ | ⟨m, rfl⟩)
      · have he : f (y i / y j) = z (Sum.inl i) / z (Sum.inl j) := by
          simp [z, f, mul_div_mul_left _ _ h0]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · have he : f (q i / q j) = z (Sum.inr i) / z (Sum.inr j) := by
          simp [z, f, mul_div_mul_left _ _ h1]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · fin_cases m
        · exact subset_adjoin _ _ ⟨Sum.inl i₀, by simp [z, hy]⟩
        · exact subset_adjoin _ _ ⟨Sum.inr j₀, by simp [z, hq]⟩
  have hE : (adjoin k A).toSubalgebra ≤ f.range := by
    rw [← AlgHom.fieldRange_toSubalgebra, toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  calc trdeg_of_independent_coordinate_polynomials k (Set.range z) = trdeg_of_independent_coordinate_polynomials k (A ∪ Set.range t) := by rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, hgen]
    _ = trdeg_of_independent_coordinate_polynomials k A + trdeg_of_independent_coordinate_polynomials (adjoin k A) (Set.range t) := valuation_bound_union _ _
    _ = trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators q) + 2 := by
      rw [hA, automorphic_translation_sign, height_range_of_algebraic_independent (algebraic_independent_of_range                             ht _ hE)]
      simp

theorem frame_dimension_add_two {y : σ → Ω} {q : τ → Ω} (hy : y ≠ 0) (hq : q ≠ 0) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ joint_relation_ideal_1 k y q) = trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators q) + 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j₀, hj⟩ := Function.ne_iff.mp hq
  have hi' : y i₀ ≠ 0 := hi
  have hj' : q j₀ ≠ 0 := hj
  have ha : (y i₀)⁻¹ ≠ 0 := inv_ne_zero hi'
  have hb : (q j₀)⁻¹ ≠ 0 := inv_ne_zero hj'
  rw [← joint_relation_ideal_smul y q ha hb, ← cartier_image_smul y ha, ← cartier_image_smul q hb]
  exact trdeg_joint_quotient (i₀ := i₀) (j₀ := j₀) (by simp [inv_mul_cancel₀ hi'])
    (by simp [inv_mul_cancel₀ hj'])

def theta_point_condition (S : DerivationEmbeddingInvariance k) (y : S.ι → Ω) : Prop := ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → (P ∈ S.I ↔ aeval y P = 0)
theorem joint_relation_ideal_swap (y : σ → Ω) (q : τ → Ω) :
    (joint_relation_ideal_1 k y q).comap (rename Sum.swap) = joint_relation_ideal_1 k q y := by
  set e : MvPolynomial (Fin 2) Ω →ₐ[k] MvPolynomial (Fin 2) Ω :=
    (rename (Equiv.swap (0 : Fin 2) 1)).restrictScalars k with he
  have hinj : Function.Injective e := rename_injective _ (Equiv.injective _)
  ext P
  simp only [Ideal.mem_comap, joint_relation_ideal_1, RingHom.mem_ker]
  rw [aeval_rename]
  have hcomp : aeval ((Sum.elim (fun i => MvPolynomial.C (y i) * X 0)
      (fun j => MvPolynomial.C (q j) * X 1)) ∘ Sum.swap) P =
      e (aeval (Sum.elim (fun j => MvPolynomial.C (q j) * X 0)
        (fun i => MvPolynomial.C (y i) * X 1)) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    rcases s with j | i <;> simp [he]
  rw [hcomp, map_eq_zero_iff _ hinj]

theorem joint_relation_comap_left (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : theta_point_condition S y) (q : τ → Ω) : (joint_relation_ideal_1 k y q).comap (rename Sum.inl) = S.I := by
  rw [← joint_ideal_comap_inr S hy q, ← joint_relation_ideal_swap y q]
  ext P
  simp only [Ideal.mem_comap, rename_rename]
  rfl
theorem power_series_eval_of_homogeneous_family (S : DerivationEmbeddingInvariance k) {y : S.ι → Ω} (hy : theta_point_condition S y) {z : S.ι → K} (h : homogeneous_family_principle k y z) : S.power_series_evaluation_condition z := by
  intro P hP
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : homogeneousComponent m P ∈ S.I := S.hom P hP m
  exact h m _ (homogeneousComponent_isHomogeneous m P) ((hy m _ (homogeneousComponent_isHomogeneous m P)).1 hm)
theorem aeval_homogeneous_smul_2 {P : MvPolynomial σ k} {d : ℕ} (hP : P.IsHomogeneous d) (c : Ω) (y : σ → Ω) :
    aeval (c • y) P = c ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ i ∈ m.support, m i = d := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm']
  ring

theorem eval_homogeneous_smul (S : DerivationEmbeddingInvariance k) (c : Ω) (y : S.ι → Ω) : S.cont_diff_at_complex_linear_apply (c • y) = c ^ S.d • S.cont_diff_at_complex_linear_apply y := by
  funext i
  simp only [BigradedVariableIdeal.cont_diff_at_complex_linear_apply, Pi.smul_apply, smul_eq_mul]
  exact aeval_homogeneous_smul_2 (S.induced_element_map i) c y
theorem map_polynomial_action (S : DerivationEmbeddingInvariance k) (j : Ω →ₐ[k] K) (y : S.ι → Ω) : S.cont_diff_at_complex_linear_apply (j ∘ y) = j ∘ S.cont_diff_at_complex_linear_apply y := by
  funext i
  change aeval (fun s => j (y s)) (S.F i) = j (aeval y (S.F i))
  rw [← AlgHom.comp_apply, comp_aeval]
theorem aeval_smul_of_homogeneous_4 {R L υ : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype υ]
    {P : MvPolynomial υ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : L) (y : υ → L) :
    aeval (c • y) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := hP (mem_support_iff.mp hα)
  have hs : ∑ i, α i = m := by
    rw [← hw]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem evaluation_condition_smul_3 (S : DerivationEmbeddingInvariance k) {y : S.ι → K} (hy : S.power_series_evaluation_condition y) (c : K) : S.power_series_evaluation_condition (c • y) := by
  intro P hP
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_smul_of_homogeneous_4 (homogeneousComponent_isHomogeneous m P),
    RingHom.mem_ker.mp (hy (S.hom P hP m)), mul_zero]

theorem exists_lift_preserving_sup_valuation [IsAlgClosed k] (S : DerivationEmbeddingInvariance k) {z : S.ι → Ω} (hz : S.power_series_evaluation_condition z) (O : ValuationSubring Ω) (hO : Over k O) :
    sup_coordinate_valuation O (S.cont_diff_at_complex_linear_apply z) = sup_coordinate_valuation O z ^ S.d := by
  classical
  have has_matrix_derivative_at_ratio : S.d ≠ 0 := by have := S.two_le; omega
  by_cases h_loc_8439 : z = 0
  · subst h_loc_8439
    have h0 : S.cont_diff_at_complex_linear_apply (0 : S.ι → Ω) = 0 := by simpa [zero_pow has_matrix_derivative_at_ratio] using eval_homogeneous_smul S 0 (0 : S.ι → Ω)
    have wed_100 : sup_coordinate_valuation O (0 : S.ι → Ω) = 0 := by simpa using sup_valuation_smul_1 O 0 (0 : S.ι → Ω)
    rw [h0, wed_100, zero_pow has_matrix_derivative_at_ratio]
  obtain ⟨j, hj0, hj⟩ := exists_coordinate_attaining_sup_valuation O h_loc_8439
  set z' : S.ι → Ω := (z j)⁻¹ • z with hz'
  have h_mem_1253 : ∀ i, z' i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    have hle : O.valuation (z i) ≤ O.valuation (z j) := by
      rw [← hj]
      exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
    have hpos : 0 < O.valuation (z j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj0)
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hpos).mpr hle
  obtain ⟨K', iK, iA, ρ, -, h_loc_12735, h_lt_505, -⟩ := ValuedFieldExtensions_6.D.exists_surjective_residue_map_1 (k := k) O hO
  have h_mem_353 : ∀ i, S.cont_diff_at_complex_linear_apply z' i ∈ O := fun i => (residue_polynomial_evaluation hO ρ h_loc_12735 h_mem_1253 (S.F i)).1
  have h1 : sup_coordinate_valuation O (S.cont_diff_at_complex_linear_apply z') = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h_mem_353 i)) ?_
    by_contra hlt
    replace hlt := not_le.mp hlt
    let analytic_action_of_algebraic_data : S.ι → K' := fun i => ρ ⟨z' i, h_mem_1253 i⟩
    have happ : S.cont_diff_at_complex_linear_apply analytic_action_of_algebraic_data = 0 := by
      funext i
      obtain ⟨h, he⟩ := residue_polynomial_evaluation hO ρ h_loc_12735 h_mem_1253 (S.F i)
      change aeval analytic_action_of_algebraic_data (S.F i) = 0
      rw [← he, h_lt_505]
      exact lt_of_le_of_lt (Finset.le_sup (f := fun i => O.valuation (S.cont_diff_at_complex_linear_apply z' i)) (Finset.mem_univ i)) hlt
    have hon : S.power_series_evaluation_condition analytic_action_of_algebraic_data := by
      intro P hP
      obtain ⟨h, he⟩ := residue_polynomial_evaluation hO ρ h_loc_12735 h_mem_1253 P
      rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← he]
      have h0 : (⟨aeval z' P, h⟩ : O) = 0 := Subtype.ext (RingHom.mem_ker.mp (evaluation_condition_smul_3 S hz (z j)⁻¹ hP))
      rw [h0, map_zero]
    have hzb : analytic_action_of_algebraic_data j = 1 := by
      have h_loc_21736 : (⟨z' j, h_mem_1253 j⟩ : O) = 1 := Subtype.ext (by simp [z', inv_mul_cancel₀ hj0])
      simp only [analytic_action_of_algebraic_data, h_loc_21736, map_one]
    have hinj : Function.Injective fun c : k => algebraMap k K' c • analytic_action_of_algebraic_data := by
      intro c c' h
      have := congrFun h j
      simpa [hzb] using this
    refine (Set.infinite_range_of_injective hinj).mono ?_ (BigradedVariableIdeal.exists_finite_field_parameters S.toBigradedVariableIdeal 1 (0 : S.ι → K'))
    rintro _ ⟨c, rfl⟩
    refine ⟨evaluation_condition_smul_3 S hon _, ?_⟩
    rw [Function.iterate_one]
    change S.cont_diff_at_complex_linear_apply (algebraMap k K' c • analytic_action_of_algebraic_data) = 0
    rw [eval_homogeneous_smul, happ, smul_zero]
  have h_loc_20426 : z = z j • z' := by
    funext i
    simp only [z', Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hj0]
  calc sup_coordinate_valuation O (S.cont_diff_at_complex_linear_apply z) = sup_coordinate_valuation O (S.cont_diff_at_complex_linear_apply (z j • z')) := by rw [← h_loc_20426]
    _ = O.valuation (z j) ^ S.d := by rw [eval_homogeneous_smul, sup_valuation_smul_1,              h1, mul_one, map_pow]
    _ = sup_coordinate_valuation O z ^ S.d := by rw [hj]

section pair
variable [IsAlgClosed k] [CharZero k] (S T : DerivationEmbeddingInvariance k) (hd : T.d = S.d)
include hd
omit hd in
theorem relfinrank_sup_le {F L : Type} [Field F] [Field L] [Algebra F L] {A B : IntermediateField F L}
    (h : A ≤ B) (E : IntermediateField F L) (hB : A.relfinrank B ≠ 0) :
    (A ⊔ E).relfinrank (B ⊔ E) ≤ A.relfinrank B := by
  have h_loc_3018 : A ≤ A ⊔ E := le_sup_left
  have h_loc_14001 : A ⊔ E ≤ B ⊔ E := sup_le_sup_right h E
  let _ : Algebra A (A ⊔ E : IntermediateField F L) := (inclusion h_loc_3018).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊔ E : IntermediateField F L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A (extendScalars h) := by
    rw [relfinrank_eq_finrank_of_le h] at hB
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hB)
  have key := adjoin_rank_le_of_isAlgebraic_right (A ⊔ E : IntermediateField F L) (extendScalars h)
  have hadj : adjoin (A ⊔ E : IntermediateField F L) ((extendScalars h : IntermediateField A L) : Set L) =
      extendScalars h_loc_14001 := by
    apply restrictScalars_injective F
    rw [restrictScalars_adjoin_eq_sup, coe_extendScalars, adjoin_self, extendScalars_restrictScalars,
      sup_comm B E]
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right h) le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  rw [hadj] at key
  rw [relfinrank_eq_finrank_of_le h, relfinrank_eq_finrank_of_le h_loc_14001]
  exact Cardinal.toNat_le_toNat key (Module.rank_lt_aleph0 _ _)

omit hd in
theorem sup_valuation_sum_elim {L α β : Type} [Field L] [Fintype α] [Fintype β] (O : ValuationSubring L)
    (a : α → L) (b : β → L) : sup_coordinate_valuation O (Sum.elim a b) = max (sup_coordinate_valuation O a) (sup_coordinate_valuation O b) := by
  unfold sup_coordinate_valuation
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

omit hd in
theorem mv_polynomial_aeval_mem_intermediate_field {F L α : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) {x : α → L}
    (hx : ∀ i, x i ∈ E) (P : MvPolynomial α F) : aeval x P ∈ E := by
  have hP : aeval x P ∈ Algebra.adjoin F (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (S := E.toSubalgebra) (by rintro _ ⟨i, rfl⟩; exact hx i)) hP

theorem frame_union_of_general_position {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition_1 Y) (hQ : T.power_series_evaluation_condition Q) (h0 : Q ≠ 0)
    (hs : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q)) = eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim Y Q)) (hr : exists_intermediate_field_with_indep_generators Q ⊆ adjoin k (exists_intermediate_field_with_indep_generators Y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply Q)))
    (hn : (S.n : Cardinal) + 1 ≤ trdeg_of_independent_coordinate_polynomials k (Set.range (Sum.elim Y Q))) : trdeg_of_independent_coordinate_polynomials k (Set.range (Sum.elim Y Q)) = S.n + 1 ∧
      (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ⊔ T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)).relfinrank (S.exists_bounded_conjugate_fields Y ⊔ T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)) = S.d ^ S.n := by
  classical
  have has_matrix_derivative_at_ratio : 0 < S.d := by have := S.two_le; omega
  have h_loc_5739 : S.power_series_evaluation_condition Y := hY.ge
  obtain ⟨M, hM⟩ := exists_nat_height_of_finite (k := k) (Set.finite_range (Sum.elim Y Q))
  have wed_100 : ∀ O : ValuationSubring K, Over k O →
      max 1 (sup_coordinate_valuation O (Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q))) = max 1 (sup_coordinate_valuation O (Sum.elim Y Q)) ^ S.d := by
    intro O hO
    rw [sup_valuation_sum_elim, sup_valuation_sum_elim, exists_lift_preserving_sup_valuation S h_loc_5739 O hO, exists_lift_preserving_sup_valuation T hQ O hO, hd]
    have hmono : Monotone (fun x : O.ValueGroup => x ^ S.d) := fun a b h => pow_le_pow_left' h _
    generalize sup_coordinate_valuation O Y = a
    generalize sup_coordinate_valuation O Q = b
    rw [show max 1 (max a b) ^ S.d = max (1 ^ S.d) (max a b ^ S.d) from hmono.map_max,
      show max a b ^ S.d = max (a ^ S.d) (b ^ S.d) from hmono.map_max, one_pow]
  have ht : ∀ i, Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q) i ∈ adjoin k (Set.range (Sum.elim Y Q)) := by
    rintro (i | i)
    · exact mv_polynomial_aeval_mem_intermediate_field _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inl l, rfl⟩) _
    · exact mv_polynomial_aeval_mem_intermediate_field _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have exists_weighted_homogeneous_monic_relation := valuation_bound_of_equal_relations (Sum.elim Y Q) (Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q)) hs ht has_matrix_derivative_at_ratio hM wed_100
  rw [Set.Sum.elim_range, adjoin_union] at exists_weighted_homogeneous_monic_relation
  set A := S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ⊔ T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)
  set E := S.exists_bounded_conjugate_fields Y ⊔ T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)
  set C := adjoin k (Set.range (Sum.elim Y Q))
  have h_le_6484 : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ≤ S.exists_bounded_conjugate_fields Y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact mv_polynomial_aeval_mem_intermediate_field _ (fun l => subset_adjoin k (Set.range Y) ⟨l, rfl⟩) _)
  have h_loc_3018 : A ≤ E := sup_le_sup_right h_le_6484 _
  have h_loc_9028 : E ≤ C := by
    refine sup_le (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact mv_polynomial_aeval_mem_intermediate_field _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hmul := relfinrank_mul_relfinrank h_loc_3018 h_loc_9028
  change A.relfinrank C = S.d ^ M at exists_weighted_homogeneous_monic_relation
  have happ := S.relative_rank_eq_degree_pow hY
  have hb : A.relfinrank E ≤ S.d ^ S.n :=
    (relfinrank_sup_le h_le_6484 _ (by rw [happ]; positivity)).trans_eq happ
  obtain ⟨j, hj⟩ : ∃ j, Q j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  obtain ⟨i, hi⟩ : ∃ i, T.cont_diff_at_complex_linear_apply Q i ≠ 0 := by
    by_contra hc
    push Not at hc
    have hX : (X (Sum.inr j) : MvPolynomial (S.ι ⊕ T.ι) k) ∈ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q)) := by
      simp [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, hc]
    rw [hs] at hX
    exact hj (by simpa [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] using hX)
  have hsub : exists_intermediate_field_with_indep_generators Y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply Q) ⊆ (E : Set K) := by
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact div_mem (le_sup_left (b := T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_left (b := T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)) (subset_adjoin k _ ⟨b, rfl⟩))
    · exact div_mem (le_sup_right (a := S.exists_bounded_conjugate_fields Y) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_right (a := S.exists_bounded_conjugate_fields Y) (subset_adjoin k _ ⟨b, rfl⟩))
  have log_height_rat_cast_le_1 : ∀ a ∈ exists_intermediate_field_with_indep_generators Q, a ∈ E := fun a ha => adjoin_le_iff.mpr hsub (hr ha)
  have hu : ∀ l, ((Q j)⁻¹ • Q) l ∈ E := fun l => log_height_rat_cast_le_1 _ ⟨l, j, by simp [div_eq_mul_inv, mul_comm]⟩
  have h_loc_16678 : Q = Q j • ((Q j)⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
  have h_loc_88 : T.cont_diff_at_complex_linear_apply Q i = Q j ^ S.d * T.cont_diff_at_complex_linear_apply ((Q j)⁻¹ • Q) i := by
    conv_lhs => rw [h_loc_16678, eval_homogeneous_smul]
    rw [hd]
    rfl
  have ten_101 : Q j ^ S.d ∈ E := by
    have eva_108 : T.cont_diff_at_complex_linear_apply ((Q j)⁻¹ • Q) i ≠ 0 := fun h => hi (by rw [h_loc_88, h, mul_zero])
    rw [show Q j ^ S.d = T.cont_diff_at_complex_linear_apply Q i / T.cont_diff_at_complex_linear_apply ((Q j)⁻¹ • Q) i by rw [h_loc_88, mul_div_assoc, div_self eva_108, mul_one]]
    exact div_mem (le_sup_right (a := S.exists_bounded_conjugate_fields Y) (subset_adjoin k _ ⟨i, rfl⟩)) (mv_polynomial_aeval_mem_intermediate_field E hu _)
  have hint : IsIntegral E (Q j) :=
    ⟨Polynomial.X ^ S.d - Polynomial.C ⟨_, ten_101⟩, Polynomial.monic_X_pow_sub_C _ has_matrix_derivative_at_ratio.ne', by simp⟩
  have := adjoin.finiteDimensional hint
  have h_le_5179 : extendScalars h_loc_9028 ≤ E⟮Q j⟯ := by
    intro x hx
    change x ∈ (E⟮Q j⟯).restrictScalars k
    rw [restrictScalars_adjoin_eq_sup]
    refine (adjoin_le_iff.mpr ?_ : C ≤ E ⊔ adjoin k {Q j}) hx
    rintro _ ⟨l | l, rfl⟩
    · exact le_sup_left (b := adjoin k {Q j}) (le_sup_left (b := T.exists_bounded_conjugate_fields (T.cont_diff_at_complex_linear_apply Q)) (subset_adjoin k _ ⟨l, rfl⟩))
    · have hl : Q l = Q l / Q j * Q j := by field_simp
      change Q l ∈ E ⊔ adjoin k {Q j}
      rw [hl]
      exact mul_mem (le_sup_left (b := adjoin k {Q j}) (log_height_rat_cast_le_1 _ ⟨l, j, rfl⟩))
        (le_sup_right (a := E) (mem_adjoin_simple_self k (Q j)))
  have ha : E.relfinrank C ≤ S.d := by
    rw [relfinrank_eq_finrank_of_le h_loc_9028]
    refine (IntermediateField.finrank_le_of_le_right h_le_5179).trans ?_
    rw [adjoin.finrank hint]
    refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (Q j)
      (Polynomial.X_pow_sub_C_ne_zero has_matrix_derivative_at_ratio (⟨_, ten_101⟩ : E)) (by simp))).trans ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hM] at hn
  norm_cast at hn
  have hM' : M = S.n + 1 := by
    have hle : S.d ^ M ≤ S.d ^ (S.n + 1) := by
      rw [← exists_weighted_homogeneous_monic_relation, ← hmul, pow_succ]
      exact Nat.mul_le_mul hb ha
    have := (Nat.pow_le_pow_iff_right S.two_le).mp hle
    omega
  refine ⟨by rw [hM, hM']; push_cast; rfl, le_antisymm hb ?_⟩
  have has_independent_restrictions : S.d ^ S.n * S.d ≤ A.relfinrank E * S.d := by
    rw [← pow_succ, ← hM', ← exists_weighted_homogeneous_monic_relation, ← hmul]
    exact Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right has_independent_restrictions has_matrix_derivative_at_ratio
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem transformed_field_le (Y : S.ι → K) : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ≤ S.exists_bounded_conjugate_fields Y := by
  rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

omit hd [IsAlgClosed k] [CharZero k] in
theorem evaluation_condition_comp (φ : K →ₐ[k] K) {Y : S.ι → K} (hY : S.power_series_evaluation_condition Y) : S.power_series_evaluation_condition (φ ∘ Y) := by
  intro P hP
  have hP' : aeval Y P = 0 := hY hP
  change aeval (fun i => φ (Y i)) P = 0
  rw [← comp_aeval_apply, hP', map_zero]

omit hd [IsAlgClosed k] [CharZero k] in
theorem evaluation_comp_hom (φ : K →ₐ[k] K) (Y : S.ι → K) : S.cont_diff_at_complex_linear_apply (φ ∘ Y) = φ ∘ S.cont_diff_at_complex_linear_apply Y := by
  funext i
  exact (comp_aeval_apply Y φ (S.F i)).symm

omit hd in
theorem exists_map_of_equal_evaluations [IsAlgClosed K] {Y Y' : S.ι → K} (hY : S.power_series_evaluation_condition Y) (E : IntermediateField k K)
    (h : (S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ⊔ E).relfinrank (S.exists_bounded_conjugate_fields Y ⊔ E) = S.d ^ S.n) (hY' : S.power_series_evaluation_condition Y') (he : S.cont_diff_at_complex_linear_apply Y' = S.cont_diff_at_complex_linear_apply Y) :
    ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ ∀ a ∈ E, φ a = a := by
  classical
  set L := S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ⊔ E with hL
  have hle : L ≤ S.exists_bounded_conjugate_fields Y ⊔ E := sup_le_sup_right (transformed_field_le S Y) E
  have hadj : adjoin L (Set.range Y) = extendScalars hle := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, extendScalars_restrictScalars, hL]
    change S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y) ⊔ E ⊔ S.exists_bounded_conjugate_fields Y = S.exists_bounded_conjugate_fields Y ⊔ E
    rw [sup_right_comm, sup_eq_right.2 (transformed_field_le S Y)]
  have hfin : Module.finrank L (adjoin L (Set.range Y)) = S.d ^ S.n := by
    rw [hadj, ← relfinrank_eq_finrank_of_le]
    exact h
  have hpos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have : FiniteDimensional L (adjoin L (Set.range Y)) := FiniteDimensional.of_finrank_pos (hfin ▸ hpos)
  have hsep : ∀ i, IsSeparable L (Y i) := fun i => by
    have hi : IsIntegral L (Y i) :=
      (isIntegral_iff (x := (⟨Y i, subset_adjoin L _ ⟨i, rfl⟩⟩ : adjoin L (Set.range Y)))).1 (.of_finite L _)
    exact (minpoly.irreducible hi).separable
  have hcard := ValuedFieldExtensions_6.D.iterate_relative_rank_bound (k := L) Y hsep
  rw [hfin] at hcard
  have hsub : {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} ⊆ {y | S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[1] y = S.cont_diff_at_complex_linear_apply Y} := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨evaluation_condition_comp S ((τ : K →ₐ[L] K).restrictScalars k) hY, ?_⟩
    rw [Function.iterate_one]
    refine (evaluation_comp_hom S ((τ : K →ₐ[L] K).restrictScalars k) Y).trans ?_
    funext i
    exact τ.commutes ⟨S.cont_diff_at_complex_linear_apply Y i, le_sup_left (b := E) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard]; simpa using S.integral_adjoin_transfer_1 1 (S.cont_diff_at_complex_linear_apply Y)) (S.exists_finite_field_parameters 1 (S.cont_diff_at_complex_linear_apply Y))
  obtain ⟨τ, hτ⟩ : Y' ∈ {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} := heq ▸ ⟨hY', by simpa using he⟩
  exact ⟨τ.restrictScalars k, hτ.symm, fun a ha => τ.commutes ⟨a, le_sup_right (a := S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply Y)) ha⟩⟩
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem exists_lift_monic_root [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω) {p : Polynomial O}
    (hp : p.Monic) {c : Ω} (hc : (p.map ξ).IsRoot c) : ∃ b, ξ b = c := by
  induction h : p.natDegree generalizing p with
  | zero =>
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hp h
    simp at hc
  | succ n ih =>
    have exists_weighted_homogeneous_monic_relation : (p.map (algebraMap O K)).natDegree = n + 1 := by
      rw [Polynomial.Monic.natDegree_map hp, h]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap O K)) fun h0 => by
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at exists_weighted_homogeneous_monic_relation
      omega
    have h_mem_2136 : IsIntegral O r := ⟨p, hp, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
    obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_mem_2136
    have scaled_root_bound : p.IsRoot r' := by
      apply Subtype.val_injective
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
      simpa using hr
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr scaled_root_bound
    have hm : (p /ₘ (Polynomial.X - Polynomial.C r')).Monic :=
      (Polynomial.monic_X_sub_C r').of_mul_monic_left (hfac.symm ▸ hp)
    have hn : (p /ₘ (Polynomial.X - Polynomial.C r')).natDegree = n := by
      have := congrArg Polynomial.natDegree hfac
      rw [(Polynomial.monic_X_sub_C r').natDegree_mul hm, Polynomial.natDegree_X_sub_C, h] at this
      omega
    rw [← hfac, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨r', hc.symm⟩
    · exact ih hm hc hn

omit [IsAlgClosed k] [CharZero k] [Algebra k K] hd in
theorem mem_range_of_integral [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω)
    {A : Subalgebra k Ω} (hA : ∀ a ∈ A, a ∈ ξ.range) {c : Ω} (hc : IsIntegral A c) : c ∈ ξ.range := by
  obtain ⟨p, hp, hpc⟩ := hc
  have hl : p.map (algebraMap A Ω) ∈ Polynomial.lifts ξ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact RingHom.mem_range.mp (hA _ (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  obtain ⟨b, hb⟩ := exists_lift_monic_root ξ hqm (c := c) (by
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map]
    exact hpc)
  exact ⟨b, hb⟩

omit [IsAlgClosed k] [CharZero k] hd in
theorem mem_valuation_subring_of_integral_4 {O : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ O) {c : K}
    (hc : IsIntegral A c) : c ∈ O := by
  obtain ⟨p, hp, hpc⟩ := hc
  let f : A →+* O := (algebraMap A K).codRestrict O fun a => hA _ a.2
  have hint : IsIntegral O c := ⟨p.map f, hp.map f, by
    rw [Polynomial.eval₂_map]
    exact hpc⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact b.2

omit hd in
theorem coordinate_transfer_of_automorphism [IsAlgClosed K] [IsAlgClosed Ω] {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition_1 Y) (hQ : T.power_series_evaluation_condition Q)
    (ht : ∀ Y', S.power_series_evaluation_condition Y' → S.cont_diff_at_complex_linear_apply Y' = S.cont_diff_at_complex_linear_apply Y → ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ φ ∘ T.cont_diff_at_complex_linear_apply Q = T.cont_diff_at_complex_linear_apply Q)
    {y : S.ι → Ω} {q : T.ι → Ω} (hy : S.power_series_evaluation_condition y) (h : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply Y) (T.cont_diff_at_complex_linear_apply Q)) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply y) q)) :
    ∃ q', eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim Y Q) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q') ∧ T.cont_diff_at_complex_linear_apply q' = q := by
  classical
  obtain ⟨O, hO, hx, ξ, h_loc_14106, h_loc_2015, h_ne_zero_246⟩ := exists_alg_closed_valuation_extension (Ω := K) (K := Ω) h
  have h_le_6484 : ∀ i, S.cont_diff_at_complex_linear_apply Y i ∈ O := fun i => hx (Sum.inl i)
  have h_loc_5163 : ∀ j, T.cont_diff_at_complex_linear_apply Q j ∈ O := fun j => hx (Sum.inr j)
  have h_loc_8983 : ∀ i, ξ ⟨_, h_le_6484 i⟩ = S.cont_diff_at_complex_linear_apply y i := fun i => h_loc_2015 (Sum.inl i)
  have h_loc_15140 : ∀ j, ξ ⟨_, h_loc_5163 j⟩ = q j := fun j => h_loc_2015 (Sum.inr j)
  have hcong : ∀ a b : O, ξ a = ξ b → O.valuation ((a : K) - b) < 1 := fun a b hab =>
    (h_ne_zero_246 (a - b)).mp (by rw [map_sub, hab, sub_self])
  have h_loc_6189 : ∀ a b : O, O.valuation ((a : K) - b) < 1 → ξ a = ξ b := fun a b hab =>
    sub_eq_zero.mp (by rw [← map_sub]; exact (h_ne_zero_246 (a - b)).mpr hab)
  have hyr : ∀ i, y i ∈ ξ.range := fun i => by
    refine mem_range_of_integral ξ (fun a ha => ?_) (S.coordinate_algebraic_over_generated_algebra hy i)
    refine Algebra.adjoin_le (S := { ξ.range with
      algebraMap_mem' := fun c => ⟨⟨_, hO c⟩, h_loc_14106 c⟩ }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact ⟨_, h_loc_8983 j⟩
  choose z hz using fun i => RingHom.mem_range.mp (hyr i)
  obtain ⟨Y', h_arg_10651, h_arg_11617, h_arg_182⟩ := S.valuation_bound_of_iterated_coordinates 1 ((S.general_position_transform_iff hY.ge).mpr hY) O hO (fun i => (z i : K))
    (fun i => (z i).2) (fun P hP => by
      obtain ⟨hm, he⟩ := residue_polynomial_evaluation hO ξ h_loc_14106 (fun i => (z i).2) P
      refine (h_ne_zero_246 ⟨_, hm⟩).mp ?_
      rw [he]
      simp only [Subtype.coe_eta, hz]
      exact RingHom.mem_ker.mp (hy hP))
    (fun i => by
      obtain ⟨hm, he⟩ := residue_polynomial_evaluation hO ξ h_loc_14106 (fun i => (z i).2) (S.F i)
      refine hcong ⟨_, hm⟩ ⟨_, h_le_6484 i⟩ ?_
      rw [he, h_loc_8983]
      simp only [Subtype.coe_eta, hz]
      rfl)
  rw [Function.iterate_one] at h_arg_11617
  have h_mem_322 : ∀ i, Y' i ∈ O := fun i => by
    have := O.add_mem _ _ (O.mem_of_valuation_le_one _ (h_arg_182 i).le) (z i).2
    rwa [sub_add_cancel] at this
  have h_loc_1612 : ∀ i, ξ ⟨_, h_mem_322 i⟩ = y i := fun i => by
    rw [← hz i]
    exact h_loc_6189 _ _ (h_arg_182 i)
  obtain ⟨φ, h_loc_3172, h_loc_24882⟩ := ht Y' h_arg_10651 h_arg_11617
  have h_loc_11436 : T.power_series_evaluation_condition (φ ∘ Q) := by
    intro P hP
    show aeval (fun j => (φ : K →ₐ[k] K) (Q j)) P = 0
    rw [← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp (hQ hP), map_zero]
  have h_loc_8182 : T.cont_diff_at_complex_linear_apply (φ ∘ Q) = T.cont_diff_at_complex_linear_apply Q := by
    have := map_polynomial_action T (φ : K →ₐ[k] K) Q
    rw [AlgEquiv.coe_toAlgHom] at this
    rw [this, h_loc_24882]
  have h_mem_950 : ∀ j, φ (Q j) ∈ O := fun j => by
    have hi := T.coordinate_algebraic_over_generated_algebra h_loc_11436 j
    rw [h_loc_8182] at hi
    refine mem_valuation_subring_of_integral_4 (fun a ha => ?_) hi
    refine Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hO }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact h_loc_5163 j
  refine ⟨fun j => ξ ⟨_, h_mem_950 j⟩, fun P hP => ?_, funext fun j => ?_⟩
  · have hx' : ∀ s, Sum.elim Y' (φ ∘ Q) s ∈ O := fun s => by
      cases s with
      | inl i => exact h_mem_322 i
      | inr j => exact h_mem_950 j
    obtain ⟨hm, he⟩ := residue_polynomial_evaluation hO ξ h_loc_14106 hx' P
    have h_loc_24996 : (fun s => ξ ⟨Sum.elim Y' (φ ∘ Q) s, hx' s⟩) = Sum.elim y fun j => ξ ⟨_, h_mem_950 j⟩ := by
      funext s
      cases s with
      | inl i => exact h_loc_1612 i
      | inr j => rfl
    have h0 : aeval (Sum.elim Y' (φ ∘ Q)) P = 0 := by
      have e : Sum.elim Y' (φ ∘ Q) = fun s => (φ : K →ₐ[k] K) (Sum.elim Y Q s) := by
        rw [← h_loc_3172]
        funext s
        cases s <;> rfl
      rw [e, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp hP, map_zero]
    show aeval _ P = 0
    rw [← h_loc_24996, ← he, show (⟨_, hm⟩ : O) = 0 from Subtype.ext h0, map_zero]
  · obtain ⟨hm, he⟩ := residue_polynomial_evaluation hO ξ h_loc_14106 (x := fun j => φ (Q j)) h_mem_950 (T.F j)
    show aeval _ (T.F j) = q j
    rw [← he, ← h_loc_15140 j]
    exact congrArg ξ (Subtype.ext (congrFun h_loc_8182 j))
omit [IsAlgClosed k] [CharZero k] hd in
theorem algebraic_independent_pow [Algebra Ω K] {t : ι → K} (ht : AlgebraicIndependent Ω t) {n : ℕ}
    (hn : 0 < n) : AlgebraicIndependent Ω fun i => t i ^ n := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have he : (aeval fun i => t i ^ n : MvPolynomial ι Ω →ₐ[Ω] K) = (aeval t).comp (expand n) := by
    ext i
    simp
  rw [he, AlgHom.coe_comp]
  exact ht.comp (expand_injective hn)
omit [IsAlgClosed k] [CharZero k] hd in
theorem joint_relations_eval {y : S.ι → Ω} {q : T.ι → Ω} {y' : S.ι → K} {q' : T.ι → K}
    (h : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) = eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q')) :
    eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply y) (T.cont_diff_at_complex_linear_apply q)) = eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply y') (T.cont_diff_at_complex_linear_apply q')) := by
  have key : ∀ {M : Type} [Field M] [Algebra k M] (a : S.ι → M) (b : T.ι → M),
      eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply a) (T.cont_diff_at_complex_linear_apply b)) = (eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim a b)).comap
        (bind₁ (Sum.elim (fun i => rename Sum.inl (S.F i)) (fun j => rename Sum.inr (T.F j)))) := by
    intro M _ _ a b
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, Ideal.mem_comap, aeval_bind₁]
    congr! 2
    ext (i | j) <;> simp [BigradedVariableIdeal.cont_diff_at_complex_linear_apply, aeval_rename]
  rw [key, key, h]
omit [IsAlgClosed k] [CharZero k] hd in
theorem frame_representative_union_bound (j : Ω →ₐ[k] K) (y : σ → Ω) (q : T.ι → Ω) :
    exists_intermediate_field_with_indep_generators (j ∘ q) ⊆ adjoin k (exists_intermediate_field_with_indep_generators (j ∘ y) ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply (j ∘ q))) ↔ exists_intermediate_field_with_indep_generators q ⊆ adjoin k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q)) := by
  have hj : Function.Injective j := (j : Ω →+* K).injective
  rw [representatives_comp_embedding, representatives_comp_embedding, map_polynomial_action, representatives_comp_embedding, ← Set.image_union, ← IntermediateField.adjoin_map,
    IntermediateField.coe_map, Set.image_subset_image_iff hj]
theorem joint_relation_transfer {y : S.ι → Ω} {q : T.ι → Ω} (hs : joint_relation_ideal_1 k (S.cont_diff_at_complex_linear_apply y) (T.cont_diff_at_complex_linear_apply q) = joint_relation_ideal_1 k y q)
    (hr : exists_intermediate_field_with_indep_generators q ⊆ adjoin k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q))) {y' : S.ι → K} {q' : T.ι → K} (h : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q') = joint_relation_ideal_1 k y q) :
    eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply y') (T.cont_diff_at_complex_linear_apply q')) = joint_relation_ideal_1 k y q ∧ exists_intermediate_field_with_indep_generators q' ⊆ adjoin k (exists_intermediate_field_with_indep_generators y' ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q')) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := exists_extrema_of_bounded_zpow k Ω
  have hS : 0 < S.d := by have := S.two_le; omega
  have eva_108 : ∀ i, t i ≠ 0 := ht.ne_zero
  have hx : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q))) = joint_relation_ideal_1 k y q := joint_relation_ideal_eq ht y q
  have h_loc_22735 : ∀ (c : L) (w : S.ι → Ω), S.cont_diff_at_complex_linear_apply (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ S.cont_diff_at_complex_linear_apply w) := by
    intro c w
    rw [eval_homogeneous_smul]
    exact congrArg _ (map_polynomial_action S (IsScalarTower.toAlgHom k Ω L) w)
  have h_loc_8955 : ∀ (c : L) (w : T.ι → Ω), T.cont_diff_at_complex_linear_apply (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ T.cont_diff_at_complex_linear_apply w) := by
    intro c w
    rw [eval_homogeneous_smul, hd]
    exact congrArg _ (map_polynomial_action T (IsScalarTower.toAlgHom k Ω L) w)
  have ten_101 : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (t 0 ^ S.d • (algebraMap Ω L ∘ S.cont_diff_at_complex_linear_apply y)) (t 1 ^ S.d • (algebraMap Ω L ∘ T.cont_diff_at_complex_linear_apply q))) =
      joint_relation_ideal_1 k (S.cont_diff_at_complex_linear_apply y) (T.cont_diff_at_complex_linear_apply q) := joint_relation_ideal_eq (algebraic_independent_pow ht hS) (S.cont_diff_at_complex_linear_apply y) (T.cont_diff_at_complex_linear_apply q)
  refine ⟨?_, ?_⟩
  · rw [← joint_relations_eval S T (hx.trans h.symm), h_loc_22735, h_loc_8955, ten_101, hs]
  · obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := exists_common_field_of_same_relations (hx.trans h.symm)
    have hy' : y' = j' ∘ (x₀ ∘ Sum.inl) := by rw [← Function.comp_assoc, hj']; rfl
    have hq' : q' = j' ∘ (x₀ ∘ Sum.inr) := by rw [← Function.comp_assoc, hj']; rfl
    have hy₁ : j ∘ (x₀ ∘ Sum.inl) = t 0 • (algebraMap Ω L ∘ y) := by rw [← Function.comp_assoc, hj]; rfl
    have hq₁ : j ∘ (x₀ ∘ Sum.inr) = t 1 • (algebraMap Ω L ∘ q) := by rw [← Function.comp_assoc, hj]; rfl
    rw [hy', hq', frame_representative_union_bound, ← frame_representative_union_bound T j, hy₁, hq₁, h_loc_8955, cartier_image_smul _ (eva_108 0),
      cartier_image_smul _ (eva_108 1), cartier_image_smul _ (pow_ne_zero _ (eva_108 1))]
    have hr' := (frame_representative_union_bound T (IsScalarTower.toAlgHom k Ω L) y q).2 hr
    rw [map_polynomial_action] at hr'
    exact hr'
end pair

end
end ValuedFieldExtensions_6.ValuationExtension_4
