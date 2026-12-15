import P.ExistsBaseCoordinatesOfGaloisStableLin_M07364
import P.ContDiffAndPolynomialOfLinearGenerator_M02611
import P.PowMulMemOfSpanMulLe_M88735

namespace ind_102

open ind_102.K MvPolynomial

theorem exists_witt_coefficients_of_support_bound (M : Equ_100) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : Alg_100 →+* K}

theorem DirectSumDecomposition.exists_polynomial_relations_of_integral {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : DirectSumDecomposition ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (satisfies_polynomial_system (ε.comp (algebraMap R Alg_100)) S P ↔ Z P)) :
    has_primitive_code (mem_of_degree_and_coeff_bounds R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (satisfies_polynomial_system (ε.comp (algebraMap R Alg_100)) S P ↔ Z P) := by
  refine .chain_of_injective_reindexing (ComputablePred.to_re ((DerivationPlaceConditions.decide (ε := ε)
    (P := fun (L : List projections_preserve_neg_eigenspace) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (satisfies_polynomial_system (ε.comp (algebraMap R Alg_100)) (mem_of_degree_and_coeff_bounds R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.projective_point_condition_mono (.derivation_place_forall fun j => (DerivationPlaceConditions.aut_100 fun k => (⟨j, k⟩ : Σ j, d j)).prime_power_window_not)
      (.iff (.satisfies_system_after_base_change .analytic_at_matrix_of fun j k => .exists_complex_lattice_realization _) (DerivationPlaceConditions.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := polynomial_encoding_surjective S
  exact ⟨L, k⟩

theorem DirectSumDecomposition.mat_100 [Fintype κ] {P : (κ → K) → K → Prop}
    (h : DirectSumDecomposition ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : has_primitive_code (mem_of_degree_and_coeff_bounds Alg_100 (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .chain_of_injective_reindexing ((DerivationPlaceConditions.decide (ε := ε) (P := fun (L : List projections_preserve_neg_eigenspace) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (cont_diff_and_polynomial_of_linear_generators Alg_100 _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (cont_diff_and_polynomial_of_linear_generators Alg_100 _ m) ≠ 0)
    (.projective_point_condition_mono (DerivationPlaceConditions.comp h (.const ())) (DerivationPlaceConditions.bounded_complexity_exists_mem (P := fun (a : List projections_preserve_neg_eigenspace × projections_preserve_neg_eigenspace) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (cont_diff_and_polynomial_of_linear_generators Alg_100 _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (cont_diff_and_polynomial_of_linear_generators Alg_100 _ a.2) ≠ 0)
      (.eve_100 (IsTerm.eq (.cont_diff_and_polynomial_of_linear_generators .snd fun o => by cases o <;> exact .exists_complex_lattice_realization _) .exists_bounded_local_ideal_expansion)
        (.matrix_abs_value_exists_1 (IsTerm.eq (.cont_diff_and_polynomial_of_linear_generators .snd fun o => by cases o <;> exact .exists_complex_lattice_realization _) .exists_bounded_local_ideal_expansion).prime_power_window_not)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [mem_of_degree_and_coeff_bounds, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, complex_auxiliary_function_1⟩ := DerivationPlaceConditions.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((complex_auxiliary_function_1 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (kernel_mem_iff_vanishing _ T)
  obtain ⟨L, hL⟩ := polynomial_encoding_surjective (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft Alg_100 κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    eval_two_hom_option_eq_eval_map ε x z c.f
  have symmetric_shear_conjugation : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot symmetric_shear_conjugation)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem place_condition_of_derivations [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (DerivationPlaceConditions.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.exists_integral_reindexing fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem fiber_small_or_compl_small {Q : ind_102.K.Bou_100 Alg_100 (Option ι)} (h : matrix_abs_value Q) (ε : Alg_100 →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft Alg_100 ι s).natDegree, fun x => ?_⟩
    have e := fun y => eval_two_hom_option_eq_eval_map ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft Alg_100 ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft Alg_100 ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem DerivationPlaceConditions.exists_finite_generators_affine_image [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := val_166.matrix_span_of_local_relations (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (DerivationPlaceConditions.decide (ε := ε) (.lattice_spanning_witness_of_partition (place_condition_of_derivations (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (place_condition_of_derivations (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).prime_power_window_not .snd))) fun a => by
    obtain ⟨Q, -, hQ, complex_auxiliary_function_1⟩ := DerivationPlaceConditions.lift h
    obtain ⟨n, hn⟩ := fiber_small_or_compl_small (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => complex_auxiliary_function_1 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (place_condition_of_derivations h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (power_growth_estimate_of_le_pow a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem primitive_code_bounded_embedding_list (l : List Alg_100) : has_primitive_code id fun b : ℕ => ∀ z ∈ l, z ∈ bounded_embedding_set b := by
  obtain ⟨S, -, h⟩ := PolynomialExtensions.exists_measurable_bounded_enclosure
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem DirectSumDecomposition.adic_lifting_of_orthogonality {P : Alg_100 → Prop} (h : DirectSumDecomposition (RingHom.id Alg_100) fun x : Unit → Alg_100 => P (x ()))
    (hf : {y | P y}.Finite) : has_primitive_code id fun b : ℕ => ∀ y, P y → y ∈ bounded_embedding_set b := by
  obtain ⟨S, h1, h2⟩ := PolynomialExtensions.exists_computable_algebraic_enumeration
  refine .chain_of_injective_reindexing ((DerivationPlaceConditions.decide (ε := RingHom.id Alg_100) (P := fun b (x : Unit → Alg_100) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.projective_point_condition_mono (DerivationPlaceConditions.comp h (.const ()))
      (DerivationPlaceConditions.bounded_complexity_exists_mem (P := fun (a : ℕ × Alg_100) _ (x : Unit → Alg_100) => x () = a.2)
        (IsTerm.eq (.exists_complex_lattice_realization ()) (IsTerm.algebraic_relation_of_cofinite_specializations (c := fun a : ℕ × Alg_100 => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := FieldCoordinates.exists_common_embedding_bound hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem primitive_code_generator_eq_adjoin (l : List Alg_100) : has_primitive_code id fun θ : Alg_100 =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := PolynomialExtensions.exists_automorphism_fixing_set computable_ring_of_algebraic_arithmetic
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .chain_of_injective_reindexing ((val_166.eventually_mono (val_166.computable_pred_forall_mem_list (r := fun (θ : Alg_100) z => z ∈ gen θ)
      (val_166.comp_pow_eq_pow_comp (PolynomialExtensions.computable_generated_membership computable_ring_of_algebraic_arithmetic) .id) (.const l))
    (val_166.computable_pred_forall_mem_list (r := fun (θ : Alg_100) distinguished_filtration => distinguished_filtration = [θ]) (val_166.computable_pred_eq (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((exists_witt_coefficients_of_support_bound _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := exists_witt_coefficients_of_support_bound (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun distinguished_filtration hy => ?_⟩⟩
  · rw [hα, FieldCoordinates.mem_gen_iff_fixed]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => FieldCoordinates.mem_gen_iff_fixed.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem primitive_code_coefficients_mem_list {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    has_primitive_code id fun l : List Alg_100 => ∀ m ∈ S, ∀ d, algebraMap R Alg_100 (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R Alg_100 (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem normalized_generic_point_comp [Fintype ι] {P : A → (ι → Alg_100) → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => Alg_100) (EtaleSolution (RingHom.id Alg_100)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → Alg_100, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := val_166.matrix_span_of_local_relations
    (r := fun a (l : List Alg_100) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (DerivationPlaceConditions.derivation_place_predicate (ε := RingHom.id Alg_100) ((h.comp (g := fun a : A × List Alg_100 => a.1) .fst).subst
      fun j => IsTerm.algebraic_relation_of_cofinite_specializations (c := fun a : A × List Alg_100 => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, exists_square_decomposition_of_quartic⟩

end ind_102
