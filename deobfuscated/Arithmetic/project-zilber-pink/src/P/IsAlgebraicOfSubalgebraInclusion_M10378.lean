import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.MeasureContinuityCondition_M49724
import P.ConeConditionOfPrimeWindows_M71663
import P.ExistsExtremaOfBoundedZpow_M54936
import P.ExistsBoundedStabilizerLift_M83854
import P.DetDenNeZero_M11879
import P.AdjoinRangeComparison_M27335
import P.AdjugateEntryMem_M67513
import P.DifferentialMemClosureOfUniformizer_M04783

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.C

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

noncomputable section

theorem exists_countable_subfield_containing_finset (S : Finset ℂ) : ∃ com_109 : IntermediateField ℚ ℂ, Countable com_109 ∧
    (∀ z : ℂ, IsAlgebraic com_109 z → z ∈ com_109) ∧ ∀ c ∈ S, c ∈ com_109 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem algebraic_closure_le_factor_field {com_109 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic com_109 z → z ∈ com_109) :
    algebraicClosure ℚ ℂ ≤ com_109 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem exists_bounded_generators_up_to_radical {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : is_bounded_polynomial_ideal Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, h_arg_507, hlo_136⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(h_arg_507 hb).1, (h_arg_507 hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, hlo_136]

theorem mem_map_range_of_coeff_mem {n : ℕ} {com_109 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ com_109) : g ∈ Set.range (MvPolynomial.map (algebraMap com_109 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem total_degree_map_complex {n : ℕ} {com_109 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) com_109) :
    (MvPolynomial.map (algebraMap com_109 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap com_109 ℂ))]

theorem vars_map_injective {n : ℕ} {com_109 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) com_109) :
    (MvPolynomial.map (algebraMap com_109 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap com_109 ℂ))

theorem card_independent_le_degree {n : ℕ} {com_109 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent com_109 (fun i : S => ξ i)) : S.card ≤ total_degree_aeval_le_sq com_109 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ AnalyticFieldExtensions_1.exi_111 com_109 (Set.range ξ) := by
    unfold AnalyticFieldExtensions_1.exi_111
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid com_109 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← differentiable_map_condition_3.finite_place_chordal_distance_properties.adjoin_range_comparison] at h1
  exact_mod_cast h1

theorem is_algebraic_of_subalgebra_inclusion {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem algebraic_over_adjoin_1 {com_109 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin com_109 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin com_109 B) b) :
    IsAlgebraic (IntermediateField.adjoin com_109 B) a := by
  rw [← AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.differential_mem_closure_of_uniformizer] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid com_109 ℂ).closure B := fun b hb =>
    (AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.differential_mem_closure_of_uniformizer B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid com_109 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem coordinate_algebraic_of_zero_locus {n : ℕ} {com_109 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : total_degree_aeval_le_sq com_109 x = 0) (i : Fin n) :
    IsAlgebraic com_109 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent com_109 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental com_109 (x i) from hi)
  have h2 := card_independent_le_degree h1
  simp [h] at h2

theorem algebraic_over_adjoin_of_polynomial_relation {n : ℕ} {com_109 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ com_109) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : complex_polynomial_relation N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin com_109 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extensions_finite_prime_bound N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin Alg_100 {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin com_109 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin Alg_100 {x a} →+* IntermediateField.adjoin com_109 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact is_algebraic_of_subalgebra_inclusion φ (fun _ => rfl) h1

theorem exists_independent_subset_of_coordinates {n : ℕ} (com_109 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin com_109 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent com_109 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin com_109 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = total_degree_aeval_le_sq com_109 x := by
  classical
  obtain ⟨I', h_arg_4267, h_loc_10961, h_arg_1748⟩ := differentiable_map_condition_3.finite_place_chordal_distance_properties.exists_transcendence_subfamily com_109 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have h_loc_14695 : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have h_loc_11151 : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := h_loc_10961.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [h_loc_14695]
    refine algebraic_over_adjoin_1 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h_arg_1748 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, h_arg_4267]
    apply le_antisymm
    · exact analytic_valuation_criterion.FieldPolynomialRelations.degree_le_of_adjoin _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin com_109 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact analytic_valuation_criterion.FieldPolynomialRelations.degree_le_of_adjoin _ _ fun i => by rw [← h_loc_11151]; exact h i

theorem exists_polynomial_relation_representatives {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complex_polynomial_relation N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, complex_polynomial_relation N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complex_polynomial_relation N (ξ i) (ξ a))
  have h_loc_10578 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, h_arg_10381⟩ := Finset.exists_max_image U Finset.card ⟨∅, h_loc_10578⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨h_loc_4021, h_arg_14231⟩ := hSU
  refine ⟨S, ?_, h_arg_14231, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi h_loc_702
    have := h_loc_4021 hi
    simp at this
    exact this h_loc_702
  · intro i h_loc_702 hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using h_loc_702) h_loc_4021, ?_⟩
      intro u hu v wed_100 huv N hN
      rw [Finset.mem_insert] at hu wed_100
      rcases hu with rfl | hu <;> rcases wed_100 with rfl | wed_100
      · exact huv rfl
      · exact hno v wed_100 N (EllipticFunctionArithmetic.J.polynomial_matrix_holds N _ _ hN)
      · exact hno u hu N hN
      · exact h_arg_14231 u hu v wed_100 huv N hN
    have := h_arg_10381 _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem mem_zero_locus_of_eval_kernel {n : ℕ} (com_109 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ complex_zero_locus_of_ideal (Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem polynomial_criterion_of_theta_compatibility (hB : measure_continuity_condition_5) (matrix_field_condition : tripotent_analytic_subfield_condition) (h_arg_12860 : even_theta_relations_compatibility) : nat_function_growth_condition_3 := by
  intro n δ p q hδ h_loc_11894 h_loc_20420
  classical
  obtain ⟨hq, hpq, stable_subspace_of_commuting_span⟩ := h_loc_20420
  obtain ⟨integral_and_residue_independent, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, h_arg_3166⟩ := exists_bounded_generators_up_to_radical h_loc_11894
  let algebraic_relation_of_cofinite_specializations : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ complex_zero_locus_of_ideal q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ complex_zero_locus_of_ideal q, y i = c) → ∀ y ∈ complex_zero_locus_of_ideal q, y i = algebraic_relation_of_cofinite_specializations i := by
    intro i h y hy
    simp only [algebraic_relation_of_cofinite_specializations, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨com_109, h_arg_5970, h_arg_9017, h_arg_3058⟩ := exists_countable_subfield_containing_finset
    (integral_and_residue_independent.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image algebraic_relation_of_cofinite_specializations)
  have hQb : algebraicClosure ℚ ℂ ≤ com_109 := algebraic_closure_le_factor_field h_arg_9017
  have h_mem_2375 : ∀ g ∈ integral_and_residue_independent, g ∈ Set.range (MvPolynomial.map (algebraMap com_109 ℂ)) := fun g hg =>
    mem_map_range_of_coeff_mem fun c hc => h_arg_3058 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := AnalyticFieldExtensions_1.Z.AnalyticExtensions.cone_condition_of_prime_windows AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion_1
    AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion com_109 h_arg_5970 q hq integral_and_residue_independent hgs h_mem_2375
  have h_loc_6467 : Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨symmetric_shear_conjugation, rfl⟩ := h_mem_2375 g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_loc_24743 : polynomial_ideal_complexity q = total_degree_aeval_le_sq com_109 x := by
    have h := (hB n com_109 h_arg_9017 x).2
    rwa [h_loc_6467] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic com_109 (x i)
  have h_iff_56 : ∀ i, i ∈ J ↔ IsAlgebraic com_109 (x i) := fun i => by simp [J]
  have coefficient_linear_map_3 : ∀ i, i ∈ J → ∃ c : com_109, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, h_arg_9017 _ ((h_iff_56 i).mp hi)⟩, rfl⟩
  have h_mem_999 : ∀ i ∈ J, ∀ y ∈ complex_zero_locus_of_ideal q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := coefficient_linear_map_3 i hi
    have h1 : MvPolynomial.map (algebraMap com_109 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have h_exists_25 : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ complex_zero_locus_of_ideal q, y i = c := by
    intro i hi h
    apply hi
    rw [h_iff_56, hcst i h x hxq]
    have h2 : algebraic_relation_of_cofinite_specializations i ∈ com_109 := h_arg_3058 _ (by simp)
    exact isAlgebraic_algebraMap (R := com_109) (A := ℂ) ⟨algebraic_relation_of_cofinite_specializations i, h2⟩
  have h_loc_7145 : {r : ℕ | complex_locus_condition_1 (complex_zero_locus_of_ideal q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.complex_polynomial_relation_refl _⟩⟩
  obtain ⟨T1, h_loc_1756, pol_110⟩ := Nat.sInf_mem h_loc_7145
  have h_exists_3 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, complex_polynomial_relation N (x i) (x a) := by
    intro i hi
    rcases pol_110 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (h_exists_25 i hi)
    · exact ⟨a, ha, N, EllipticFunctionArithmetic.J.polynomial_matrix_holds N _ _ (hN x hxq)⟩
  have h_loc_10201 : ∀ i, IsAlgebraic (IntermediateField.adjoin com_109 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((h_iff_56 i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := h_exists_3 i hi
      exact algebraic_over_adjoin_of_polynomial_relation hQb ha (EllipticFunctionArithmetic.J.polynomial_matrix_holds N _ _ hN)
  obtain ⟨I, h_le_1328, h_loc_5625, h_arg_6237, h_loc_8007⟩ := exists_independent_subset_of_coordinates com_109 x T1 h_loc_10201
  by_cases has_matrix_derivative_at_ratio : polynomial_ideal_complexity q = 0
  · have szp_100 : ∀ i, i ∈ J := fun i => (h_iff_56 i).mpr (coordinate_algebraic_of_zero_locus (h_loc_24743 ▸ has_matrix_derivative_at_ratio) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [has_matrix_derivative_at_ratio] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := coefficient_linear_map_3 i (szp_100 i)
      have h1 : MvPolynomial.map (algebraMap com_109 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap com_109 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [total_degree_map_complex]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [vars_map_injective]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) com_109).vars ∪ (C c : MvPolynomial (Fin n) com_109).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, eva_108⟩ -
      exact absurd ((h_mem_999 i (szp_100 i) mixed_anticommutator_eq_scaled_delta hy1).trans (h_mem_999 i (szp_100 i) y2 hy2).symm) eva_108
  have h_loc_5459 : I.Nonempty := by
    rw [← Finset.card_pos, h_loc_8007, ← h_loc_24743]
    exact Nat.pos_of_ne_zero has_matrix_derivative_at_ratio
  have hpos : AlgebraicCoordinateData com_109 x J T1 I :=
    { lie_102 := h_arg_5970, rational_matrix_bound_of_similitude := hQb, mem := h_iff_56, sub := h_le_1328, ne := h_loc_5459, ind := h_loc_5625, alg := h_arg_6237, exists_scalar_transform_of_homogeneous := h_exists_3 }
  obtain ⟨ξ, hD, h_loc_9611, nonvanishing_on_closed_ball_of_frequently⟩ := matrix_field_condition n δ com_109 com_109 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, h_loc_7783⟩ := hB n com_109 h_arg_9017 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap com_109 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) com_109 →ₐ[com_109] ℂ)) with h_loc_22225
  have h_mem_1218 : ξ ∈ complex_zero_locus_of_ideal Q := mem_zero_locus_of_eval_kernel com_109 ξ
  have h_loc_5735 : ∀ F : MvPolynomial (Fin n) com_109, aeval ξ F = 0 → MvPolynomial.map (algebraMap com_109 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [h_loc_22225, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine h_arg_3166.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have h_loc_1268 : b ∈ Set.range (MvPolynomial.map (algebraMap com_109 ℂ)) := mem_map_range_of_coeff_mem fun c hc => h_arg_3058 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨exi_122, rfl⟩ := h_loc_1268
    apply h_loc_5735
    refine hD.2.1 exi_122 ?_ ?_
    · rw [← total_degree_map_complex]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_loc_6030 : ∀ F : MvPolynomial (Fin n) Alg_100, aeval ξ F = 0 → MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ Q := by
    intro F hF
    have h1 := h_loc_5735 (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* com_109) F)
      (by rw [AnalyticFieldExtensions_1.Z.AnalyticExtensions.aeval_map_inclusion hQb]; exact hF)
    rwa [AnalyticFieldExtensions_1.Z.AnalyticExtensions.map_inclusion_eq_map] at h1
  have h_mem_547 : ∀ i ∈ J, ∀ y ∈ complex_zero_locus_of_ideal Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := coefficient_linear_map_3 i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) com_109) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (h_loc_5735 _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, h_loc_4021, h_arg_14231, h_arg_10381⟩ := exists_polynomial_relation_representatives ξ J
  have h_loc_20749 : complex_locus_condition_1 (complex_zero_locus_of_ideal Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => h_mem_547 i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.complex_polynomial_relation_refl _⟩
      · obtain ⟨s, hs, N, hN⟩ := h_arg_10381 i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => AnalyticFieldExtensions_1.Z.AnalyticExtensions.polynomial_relation_in_ideal Q ξ h_loc_6030 N s i hN y hy⟩
  have h_loc_19099 := nonvanishing_on_closed_ball_of_frequently S h_loc_4021 h_arg_14231
  have hgd : polynomial_ideal_invariant Q ≤ polynomial_ideal_invariant q := by
    have h1 : sInf {r : ℕ | complex_locus_condition_1 (complex_zero_locus_of_ideal Q) r} ≤ S.card := Nat.sInf_le h_loc_20749
    unfold polynomial_ideal_invariant
    rw [h_loc_7783, h_loc_24743, ← h_loc_8007]
    omega
  have h_loc_23490 : Q = q := by
    by_contra eva_108
    have h1 := stable_subspace_of_commuting_span Q hQp hpQ (lt_of_le_of_ne hQq eva_108)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have h_loc_1230 : polynomial_ideal_complexity q = total_degree_aeval_le_sq com_109 ξ := h_loc_23490 ▸ h_loc_7783
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with h_inj_21 | ⟨G, hne_106, h_le_8386, h_arg_5979, h_loc_3456⟩
    · have h1 := card_independent_le_degree h_inj_21
      omega
    · refine ⟨MvPolynomial.map (algebraMap com_109 ℂ) G, h_loc_23490 ▸ h_loc_5735 G h_loc_3456, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => hne_106 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap com_109 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [total_degree_map_complex]
        exact h_le_8386
      · rw [vars_map_injective]
        intro i hi
        exact h_arg_5979 i hi
  · rintro i k N ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, eva_108⟩ hN
    have h_loc_702 : i ∉ J := fun hi => eva_108 ((h_mem_999 i hi mixed_anticommutator_eq_scaled_delta hy1).trans (h_mem_999 i hi y2 hy2).symm)
    have h_mem_584 : ξ ∈ complex_zero_locus_of_ideal q := h_loc_23490 ▸ h_mem_1218
    exact h_loc_9611 i k N h_loc_702 (hN ξ h_mem_584)

end

end AnalyticFieldExtensions_2.C
