import Mathlib
import P.EventuallyDistanceBoundOfRationality_M94563
import P.ControlledDifferential_M32206
import P.ContDiffAtSmulFderivApply_M08250
import P.ComplexMatrixReductionConsequences_M56821

set_option autoImplicit false

namespace PolynomialMatrix_4.analytic_function_continuity_condition

open ContinuousDifferentiability_1.K ContinuousDifferentiability_1.K.ContinuousDerivative_3 ContinuousDifferentiability_1.K.ContinuousDifferential_2 ContinuousDifferentiability_1.K.DifferentialContinuity_1 ContinuousDifferentiability_1.K.DifferentiableMaps_1 ContinuousDifferentiability_1.K.ContinuousDifferentials Set Module Function
open LinearApproximation (Mie_100 W pull deriv_eval_eq_sum_linear_coeff_mul_deriv WeightedIrreducibilityBounds lie_word_list_condition ProjectiveKobayashiChain)

variable {I κ : Type} {n d : ℕ} {L : List (Mie_100 I)}

theorem mem_pull_family_iff {e : Fin n × I ↪ κ} {f : Mie_100 κ} : f ∈ eventually_distance_bound_of_rationality e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [eventually_distance_bound_of_rationality]

theorem lie_word_bound_reindex (e : Fin n × I ↪ κ) (i : Fin n) {f : Mie_100 I} (h : f ∈ W L ^ d) :
    GeneratedDegreeBound (lie_word_valuation_family (eventually_distance_bound_of_rationality e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  generated_degree_bound_comp (C := lie_word_valuation_family L) (D := lie_word_valuation_family (eventually_distance_bound_of_rationality e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (mem_pull_family_iff.2 ⟨i, _, u, rfl⟩)]) (generated_degree_bound_of_mem_pow d f h)

theorem mem_span_pow_mono {L' : List (Mie_100 I)} (h : ∀ u ∈ L, u ∈ L') {f : Mie_100 I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  lie_word_mem_pow_1 (prime_mul_degree_le_finrank (C := lie_word_valuation_family L) (C' := lie_word_valuation_family L') subset_rfl (union_subset_union_right _ h) (generated_degree_bound_of_mem_pow d f hf))

theorem lie_constraints_iff_differential_order {f : polynomial_index_type_3 I} : satisfies_lie_constraints L d f ↔ differential_order_condition_1 (lie_word_valuation_family L) d f :=
  ⟨fun h => (complex_degree_bound_iff d f).2 ⟨generated_degree_bound_of_mem_pow d _ h.1, generated_degree_bound_of_mem_pow d _ h.2⟩,
    fun h => ((complex_degree_bound_iff d f).1 h).imp lie_word_mem_pow_1 lie_word_mem_pow_1⟩

theorem polynomial_bound_reindex_1 (e : Fin n × I ↪ κ) (i : Fin n) {f : polynomial_index_type_3 I} (h : satisfies_lie_constraints L d f) :
    differential_order_condition_1 (lie_word_valuation_family (eventually_distance_bound_of_rationality e L)) d fun x => f (x ∘ fun j => e (i, j)) := (complex_degree_bound_iff d _).2 ⟨lie_word_bound_reindex e i h.1, lie_word_bound_reindex e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem linear_form_generated_degree_le_one (L : List (Mie_100 κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : GeneratedDegreeBound (lie_word_valuation_family L) 1 l :=
  differential_order_of_coordinates (C := lie_word_valuation_family L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem smooth_lie_word_family {L : List (Mie_100 κ)} (h : ∀ f ∈ L, WeightedIrreducibilityBounds f) : Smooth_1 (lie_word_valuation_family L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem bounds_preserved_by_family_extension (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, WeightedIrreducibilityBounds f) : ∀ f ∈ eventually_distance_bound_of_rationality e L, WeightedIrreducibilityBounds f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := mem_pull_family_iff.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem has_fderiv_at_pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem continuous_linear_map_eq_coordinate_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem lie_word_list_condition_transport (e : Fin n × I ↪ κ) (h : lie_word_list_condition d L) : lie_word_list_condition d (eventually_distance_bound_of_rationality e L) := fun f hf =>
  ⟨bounds_preserved_by_family_extension e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := mem_pull_family_iff.1 hf
    exact lie_word_mem_pow_1 (.congr (fun x _ => (has_fderiv_at_pull ((h g hg).1 1) _ x _).trans (continuous_linear_map_eq_coordinate_sum _ _))
      (generated_degree_finset_sum Finset.univ fun k => generated_degree_const_mul (lie_word_bound_reindex e i ((h g hg).2 k)) _))⟩

theorem controlled_identity_frame (h : lie_word_list_condition d L) (h2 : 2 ≤ d) : ControlledMovingFrame (lie_word_valuation_family L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨smooth_lie_word_family fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => continuous_linear_map_eq_coordinate_sum _ e) (generated_degree_finset_sum Finset.univ fun k => generated_degree_const_mul (generated_degree_bound_of_mem_pow d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (controlled_identity_frame_1 (Y := I → ℝ) h2).homogeneous_dehomogenization_bound
    obtain ⟨f, u, v⟩ := exists_pullback_generated_degree_bound (C := lie_word_valuation_family L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, linear_form_generated_degree_le_one L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem equivariant_domain_map_iff_injective_fderiv {L : List (Mie_100 κ)} (hL : Smooth_1 (lie_word_valuation_family L)) {H : κ → Mie_100 κ} (h : ∀ i, GeneratedDegreeBound (lie_word_valuation_family L) d (H i)) (p : κ → ℝ) :
    LinearApproximation.EquivariantDomainMap H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => differentiable_at_of_generated hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem refinement_max_limit {c b S : ℕ} (h : lie_word_bound_condition L c b) (hL : ∀ f ∈ L, WeightedIrreducibilityBounds f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    differential_valuation_family_bound (lie_word_valuation_family (eventually_distance_bound_of_rationality e L)) fun M => LinearApproximation.exists_ring_maps_with_nilpotent_images c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have cont_diff_at_smul_fderiv_apply := smooth_lie_word_family (bounds_preserved_by_family_extension (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine differentiable_change_of_variables φ 1 M _ cont_diff_at_smul_fderiv_apply (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z int_109 => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := mem_pull_family_iff.1 u
      exact ⟨_, .gen (Or.inr (mem_pull_family_iff.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, linear_form_generated_degree_le_one _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (int_109 z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => lie_word_mem_pow_1 ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(int_109 p hp).2.1, map_zero]; rfl, (equivariant_domain_map_iff_injective_fderiv cont_diff_at_smul_fderiv_apply pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (int_109 p hp).2.2.1

theorem norm_word_sum_le {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : LinearApproximation.exists_ring_maps_with_nilpotent_images a x ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images b y := (LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 a b x y).2.1 h h'
theorem refinement_add (a b x : ℕ) : LinearApproximation.exists_ring_maps_with_nilpotent_images a (LinearApproximation.exists_ring_maps_with_nilpotent_images b x) = LinearApproximation.exists_ring_maps_with_nilpotent_images (a + b) x := (LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 a b x x).1
theorem transpose_mul_form_eq_form_mul {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 0 0 x x).2.2 h

theorem finite_list_condition_holds : polynomial_method_hypothesis_2 := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := transpose_mul_form_eq_form_mul (hb.trans h1)
  have c : ∀ T : List (Fin n), ProjectiveKobayashiChain b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((LinearApproximation.A.number_field_valuation_condition_holds_10.1 κ _ b 0).2.2.2.2.2.2.1
        (((LinearApproximation.A.number_field_valuation_condition_holds_10.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (eventually_distance_bound_of_rationality e L).length ≤ S * S := by simpa [eventually_distance_bound_of_rationality] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (LinearApproximation.local_derivation_condition.independence_bounds_of_model_lifting_jump.1 κ (2 ^ S) (eventually_distance_bound_of_rationality e L) H P ⟨by omega, by omega, ((LinearApproximation.A.number_field_valuation_condition_holds_10.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => mem_pow_of_le _ (by omega) (hH i)) hP).trans_eq (refinement_add 3 1 S)

theorem polynomial_method : polynomial_method_condition := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ eventually_distance_bound_of_rationality e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [mem_pull_family_iff]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (lie_word_list_condition_transport e hL f ((he f).1 hf)).imp_right fun u j =>
    mem_pow_of_le _ h1 (mem_span_pow_mono (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => mem_span_pow_mono (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, mem_pull_family_iff]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem coordinate_transform_comp_linear (l : ℂ →L[ℝ] ℝ) {f : polynomial_index_type_3 I} (h : admissible_polynomial_index f) (j : I) : deriv_eval_eq_sum_linear_coeff_mul_deriv j (fun x => l (f x)) = fun x => l (coordinate_polynomial_transform j f x) :=
  funext fun x => by
    rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem mv_polynomial_condition_holds_2 : mv_polynomial_condition_4 := by
  intro I _ _ L D D' f f'
  have algebraic_relation_of_cofinite_specializations : ∀ (d : ℕ) (z : ℂ), satisfies_lie_constraints L d fun _ => z := fun d z => lie_constraints_iff_differential_order.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, satisfies_lie_constraints L d g → d ≤ d' → satisfies_lie_constraints L d' g := fun h u => h.imp (mem_pow_of_le L u) (mem_pow_of_le L u)
  have add : ∀ {d g g'}, satisfies_lie_constraints L d g → satisfies_lie_constraints L d g' → satisfies_lie_constraints L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, satisfies_lie_constraints L d g → satisfies_lie_constraints L d' g' → satisfies_lie_constraints L (d + d') (g * g') := fun h u =>
    lie_constraints_iff_differential_order.2 ((coordinate_field_property _ _).2.2.2.2.2.2 _ _ _ _ (lie_constraints_iff_differential_order.1 h) (lie_constraints_iff_differential_order.1 u))
  refine ⟨algebraic_relation_of_cofinite_specializations D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (mem_span_pow_mono u) (mem_span_pow_mono u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((LinearApproximation.A.number_field_valuation_condition_holds_10.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : admissible_polynomial_index f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨coordinate_transform_comp_linear Complex.reCLM s j ▸ (a _ h.1).2 j, coordinate_transform_comp_linear Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ a k, satisfies_lie_constraints L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact algebraic_relation_of_cofinite_specializations _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), satisfies_lie_constraints L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact algebraic_relation_of_cofinite_specializations _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (exists_uniform_valuation_bound_of_is_algebraic a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (algebraic_relation_of_cofinite_specializations _ 0) fun m hm => mono (mul (algebraic_relation_of_cofinite_specializations 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (Mie_100 I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨lie_word_mem_pow_1 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    lie_word_mem_pow_1 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => mem_span_pow_mono sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (coordinate_transform_comp_linear Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (coordinate_transform_comp_linear Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end PolynomialMatrix_4.analytic_function_continuity_condition
