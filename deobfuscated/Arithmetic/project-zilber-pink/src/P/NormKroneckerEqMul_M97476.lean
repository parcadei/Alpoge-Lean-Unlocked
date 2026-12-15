import Mathlib
import P.ValueDirectSumGeLogCard_M06560
import P.ExistsBoundedStabilizerLift_M83854
import P.ExistsExtremaOfBoundedZpow_M54936

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open EllipticFunctionArithmetic MvPolynomial Finset

noncomputable section

namespace R

theorem level_le_of_not_cm {N N' : ℕ} {x y : ℂ} (h : complex_polynomial_relation N x y) (h' : complex_polynomial_relation N' x y) (c : ¬ IsCM_1 x) : N ≤ N' := by
  have hN := EllipticFunctionArithmetic.J.ModularLinearIndependence.pos_of_complex_polynomial_relation h
  obtain ⟨τ, τ', e, rfl, rfl⟩ := h
  obtain ⟨g, -, d, p, m⟩ := EllipticFunctionArithmetic.J.residue_linear_independence_criterion N' τ τ' τ.im_pos τ'.im_pos (by simpa [EllipticFunctionArithmetic.complex_differential_factor] using h')
  rw [e] at m
  have a : g 1 0 = 0 := by_contra fun a => c ⟨τ, N * g 1 0, N * g 1 1 - g 0 0, -g 0 1,
    mul_ne_zero (by exact_mod_cast hN.ne') a, by push_cast; linear_combination -m, rfl⟩
  rw [a, Int.cast_zero] at m
  have b : g 0 0 = N * g 1 1 := by_contra fun b => c ⟨τ, g 0 0 - N * g 1 1, g 0 1, 0, sub_ne_zero.2 b,
    by push_cast; linear_combination (τ : ℂ) * m, rfl⟩
  rw [Matrix.det_fin_two, a, b] at d p
  have : 0 < g 1 1 * g 1 1 := mul_self_pos.2 fun z => by simp [z] at p
  zify
  nlinarith

theorem algebraic_of_polynomial_relation_1 {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {N : ℕ} {x y : ℂ} (h : complex_polynomial_relation N x y)
    (a : IsAlgebraic L x) : IsAlgebraic L y :=
  (AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.is_algebraic_paired_locus _ (algebraicClosure L ℂ) (fun _ hz =>
    (Subfield.closure_le (t := (algebraicClosure L ℂ).toSubfield)).2 (Set.union_subset (by
      rintro _ ⟨c, rfl⟩
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).tower_top L))
      (Set.singleton_subset_iff.2 (mem_algebraicClosure_iff.2 a))) hz) (AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extensions_finite_prime_bound N x y h)).restrictScalars L

theorem exists_alg_closed_constants {k : Type} [Field k] [Algebra k ℂ] (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), (∀ z, z ∈ C ↔ D z = 0) ∧ ⇑D' = ⇑D ∧
      (∀ z : ℂ, IsAlgebraic C z → z ∈ C) ∧ IsAlgClosed C := by
  let S : Subfield ℂ :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      add_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      one_mem' := D.map_one_eq_zero
      zero_mem' := D.map_zero
      neg_mem' := fun {a} (x : D a = 0) => show D _ = 0 by simp [x]
      inv_mem' := fun a (x : D a = 0) => show D _ = 0 by simp [D.leibniz_inv, x] }
  obtain ⟨C, hC⟩ : ∃ C : IntermediateField ℚ ℂ, ∀ z, z ∈ C ↔ D z = 0 :=
    ⟨S.toIntermediateField fun q => SubfieldClass.ratCast_mem S q, fun _ => Iff.rfl⟩
  let D' : Derivation C ℂ ℂ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by simp [(hC _).1 c.2]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have cl : ∀ z : ℂ, IsAlgebraic C z → z ∈ C := fun z h => by
    have := D'.comp_aeval_eq z (minpoly C z)
    rw [minpoly.aeval, map_zero] at this
    exact (hC z).2 ((smul_eq_zero.1 this.symm).resolve_left
      ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C z)))
  refine ⟨C, D', hC, rfl, cl, .of_exists_root _ fun p _ i => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p i.degree_pos.ne'
  refine ⟨⟨z, cl z ⟨p, i.ne_zero, hz⟩⟩, (map_eq_zero (algebraMap C ℂ)).1 ?_⟩
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans hz

theorem eval_map_field_inclusion {K L : IntermediateField ℚ ℂ} (h : K ≤ L) {σ : Type} (y : σ → ℂ) (G : MvPolynomial σ K) :
    aeval y (map (IntermediateField.inclusion h).toRingHom G) = aeval y G := by
  rw [aeval_def, eval₂_map]
  rfl

theorem exists_countable_algebraic_closure (K : IntermediateField ℚ ℂ) [Countable K] : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧
    algebraicClosure ℚ ℂ ≤ k ∧ (∀ z : ℂ, z ∈ k ↔ IsAlgebraic K z) ∧ ∀ z : ℂ, IsAlgebraic k z → IsAlgebraic K z :=
  ⟨(algebraicClosure K ℂ).restrictScalars ℚ, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl)),
    fun z h => (algebraicClosure K ℂ).algebraMap_mem ⟨z, h⟩,
    fun _ h => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).tower_top K), fun _ => mem_algebraicClosure_iff,
    fun z (h : IsAlgebraic (algebraicClosure K ℂ) z) => h.restrictScalars K⟩

theorem not_independent_of_single_generator {C : Type} [Field C] [Algebra C ℂ] {t : Fin 2 → ℂ} (w : ℂ) (h : ∀ i, t i ∈ differential_continuity_condition_7.indexed_substitution_condition.field_generated_by_set C {w}) :
    ¬ AlgebraicIndependent C t := fun a => by
  simpa using (differential_continuity_condition_7.indexed_substitution_condition.card_independent_le_degree_bound t id a).trans (differential_continuity_condition_7.indexed_substitution_condition.degree_le_card_generators t (fun _ : Unit => w) (by simpa using h))

theorem norm_kronecker_eq_mul (rat : theta_valuation_condition) (log : polynomial_relation_condition_18) (phi : even_theta_relations_compatibility) (K : IntermediateField ℚ ℂ) [Countable K] {x : Fin 2 → ℂ}
    (tr : Transcendental K (x 0)) {N : ℕ} (h : complex_polynomial_relation N (x 0) (x 1)) {G : MvPolynomial (Fin 2) K} (period_function_space : G ≠ 0)
    (z : aeval x G = 0) : N ≤ G.totalDegree := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, connected_invariant_open_comparison, scaled_product_le_scaled_sq⟩ := exists_countable_algebraic_closure K
  have inu_100 : ∀ i, ∃ N, complex_polynomial_relation N (x i) (x 0) := Fin.forall_fin_two.2
    ⟨⟨1, AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.complex_polynomial_relation_refl _⟩, N, EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ h⟩
  obtain ⟨D, t, P, Q, R, w, a, g, e, hD⟩ := log 2 k x ∅ {0} {0} ⟨shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
    fun i => iff_of_false (notMem_empty i) fun b => (inu_100 i).elim fun _ c => tr (algebraic_of_polynomial_relation_1 c (scaled_product_le_scaled_sq _ b)), subset_rfl,
    singleton_nonempty _, algebraicIndependent_unique_type_iff.2 (mt (scaled_product_le_scaled_sq _) tr),
    fun i => (inu_100 i).elim fun _ c => algebraic_of_polynomial_relation_1 (EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ c)
      (isAlgebraic_algebraMap (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem x (by simp))⟩ :
        IntermediateField.adjoin k (x '' (({0} : Finset (Fin 2)) : Set (Fin 2))))),
    fun i _ => ⟨0, mem_singleton_self _, inu_100 i⟩⟩
  obtain ⟨C, D', c1, c2, -⟩ := exists_alg_closed_constants D
  have weighted_coefficient_identity_1 : k ≤ C := fun u hu => (c1 u).2 (D.map_algebraMap ⟨u, hu⟩)
  obtain ⟨H, H1, H0⟩ : ∃ H : MvPolynomial (Fin 2) C, aeval t H = 0 ∧ H ≠ 0 := by
    have := mt algebraicIndependent_iff.2 (not_independent_of_single_generator (C := C) (t := t) (w none) fun i => by
      obtain ⟨-, -, b, c⟩ := hD i
      obtain ⟨c, d, f⟩ := c (notMem_empty i)
      rw [show a i = none from Option.eq_none_iff_forall_ne_some.2 fun b u => by simpa using c b u] at d f
      have u : ∀ e, g i e ∈ differential_continuity_condition_7.indexed_substitution_condition.field_generated_by_set C {w none} := fun e => IntermediateField.algebraMap_mem _ (⟨g i e, (c1 _).2 (b e)⟩ : C)
      have v : w none ∈ differential_continuity_condition_7.indexed_substitution_condition.field_generated_by_set C {w none} := differential_continuity_condition_7.indexed_substitution_condition.subset_field_generated_by_set _ rfl
      exact differential_continuity_condition_7.indexed_substitution_condition.mem_of_mul_eq_of_ne_zero (add_mem (mul_mem (u 0) v) (u 1)) (add_mem (mul_mem (u 2) v) (u 3)) d f)
    push Not at this
    exact this
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := rat C D' t P Q R H (map (IntermediateField.inclusion (mul_106.trans weighted_coefficient_identity_1)).toRingHom G)
    (fun i => c2 ▸ ⟨mt (hD i).2.1.1 (notMem_empty i), (hD i).1⟩) H0
    ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 period_function_space) H1
    ((eval_map_field_inclusion _ _ G).trans ((eval_map_field_inclusion mul_106 _ G).symm.trans ((e _).2 ((eval_map_field_inclusion mul_106 _ G).trans z))))
  obtain ⟨Φ, -, f⟩ := phi N' (EllipticFunctionArithmetic.J.ModularLinearIndependence.pos_of_complex_polynomial_relation power_growth_estimate_of_le_pow)
  have v : ∀ y : Fin 2 → ℂ, aeval y (map (algebraMap ℚ k) Φ) = 0 ↔ complex_polynomial_relation N' (y 0) (y 1) := fun y => by
    rw [aeval_map_algebraMap, ← f, show ![y 0, y 1] = y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact (level_le_of_not_cm h ((v x).1 ((e _).1 ((v _).2 power_growth_estimate_of_le_pow))) fun c => tr ((connected_invariant_open_comparison _).1 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection (AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.cm_mem_algebraic_closure c)))).trans
    (n1.trans (Finset.sup_mono (support_map_subset _ _)))

theorem coordinate_relation_of_dependence (rat : theta_valuation_condition) (log : polynomial_relation_condition_18) (phi : even_theta_relations_compatibility) (K : IntermediateField ℚ ℂ) [Countable K] {ι : Type} {δ : ℕ} {ξ : ι → ℂ}
    (h1 : 1 ≤ δ) (c : ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ CanonicalAnticommutationRelations K δ ξ S) {i a : ι}
    (tr : Transcendental K (ξ i)) {N : ℕ} (h : complex_polynomial_relation N (ξ i) (ξ a)) : N ≤ δ := by
  classical
  obtain rfl | ne := eq_or_ne i a
  · exact (level_le_of_not_cm h (AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.complex_polynomial_relation_refl _) fun c => tr
      ((mem_algebraicClosure_iff.1 (AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.cm_mem_algebraic_closure c)).tower_top K)).trans h1
  have hf : Function.Injective ![i, a] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ne, ne.symm]
  have v : ξ i ∈ differential_continuity_condition_7.indexed_substitution_condition.field_generated_by_set K {ξ i} := differential_continuity_condition_7.indexed_substitution_condition.subset_field_generated_by_set _ rfl
  obtain ⟨G, g1, g2, -, lift_compatibility_of_intertwining⟩ := (anticommutation_image_iff hf).1 ((c (univ.image ![i, a])).resolve_left fun b =>
    not_independent_of_single_generator (t := ξ ∘ ![i, a]) (ξ i) (Fin.forall_fin_two.2 ⟨v, differential_continuity_condition_7.indexed_substitution_condition.mem_generated_field_iff_algebraic.2 (algebraic_of_polynomial_relation_1 h (differential_continuity_condition_7.indexed_substitution_condition.mem_generated_field_iff_algebraic.1 v))⟩)
      (b.comp (fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩) fun _ _ e => hf (congrArg (·.1) e)))
  exact (norm_kronecker_eq_mul rat log phi K (x := ξ ∘ ![i, a]) tr h g1 lift_compatibility_of_intertwining).trans g2

end R

end

end AnalyticFieldExtensions_2
