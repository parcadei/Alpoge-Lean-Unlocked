import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ExistsResidueSpecialization_M40362

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.AlgebraicSubextensions
open IntermediateField GT Set
open DynamicalSetting_1 (base_field)
section
variable {q k F K K' L L' : Type} [Field q] [Field k] [Field F] [Field K] [Field K'] [Field L] [Field L']

theorem adjugate_entry_mem [Algebra F L] (α : L →+* L') (E : Subfield L') {S : Set L} (hF : ∀ c, α (algebraMap F L c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : L} (h : a ∈ adjoin F S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin F S ≤ (E.comap α).toIntermediateField hF) h
theorem algebraic_image_of_adjoin [Algebra F L] [Algebra K L'] (α : L →+* L') {S : Set L} (hF : ∀ c, IsAlgebraic K (α (algebraMap F L c))) (hS : ∀ a ∈ S, IsAlgebraic K (α a)) {a : L}
    (h : a ∈ adjoin F S) : IsAlgebraic K (α a) :=
  mem_algebraicClosure_iff.1 (adjugate_entry_mem α (algebraicClosure K L').toSubfield (fun c => mem_algebraicClosure_iff.2 (hF c)) (fun a m => mem_algebraicClosure_iff.2 (hS a m)) h)
theorem is_algebraic_map_of_algebraic_constants [Algebra K L] [Algebra K' L'] (α : L →+* L') (hK : ∀ c, IsAlgebraic K' (α (algebraMap K L c))) {a : L} (h : IsAlgebraic K a) : IsAlgebraic K' (α a) :=
  let φ : K →+* algebraicClosure K' L' := (α.comp (algebraMap K L)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (hK c)
  (h.ringHom_of_comp_eq φ α φ.injective rfl).restrictScalars K'
theorem is_algebraic_of_mem_2 [Algebra F L] {E : IntermediateField F L} {a : L} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)
theorem polynomial_reduction_of_local_bounds [Algebra F L] (E : IntermediateField F L) (T : Set E) (h : E ≤ adjoin F (Subtype.val '' T)) : adjoin F T = ⊤ :=
  top_unique fun a _ => (mem_lift a).1 ((lift_adjoin F E T).ge (h a.2))
theorem factorial_mem_prime_of_log_norm_bound (f : K →+* L) (g : F →+* L) (h : ∀ a, f a ∈ g.range) : ∃ φ : K →+* F, ∀ a, g (φ a) = f a := by
  choose φ e using h
  have i := g.injective
  exact ⟨⟨⟨⟨φ, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
theorem adjoin_iunion_range_eq_top [Algebra k K] [Algebra k L] {I : Type} [Fintype I] {ι : I → K →ₐ[k] L} (p : DerivationEmbeddingFamily ι) : adjoin k (⋃ i, range (ι i)) = ⊤ :=
  top_unique (p.1.ge.trans (iSup_le fun i _ m => subset_adjoin _ _ (mem_iUnion.2 ⟨i, m⟩)))

theorem independence_of_conjugate_generators [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (definable_formula_forall_of_reindex : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) (top : adjoin k (⋃ i, range (ι i)) = ⊤) : DerivationEmbeddingFamily ι := by
  have tb : IsTranscendenceBasis k fun p : I × κ => ι p.1 (y p.2) := definable_formula_forall_of_reindex.isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.uniform_matrix_estimate_of_arithmetic _ top fun x m => by
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
    have (c : adjoin k (range y)) : ι i c ∈ adjoin k (range fun p : I × κ => ι p.1 (y p.2)) := adjugate_entry_mem (ι i : K →+* L) (adjoin k (range fun p : I × κ => ι p.1 (y p.2))).toSubfield
      (fun c => ((ι i).commutes c).symm ▸ IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun l => subset_adjoin k _ ⟨(i, l), rfl⟩) c.2
    exact isAlgebraic_adjoin_iff.1 (is_algebraic_map_of_algebraic_constants (K := adjoin k (range y)) (ι i : K →+* L) (fun c => is_algebraic_of_mem_2 (this c)) (hy.isAlgebraic_field.isAlgebraic a)))
  refine ⟨top_unique (top.ge.trans (adjoin_le_iff.2 (iUnion_subset fun i => le_iSup (fun i => (ι i).fieldRange) i))), ?_⟩
  rw [← tb.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simp
theorem exists_extension_of_independent_images [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (definable_formula_forall_of_reindex : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (v : E →ₐ[k] L) (ι' : I → K →ₐ[k] E), DerivationEmbeddingFamily ι' ∧ ∀ i a, v (ι' i a) = ι i a := by
  let E := adjoin k (⋃ i, range (ι i))
  let ι' : I → K →ₐ[k] E := fun i => ⟨(ι i : K →+* L).codRestrict E fun a => subset_adjoin _ _ (mem_iUnion.2 ⟨i, a, rfl⟩), fun c => Subtype.ext ((ι i).commutes c)⟩
  exact ⟨E, inferInstance, inferInstance, E.val, ι', independence_of_conjugate_generators ι' hy (AlgebraicIndependent.of_comp E.val definable_formula_forall_of_reindex)
    (polynomial_reduction_of_local_bounds E _ (adjoin.mono _ _ _ (iUnion_subset fun i => range_subset_iff.2 fun a => ⟨ι' i a, mem_iUnion.2 ⟨i, a, rfl⟩, rfl⟩))), fun _ _ => rfl⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem exists_number_field_containing_algebraic (j : K →ₐ[k] L) (f : extension_valuation_condition k K) (h : adjoin F (range j) = ⊤) : extension_valuation_condition F L := by
  classical
  obtain ⟨S, hS⟩ := f
  refine ⟨S.image j, top_unique (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => adjugate_entry_mem (j : K →+* L) (adjoin F (S.image j : Set L)).toSubfield (fun c => ?_)
    (fun a m => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j m))) (hS.ge mem_top))))⟩
  exact ((j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)).symm ▸ IntermediateField.algebraMap_mem _ _
theorem independent_triple_of_algebraic_base [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) : IndependentTriple F j := ⟨h, by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  exact (((hz.1.map' j.toRingHom.injective).extendScalars F).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian j hz h)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg⟩
theorem transcendence_basis_comp_of_independent {σ : Type} [Finite σ] {j : K →ₐ[k] L} (h : IndependentTriple F j) {z : σ → K} (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (GeneratedSubfields.theta_congruence_of_odd_level j hz h.1 h.2).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian j hz h.1)
variable [CharZero k]
theorem det_valuation_bound_of_submatrix (sub : parabolic_automorphism_condition) (j : K →ₐ[k] L) (g : GeneralType_1 k K) (h : adjoin F (range j) = ⊤) : GeneralType_1 F L :=
  sub k F L K j g (exists_number_field_containing_algebraic j g.1 h) ⟨fun _ => is_algebraic_of_mem_2 (h.ge mem_top)⟩
theorem closed_of_homogeneous_reparametrization (sub : parabolic_automorphism_condition) (j : K →ₐ[k] L) (g : GeneralType_1 k K) : GeneralType_1 F (adjoin F (range j)) :=
  let j' : K →ₐ[k] adjoin F (range j) := ⟨(j : K →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j.commutes c)⟩
  det_valuation_bound_of_submatrix sub j' g (polynomial_reduction_of_local_bounds _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j' a, ⟨a, rfl⟩, rfl⟩)))

theorem geometric_reduction_of_algebraic_tower (down : mv_polynomial_elimination_condition) (exists_independent_descent : number_field_prime_condition_16) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (k₀ : Type) [Field k₀] [Algebra k k₀] [Algebra k₀ K] [IsScalarTower k k₀ K] [Algebra.IsAlgebraic k k₀]
    (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k₀ K) (f : extension_valuation_condition k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType_1 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType_1 k C ∧ W ≤ adjoin F (range fun a => j (c a)) := by
  obtain ⟨φ, hφ⟩ := factorial_mem_prime_of_log_norm_bound ((j : K →+* L).comp (algebraMap k₀ K)) (algebraMap F L) fun a => minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible ((((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K)).algHom j).tower_top F).isIntegral))
  let _ : Algebra k₀ F := φ.toAlgebra
  let _ : Algebra k₀ L := ((j : K →+* L).comp (algebraMap k₀ K)).toAlgebra
  have : IsScalarTower k₀ F L := .of_algebraMap_eq fun c => (hφ c).symm
  have : IsScalarTower k k₀ F := .of_algebraMap_eq fun c => (algebraMap F L).injective ((IsScalarTower.algebraMap_apply k F L c).symm.trans
    (((j.commutes c).symm.trans (congrArg j (IsScalarTower.algebraMap_apply k k₀ K c))).trans (hφ _).symm))
  have : Algebra.IsAlgebraic k₀ F := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k k₀
  let j' : K →ₐ[k₀] L := ⟨j, fun _ => rfl⟩
  obtain ⟨C, scaled_degree_difference_correction, le⟩ := exists_independent_descent k₀ F L K j' ‹_› (f.top k₀) exists_iterate_stable_prime_subset (independent_triple_of_algebraic_base j' h) W g
  obtain ⟨S, hS⟩ := scaled_degree_difference_correction.1
  let C₀ := adjoin k (S : Set C)
  refine ⟨C₀, inferInstance, inferInstance, (C.val.restrictScalars k).comp C₀.val, down k k₀ C C₀ C₀.val (fg_top_iff.2 (essFiniteType_iff.2 ⟨S, rfl⟩))
    (independent_triple_of_algebraic_base _ (top_unique (hS.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin k _ m⟩, rfl⟩)))) scaled_degree_difference_correction, le.trans (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨a, m, rfl⟩
  exact adjugate_entry_mem ((j : K →+* L).comp (algebraMap C K)) (adjoin F (range fun a => j (((C.val.restrictScalars k).comp C₀.val) a))).toSubfield
    (fun c => hφ c ▸ IntermediateField.algebraMap_mem _ (φ c)) (fun b n => subset_adjoin _ _ ⟨⟨b, subset_adjoin k _ n⟩, rfl⟩) (hS.ge mem_top : (⟨a, m⟩ : C) ∈ _)
theorem exists_field_descent (down : mv_polynomial_elimination_condition) (exists_independent_descent : number_field_prime_condition_16) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (f : extension_valuation_condition k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType_1 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType_1 k C ∧ W ≤ adjoin F (range fun a => j (c a)) :=
  geometric_reduction_of_algebraic_tower down exists_independent_descent (algebraicClosure k K) (fun a al => mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 (al.restrictScalars k)⟩, rfl⟩) f j h W g
end

variable (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (sub : parabolic_automorphism_condition) (down : mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : prime_arithmetic_condition) (pow : differential_span_height_comparison) (exists_independent_descent : number_field_prime_condition_16) (sum_range_mul_projector : valuation_relation_hypothesis) {q Ω R : Type} [Field q] [Field Ω] [Field R] [CharZero q] [Algebra q base_field] [Algebra.IsAlgebraic q base_field]
include exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence pow exists_independent_descent sum_range_mul_projector
theorem exists_valuation_adapted_coordinates [Algebra q Ω] [Algebra Ω R] (f : extension_valuation_condition q Ω) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (g : GeneralType_1 Ω R) : ∃ n > 0, ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), DerivationEmbeddingFamily ι ∧
    ∃ (C : Type) (_ : Field C) (_ : Algebra q C) (c : C →+* L), (∀ x, c (algebraMap q C x) = algebraMap Ω L (algebraMap q Ω x)) ∧ GeneralType_1 q C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a := by
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q Ω
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := exists_ring_model_of_product_independence.2 q Ω f base_field
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := exists_ring_model_of_product_independence.2 Ω R g.1 Ω'
  let _ : Algebra base_field R' := ((algebraMap Ω' R').comp (algebraMap base_field Ω')).toAlgebra
  have : IsScalarTower base_field Ω' R' := .of_algebraMap_eq fun _ => rfl
  have h_loc_11233 : extension_valuation_condition base_field Ω' := exists_number_field_containing_algebraic j₀ f f₀.1
  have definable_relation_of_terms : extension_valuation_condition Ω' R' := exists_number_field_containing_algebraic j₁ g.1 f₁.1
  have h_loc_14582 := (exists_ring_model_of_product_independence.1 Ω Ω' R' R j₁ g.1 exists_iterate_stable_prime_subset f₁).1
  obtain ⟨τ, _, t, ht⟩ := GeneratedSubfields.exists_finite_transcendence_basis h_loc_11233
  obtain ⟨κ, _, y, hy⟩ := GeneratedSubfields.exists_finite_transcendence_basis g.1
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  have hy' := transcendence_basis_comp_of_independent f₁ hy
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω' R' definable_relation_of_terms κ _ hy').1
  obtain ⟨n, n0, hn⟩ := sum_range_mul_projector Ω' R' τ κ t _ D h_loc_11233 ht hD h_loc_14582 (det_valuation_bound_of_submatrix sub j₁ g f₁.1)
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' definable_relation_of_terms (Fin n)
  let _ : Algebra base_field L' := ((algebraMap Ω' L').comp (algebraMap base_field Ω')).toAlgebra
  have : IsScalarTower base_field Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L' := ((algebraMap Ω' L').comp (algebraMap q Ω')).toAlgebra
  have : IsScalarTower q base_field L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply q base_field Ω' c)
  have : IsScalarTower q Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, inv_mem_and_exists_lift, scale_by_seven_fifths⟩ := hn L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := exists_extension_of_independent_images (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' definable_relation_of_terms h_loc_14582 L' _ ι' p').2.2.2.1 κ _ hy').1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra q L := ((algebraMap Ω L).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin base_field (range (v.restrictScalars q)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin base_field (range (v.restrictScalars q)) := adjugate_entry_mem (algebraMap Ω' L') (adjoin base_field (range (v.restrictScalars q))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => adjugate_entry_mem (RingHom.id _) (adjoin base_field (range (v.restrictScalars q))).toSubfield m1 (fun b m => ?_) ((adjoin_iunion_range_eq_top p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact adjugate_entry_mem (ι' i : R' →+* L') (adjoin base_field (range (v.restrictScalars q))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin base_field (range (v.restrictScalars q)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, scaled_degree_difference_correction, le⟩ := exists_field_descent down exists_independent_descent (f.trans (pow.2 Ω R g.1 exists_iterate_stable_prime_subset L _ ι p).1) (v.restrictScalars q) top W inv_mem_and_exists_lift
  refine ⟨n, n0, L, _, _, ι, p, C, _, _, c, c.commutes, scaled_degree_difference_correction, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (is_algebraic_of_mem_2 h).algebraMap
  have h_mem_2487 (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : base_field) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap base_field L' x) := is_algebraic_map_of_algebraic_constants (algebraMap base_field L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply q base_field L', IsScalarTower.algebraMap_apply q Ω L']
    exact h_mem_2487 _) (Algebra.IsAlgebraic.isAlgebraic (R := q) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (is_algebraic_map_of_algebraic_constants (RingHom.id L') (fun d => algebraic_image_of_adjoin (RingHom.id _)
    (fun x => algebraic_image_of_adjoin (algebraMap Ω' L') hq (forall_mem_range.2 h_mem_2487) (f₀.1.ge mem_top))
    (fun w n => algebraic_image_of_adjoin (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (scale_by_seven_fifths.isAlgebraic _))

theorem fin (cmp : general_type_finite_sup_condition) {k Ω₀ R₀ : Type} [Field k] [Field Ω₀] [Field R₀] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra k Ω] [Algebra Ω R] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : IndependentTriple Ω j) (f : extension_valuation_condition q Ω₀) (f₀ : extension_valuation_condition Ω₀ R₀) (h_arg_10841 : GeometricReductionHypotheses Ω₀ R₀)
    (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (g : GeneralType_1 Ω R) : ∃ n₀, ∀ n ≥ n₀, embedding_family_condition k Ω R (Fin n) fun L _ _ _ _ _ =>
      ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q k
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q Ω₀
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨n, n0, L₀, _, _, ι₀, p₀, C, _, _, c, hc, scaled_degree_difference_correction, al⟩ := exists_valuation_adapted_coordinates exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence pow exists_independent_descent sum_range_mul_projector f h_arg_10841 (down Ω₀ Ω R R₀ j f₀ fr g)
  refine ⟨n, fun n' le L _ _ _ _ ι p => ?_⟩
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := GeneratedSubfields.exists_finite_transcendence_basis f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := exists_extension_of_independent_images (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R g.1 exists_iterate_stable_prime_subset L _ ι p).2.2.2.1 κ _ (transcendence_basis_comp_of_independent fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ h_arg_10841 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := is_algebraic_of_mem_2 (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => closed_of_homogeneous_reparametrization sub (β e) scaled_degree_difference_correction, ⟨fun a => algebraic_image_of_adjoin (RingHom.id L) h1 (fun b m => ?_) ((adjoin_iunion_range_eq_top p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine algebraic_image_of_adjoin (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    is_algebraic_map_of_algebraic_constants ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => algebraic_image_of_adjoin (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => is_algebraic_of_mem_2 (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end UniformBounds_1.AlgebraicSubextensions
