import P.ConjugateProjectorIntertwining_M18807
import P.PairedRepresentationBounds_M33191
import P.ExistsBoundedAnnihilatorOfAeval_M13361

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F IndexedLocus MvPolynomial Module Matrix
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def isi_100 (D : IsHypersurfacePresentation) (U W : RootCorootAxioms D.n) : RootCorootAxioms D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [ad_add_3, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [ad_zero_2, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact W.smul_mem c (a x u)
theorem mem_adjoint_constraint_iff {D : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} : y ∈ derivation_residue_set (isi_100 D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set W := by
  simp only [mem_real_span_of_rational_duals, linear_map_ad_mul_vec]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem subspace_of_adjoint_constraint {D : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n} (h : W ≤ U) : D.Sub (isi_100 D U W) := fun a u b v x w => by
  rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem exists_common_residue_presentation {E E₂ : IsHypersurfacePresentation} {f f' : Fin E.n → Fin E₂.n} (i : L.FiniteRelationWitnesses E₂ E f) (i' : L.FiniteRelationWitnesses E₂ E f') {U : RootCorootAxioms E.n} (s : E.Sub U) (t : complex_coordinate_condition E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ derivation_residue_set G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U) ∧ z ∘ f' - z ∘ f ∈ derivation_residue_set U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 → fib_100.centralizes_rational_vector E (z ∘ f') a := by
  let C := U ⊓ isi_100 E (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨bilinear_operation_bound f (isi_100 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ bilinear_operation_bound f' (isi_100 E C ⊥),
    fun a u b v => ⟨⟨i.fg_adjoin_and_is_transcendence_basis (subspace_of_adjoint_constraint le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.fg_adjoin_and_is_transcendence_basis (subspace_of_adjoint_constraint bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_mul_vec_eq_neg_swap (b ∘ f)]
    simp only [ad_sub_1, sub_mulVec, mulVec_sub]; abel
  · rw [derivation_residue_inf, derivation_residue_inf, Submodule.mem_inf, Submodule.mem_inf, mem_pullback_iff_comp, mem_pullback_iff_comp, mem_adjoint_constraint_iff, mem_adjoint_constraint_iff, eq_zero_of_mem_bot_residue, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [mem_real_span_of_rational_duals]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem polynomial_sum_injective {g r : ℕ} {a b c d : SiegelGeometry.WittCoordinateLift (g + r)} (h : is_admissible_matrix.polynomial_sum_bound a b = is_admissible_matrix.polynomial_sum_bound c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem div_eq_of_homogeneous_elimination_1 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem countable_conjugate_fields {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (is_admissible_matrix.exists_bounded_conjugate_fields Alg_100 x) := by
  rw [is_admissible_matrix.exists_bounded_conjugate_fields, ← Subfield.closure_eq Alg_100, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (is_admissible_matrix.countable_set_of_algebraic_numbers.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem polynomial_bound_of_height_data (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (y₀ : FiberAnalyticHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exi_136 : uniform_second_coordinate_uniqueness) (sg : segment_estimate_of_transverse_separation) (local_congruence_of_intertwining : arithmetic_degree_compatibility) (level_compatibility_of_galois_comparison : analytic_polynomial_hypothesis_9) (rel : theta_uniformity)
    (wei_121 : infinite_place_bound_condition_2) (al : arithmetic_polynomial_degree_condition_2) : lie_relation_dimension_compatibility := by
  intro S g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (al g) (wei_121 g)) (ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (ThresholdIndexedPath.eve_100 (rel g) (a.b.admissible_submodule_condition_1 g)))) ?_
  rintro M M0 ⟨⟨al, wei_121⟩, local_congruence_of_intertwining, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g b.r).2.1
  have matrix_relation_of_mem : ∀ T, is_admissible_matrix.lie_subspace_compatible l.1 T ↔ is_admissible_matrix.SmallRangeSequence (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.small_range_inf_normalizer a.l h, fun h =>
    (((a.l.module_condition_1 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.transform_subobject_le_lie a.l).trans inf_le_right)⟩
  obtain ⟨h_arg_4013, admissible_subobject, -, s, -⟩ := a.l.special_linear g b.r _ l.1 b.𝔲 _ ((matrix_relation_of_mem _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨analytic_matrix_bounds⟩ := mu b.r admissible_subobject (is_admissible_matrix.is_symm_of_rational_block a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.exists_algebraic_specialization_unit b.B.E
  obtain ⟨N, hN⟩ := (x₀.count_le_succ_height_mul_pi _ _ _ n₁.2).1
  obtain ⟨v, wed_100⟩ := ((x₀.count_le_succ_height_mul_pi _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.LieDirectSumDecomposition b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, lie_subspace_compatible l x → ∃ x', EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((matrix_relation_of_mem _).1 n.1)
    let ⟨y', evr_100, blm_100⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 wed_100
    ⟨(T', y'), n, a1, a2, evr_100, blm_100⟩
  have com_124 : ∀ x, lie_subspace_compatible l x → dyadic_quadratic_valuation_bound l x = dyadic_quadratic_valuation_bound l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ s u ((matrix_relation_of_mem _).1 n.1) w.2.1 w.2.2.1).2.1
    have finite_prime_condition_of_max_valuation_diff := (a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ s u ((matrix_relation_of_mem _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have integral_polynomial_hypothesis_of_aux_conditions := ((matrix_relation_of_mem _).1 n.1).twice_valuation_bound_eq_lift_add_finrank a.l ((matrix_relation_of_mem _).1 n₁.1)
    have eval_zero_combination_eq_sq := w.2.2.1.twice_valuation_bound_eq_lift_add_finrank a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := lie_compatibility_and_bound_decomposition (B := b.B) a polynomial_bound_of_canonical_heights n.1
    obtain ⟨d1, d2, -⟩ := lie_compatibility_and_bound_decomposition (B := b.B) a polynomial_bound_of_canonical_heights n₁.1
    have curve_point_vanishing_of_fiber_hypotheses := valuation_bound_le_of_compatible c1 d1.1
    have integer_ring_criterion_of_saturation := valuation_bound_le_of_compatible d1 c1.1
    have curve_point_bound_of_auxiliary_bounds := valuation_bound_le_of_compatible (exists_kernel_factorization_preimage a polynomial_bound_of_canonical_heights n).1 n₁.2.1
    have valuation_extension_of_approximation := valuation_bound_le_of_compatible (exists_kernel_factorization_preimage a polynomial_bound_of_canonical_heights n₁).1 n.2.1
    rw [ArithmeticMatrix.L.twice_valuation_bound_eq_lift_add_finrank a n.1.2.1, ArithmeticMatrix.L.twice_valuation_bound_eq_lift_add_finrank a n.1.2.1]; omega
  let b' : FiniteRelationWitnesses g M := ⟨b.r, admissible_subobject, analytic_matrix_bounds, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ mem_of_iterate_smul_relation M {p}, ∃ x' ∈ mem_of_iterate_smul_relation (B := b.B.up h) M {p'}, EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x x'
  have cl : Closed_1 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (complex_point_set (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) Alg_100) {p | R p.1 p.2} := by
    obtain ⟨𝔥, h_mem_1809⟩ := (a.l.analytic_continuity_1 g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 h_arg_4013 (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := exists_common_residue_presentation (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (finite_witnesses_inl h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, finite_witnesses_comp_inr h₂, finite_witnesses_comp_inr h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 analytic_matrix_bounds b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ Alg_100 h₂ (bs _) (bs _) le_rfl (fun y => level_compatibility_of_galois_comparison _ _ M y M0 h3)
      (fun y => level_compatibility_of_galois_comparison _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_mem_1809 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_mem_1809 _).2 ⟨Z, Z', rfl, a1.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono (u.trans s.le.1) _ z),
          a2.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (is_admissible_matrix.mem_complexification_mono u₁.2 z'.2) a3.2) (is_admissible_matrix.mem_complexification_mono u z.2)
    have exists_ring_maps_with_nilpotent_images : ∀ z z', LieFactorIsomorphism b.B (b.B.up h) e₂ 𝔥 G z z' ↔ EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) z z' := fun z z' => by
      have bracket_quadratic_form_le : fib_100.thi_100 e₂ (b.B.image_kernel_factorizations z) ((b.B.up h).image_kernel_factorizations z') ∘ (e₂ ∘ .inl) = b.B.image_kernel_factorizations z := funext fun i => frame_matrix_inl i
      have definable_formula_exists_arrays : fib_100.thi_100 e₂ (b.B.image_kernel_factorizations z) ((b.B.up h).image_kernel_factorizations z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (frame_right_apply _).trans (frame_right_apply i)
      have eva_104 := g2 (fib_100.thi_100 e₂ (b.B.image_kernel_factorizations z) ((b.B.up h).image_kernel_factorizations z'))
      rw [bracket_quadratic_form_le, definable_formula_exists_arrays] at eva_104
      refine ⟨fun ⟨c1, c2, _, curve_point_vanishing_of_fiber_hypotheses⟩ => ?_, fun w => ⟨(h_mem_1809 _).2 ⟨_, _, rfl, (matrix_relation_of_mem _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, image_mem_iff_of_transform (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, eva_104.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_mem_1809 _).1 c1
      obtain ⟨rfl, rfl⟩ := polynomial_sum_injective e
      obtain ⟨m1, dot_product_singleton_words⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := eva_104.1 curve_point_vanishing_of_fiber_hypotheses
      exact ⟨⟨(matrix_relation_of_mem _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 dot_product_singleton_words).2, d2⟩, (wed_100.2 t₀).1, d3⟩
    simp only [exists_ring_maps_with_nilpotent_images] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_loc_25144 := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 Alg_100 _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : FiniteRelationWitnesses g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_loc_16484 : ∀ (b : FiniteRelationWitnesses g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, x ∈ b.B.X b.r ∧ (f b).map_aeval_eq_zero_of_ker_le.sd p + finrank ℚ b.𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := congruence_preserves_membership height_bound_of_valuation_bounds l1 b.𝒟.symm (is_admissible_matrix.germ_computable_of_mem a.l c) (generated_le_of_subset x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have m768693 : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, ∀ x' ∈ mem_of_iterate_smul_relation (B := b.B.up h) M {p'}, EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x x' →
      (f b').map_aeval_eq_zero_of_ker_le.sd p' + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift b.𝔲 x) x = (f b).map_aeval_eq_zero_of_ker_le.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have mixed_anticommutator_eq_scaled_delta := (exi_136 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((matrix_relation_of_mem _).1 w.1.1) w).1
    have y2 := (h_loc_16484 b p hp x c).2
    have h_le_4472 : (f b').map_aeval_eq_zero_of_ker_le.sd p' + finrank ℚ admissible_subobject = dyadic_quadratic_valuation_bound (witt_lie_lift admissible_subobject x') x' := (h_loc_16484 b' p' hp' x' d).2
    omega
  have root_system_element : finrank ℚ b.𝔲 ≤ dyadic_quadratic_valuation_bound l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (is_admissible_matrix.bounded_doubled_coordinates g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, h_arg_4013, admissible_subobject, analytic_matrix_bounds, _, E', e', h, s, fun x n => ⟨(matrix_relation_of_mem _).1 n.1, com_124 x n, ex x n⟩,
    ⟨R, dyadic_quadratic_valuation_bound l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_loc_25144⟩, Nat.sub_add_cancel root_system_element,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, matrix_submodule_bound_combined⟩ := exists_bihomogeneous_relations (S := (f b).map_aeval_eq_zero_of_ker_le) (S' := (f b').map_aeval_eq_zero_of_ker_le) (R := R) h_loc_25144
    have sep := (local_congruence_of_intertwining b.r admissible_subobject analytic_matrix_bounds h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.siegel_algebra_condition_1 _ (countable_conjugate_fields _)).2.1 _ ((Set.countable_range fun q : SiegelGeometry.GermExpressionBound (g + b.r) × matrix_transformation_group b.B.D.n =>
      b'.θ S (φ (aeval_preserves_congruence q.1 q.2 p)) c / b'.θ S (φ (aeval_preserves_congruence q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ Alg_100, σ z = z := fun z q => hσ z (le_sup_left (a := Alg_100) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.exists_independent_descent σ (hq _ (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have com_109 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := matrix_submodule_bound_combined σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk com_109, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := Alg_100) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff com_109 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff com_109, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have index_weight : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 admissible_subobject analytic_matrix_bounds.symm x' index_weight).2.1
    have map_zeta_ratio_inv_action := (sep x' index_weight p₁ c1.2.1).2 (orbit_locus_mono (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have h_loc_22979 := (a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ s u ((matrix_relation_of_mem _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.mem_auxiliary_sequence_of_small_range.2 w'.2.2.1⟩
    have e2 := (exi_136 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((matrix_relation_of_mem _).1 w.1.1) w).2.2 _ w'
    have e1 := (lie_compatibility_and_bound_decomposition (B := b.B.up h) a polynomial_bound_of_canonical_heights nu.1).2.2 _ h_loc_22979
    have determinant_product_equations_of_fintype := (sep x' index_weight _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (mem_orbit_closure_of_mem ⟨h_loc_22979, by
      have exi_122 : det_rename_update_eq_update_row (b.B.up h) (is_admissible_matrix.bounded_doubled_coordinates g admissible_subobject) ≤ ⊥ := fun c hc => b.B.real_bound_of_theta_relations.1 (((LieSubalgebra.mem_bot _).1
        (annihilator_le_subalgebra a (annihilator_bound_mono_2 ((exists_orthogonal_matrix_splitting a nu.1.2.1).1.trans value_eq_of_sub_lt.le) hc))).trans (map_zero _).symm)
      have spe_100 := sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le (derivation_residue_set_le_iff.2 exi_122 e1.2))
      rw [show (b.B.up h).image_kernel_factorizations (φ _) = (b.B.up h).image_kernel_factorizations x' from congrArg₂ (fib_100.thi_100 e') spe_100 e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (div_eq_of_homogeneous_elimination_1 determinant_product_equations_of_fintype map_zeta_ratio_inv_action c c₀).trans ?_⟩
    rw [map_div₀]
    exact div_eq_of_homogeneous_elimination_1 c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have mixed_anticommutator_eq_scaled_delta := m768693 p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_loc_16484 b p hp x c).1)).1).2.2.1
    have h_le_4472 := com_124 x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ mixed_anticommutator_eq_scaled_delta y2 h_le_4472 root_system_element
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := countable_conjugate_fields (b'.θ S p')
    obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ is_admissible_matrix.exists_bounded_conjugate_fields Alg_100 (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (is_admissible_matrix.exists_bounded_conjugate_fields Alg_100 (b'.θ S p')) t :=
      ⟨(algebraicClosure (is_admissible_matrix.exists_bounded_conjugate_fields Alg_100 (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : is_admissible_matrix.exists_bounded_conjugate_fields Alg_100 (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := matrix_domain_of_algebraically_closed (S := (f b).map_aeval_eq_zero_of_ker_le) (K := K) a.G r.1
    have h_loc_12387 : Alg_100 ≤ K := le_sup_left.trans K2
    have h_loc_8718 : ∀ w ∈ (f b).map_aeval_eq_zero_of_ker_le.exists_equivariant_coordinate_algebra K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (exists_intermediate_field_with_indep_generators (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [is_admissible_matrix.eval_bind_2, ← is_admissible_matrix.homogeneous_ideal_vanishes_smul bracket_quadratic_form_le]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, bracket_quadratic_form_le.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        is_admissible_matrix.over_bind (fun m => h_loc_12387 (definable_formula_exists_arrays m)) _ fun i => (is_admissible_matrix.variable_over_subfield K _).mul (is_admissible_matrix.constant_over_subfield (K2 (le_sup_right (a := Alg_100)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have h_loc_8698 := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have local_orbit_comparison := (wei_121 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have sta_101 : ∀ x z x', EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x x' → EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) z x' → z ∈ analytic_sequence_of_auxiliary_hypotheses l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, int_109⟩ := local_orbit_comparison _ {Z | ∃ x' ∈ mem_of_iterate_smul_relation (B := b.B.up h) M {p'}, ∃ x, EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x x' ∧ Z = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)} s0
      ((Set.countable_range fun q : SiegelGeometry.GermExpressionBound (g + b.r) × matrix_transformation_group b.B.E.n =>
        mem_of_iterate_smul_relation M {x | EvenHeightInequalities l h_arg_4013 (v *ᵥ t₀) x (aeval_preserves_congruence (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨sta_101 x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_loc_8698 l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_loc_8718 w hw
        obtain ⟨w₀, e, o, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, orbit_locus_mono (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := conjugate_projector_intertwining a x₀.lv height_bound_of_valuation_bounds l1 b.𝒟.symm h3 (fun l x u v => (h_loc_8698 l x u v).1.1) (algebra_tower_comparison a.G (f b).map_aeval_eq_zero_of_ker_le).empty local_orbit_comparison
      w.1 u r.1 s0 (is_admissible_matrix.mem_own_fiber _ _ r.1) int_109 (is_admissible_matrix.point_closure_subset_closed (is_admissible_matrix.closed_mono_coefficients h_loc_12387 (closed_specialization_fiber (S := (f b).map_aeval_eq_zero_of_ker_le) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have mixed_anticommutator_eq_scaled_delta := m768693 p r.1 p' r.2.1 z determinant_product_equations_of_fintype x' d (w.move l1 map_zeta_ratio_inv_action)
    have y2 := (h_loc_8698 _ z unit_equation_ratio_height_le (le_inf u le_sup_right)).2
    have h_le_4472 := mono (S := (f b).map_aeval_eq_zero_of_ker_le) a.G four_tuple_coordinates
    have distinguished_value_2 := (coordinate_derivative_eq_minor (S := (f b).map_aeval_eq_zero_of_ker_le) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 prime_level_subgroup_1)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2
end ArithmeticMatrix
