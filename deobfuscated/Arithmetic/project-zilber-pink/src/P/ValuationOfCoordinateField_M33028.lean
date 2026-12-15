import P.LieWordBoundOfInjectiveSumElim_M17949

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open SiegelGeometry.CompatibleRealComplexCoordinates (valuation_eq_one_of_mul_eq_one_1)

theorem minpoly_separable_of_split_annihilator (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (fr : continuous_measure_condition) : subfield_valuation_hypothesis := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt commuting_span_involution_bound DedekindArithmetic_10 ok O def_101 ist_100 matrix_criterion_of_valuation_reduction ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, is_compatible_lie_extension, -, fr⟩ := fr l Y' Λ DedekindArithmetic_10
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (matrix_submodule T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[matrix_submodule T] L, ∃ σ : L ≃ₐ[matrix_submodule T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have minpoly_eq_of_monic_irreducible : ∀ σ : L ≃ₐ[matrix_submodule T] L, ∀ a ∈ divisor_section_space_1 T, σ a ∈ divisor_section_space_1 T := fun σ a => map_mem_divisor_section_space (σ : L →+* L) (alg_equiv_fix_generator σ)
  obtain ⟨v, wed_100⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[matrix_submodule T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ divisor_section_space_1 T, v a ≤ 1 := fun a h => (wed_100 a).trans_le ((O.valuation_le_one_iff _).2 (mem_iff_forall_valuation_subrings.1 (minpoly_eq_of_monic_irreducible σ₂ a h) O def_101 ist_100))
  have valuation_nat_cast_eq_one_of_ne_zero : v N₁ = 1 := valuation_eq_one_of_mul_eq_one_1 v (le _ (natCast_mem _ _)) (le _ (rat_cast_mem T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'), map_one])
  have h_mem_1044 := commuting_span_involution_bound.bas.2
  have w : v (T 0 * eval_int_mv_polynomial T J) = 1 :=
    (wed_100 _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (mem_matrix_submodule T 0) (aeval_mem_of_integral_coeffs (matrix_submodule T) (mem_matrix_submodule T) J)⟩)).trans matrix_criterion_of_valuation_reduction)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ divisor_section_space_1 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (minpoly_eq_of_monic_irreducible σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← wed_100]; exact e)
  have h_loc_20147 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, evr_100, k, blm_100⟩ := commuting_span_involution_bound.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (h_mem_1044 i)
    exact x.ne (valuation_eq_one_of_mul_eq_one_1 v x.le (le b evr_100) (by rw [blm_100, map_pow, w, one_pow]))
  have extension_set_of_finset := lie_102 dt.mod.basis
  obtain ⟨s, hs⟩ := SiegelGeometry.MatrixSpecialization.exists_complex_aut_between_embeddings_1 aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := SiegelGeometry.ArithmeticMatrixTheory.exists_valuation_subring_comap G.j (O.comap (σ₂ : L →+* L))
  have tez_100 : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← valuation_comap_lt_one_iff_map_lt_one, hW, valuation_comap_lt_one_iff_map_lt_one, wed_100]; rfl
  have twm_100 : ∀ a ∈ divisor_section_space_1 T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact mem_iff_forall_valuation_subrings.1 (minpoly_eq_of_monic_irreducible σ₂ a h) O def_101 ist_100
  have analytic_tensor_entry : ∀ a ∈ divisor_section_space_1 T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (twm_100 a h)) (not_lt.1 fun c => ((tez_100 a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have mem_zero_locus_iff : v (ξ I.z) = 1 := valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) h_mem_1044 P))
    (hP ▸ valuation_eq_one_of_mul_eq_one_1 v (le _ (coordinate_mem_generated T 0)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) (coordinate_mem_generated T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := uniform_points_of_local_bounds_1 uniform_points_of_local_bounds_2 z ok (s := s) (fun i => (hs _).trans (congrArg G.j (h_loc_20147 i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ divisor_section_space_1 T := prod_mem fun c _ => h_mem_1044 _
    rw [hg, fr _ x1 _ W deformed_anticommutator (by simpa using analytic_tensor_entry _ (natCast_mem _ N₁) valuation_nat_cast_eq_one_of_ne_zero) (fun c => by rw [← cubic_parameter_bound c]; exact twm_100 _ (h_mem_1044 _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← cubic_parameter_bound] using analytic_tensor_entry _ pm (valuation_eq_one_of_mul_eq_one_1 v (le _ pm) (le _ (h_mem_1044 (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, mem_zero_locus_iff, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, tez_100, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (generated_ring_le_section_space h_mem_1044 (first_component_mem_matrix_space ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [h_loc_20147 i, fU _ a, fU _ a]⟩

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : PairedCoordinateIndices C m} {Λ : iterated_ratio_closure C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : PlaneCurveParametrizationData Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : divisor_section_space_1 T →+* ℂ} {S : Fin m → ℂ}
theorem valuation_of_coordinate_field (exists_alg_equiv_of_fixed_values : local_number_field_condition_1) {x v v'} {w : ValuationSubring ℂ} (local_congruence_of_intertwining : ProjectiveImageCriterion S X Z T ξ ev N) (ok : G.AffineRelationSystem I ξ) (hto : G.witt_lift_compatibility_1 I (val ev) x)
    [fd : FiniteDimensional (matrix_submodule T) (G.K T ξ)] (infinite_place_nat_cast_5 : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : intertwining_condition I Λ v v' P x S w t) :
    ∃ E : IntermediateField (matrix_submodule T) L, FiniteDimensional (matrix_submodule T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      eval_valuation_subring_compatibility T E ev w O → (t → ∃ g, Bou_100 Λ G.U O g) → int_102 Λ v v' ξ G.U O t := by
  have le := generated_ring_le_section_space (SiegelGeometry.weighted_degree_sequence_condition.I.coordinate_mem_divisor_section_space local_congruence_of_intertwining)
  have hN := fun i => (local_congruence_of_intertwining.hs i).1
  have intertwining_operator_comparison : ∀ E O (k : ℕ), eval_valuation_subring_compatibility T E ev w O → ∀ a ∈ mem_valuation_subring_of_over ξ, a ∈ E → N ^ k * a ∈ mem_valuation_subring_of_over T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k exists_rational_intertwiner_of_weight_vanishing a h1 h2 h3 h4 => by
    have := exists_rational_intertwiner_of_weight_vanishing _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [residue_congr_mul ev (pow_mem (natCast_mem _ N) k) (le h1), valuation_bound_of_curve_expansion ev (natCast_mem _ N), val_nat_cast, map_mul, map_pow, infinite_place_nat_cast_5,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ exists_rational_intertwiner_of_weight_vanishing h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := first_component_mem_matrix_space ok false a
    have b' := first_component_mem_matrix_space ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_valuation_ring hN (sub_mem b b')
    have := intertwining_operator_comparison _ O k exists_rational_intertwiner_of_weight_vanishing _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [val_sub_1 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have v0 : ∀ a ∈ mem_valuation_subring_of_over ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (val_of_cross_mul _ h).trans (val_of_cross_mul ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (first_component_mem_matrix_space ok j a)).trans (hto j a))
    (fun i => (v0 _ (generator_mem_1 ξ i)).trans (local_congruence_of_intertwining.eval_eq_quadratic_remainder i)) rel
  have definable_relation_of_terms := (s.finite_toSet.biUnion fun a _ => (minpoly (matrix_submodule T) (a : L)).rootSet_finite L).to_subtype
  have even_coordinate_form := IntermediateField.finiteDimensional_adjoin (K := matrix_submodule T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (matrix_submodule T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have mem_theta_addition_law_iff : ∀ τ : L ≃ₐ[matrix_submodule T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (matrix_submodule T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (matrix_submodule T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (matrix_submodule T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (matrix_submodule T) (a : L)).rootSet L) = E at even_coordinate_form mem_theta_addition_law_iff
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO exists_rational_intertwiner_of_weight_vanishing _ g finite_condition_of_canonical_heights => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := polynomial_relations_transfer_1 local_congruence_of_intertwining.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.exists_ring_maps_with_nilpotent_images g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := local_congruence_of_intertwining.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (finite_condition_of_canonical_heights P 1).1
  let ψ := (IsLocalRing.residue O).comp ((mem_valuation_subring_of_over T).subtype.codRestrict O fun a => mem_valuation_intersection_iff.1 a.2 O hO)
  have eqv : ∀ a b : mem_valuation_subring_of_over T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := exists_alg_equiv_of_fixed_values _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (mem_valuation_subring_of_over T) (mem_valuation_subring_of_over T) fun a h => map_mem_valuation_subring_of_fixing_family _ (alg_equiv_fix_generator τ) h)) ψ local_congruence_of_intertwining.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (finite_condition_of_canonical_heights P Q).2 (e ▸ mem_valuation_intersection_iff.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.exists_ring_maps_with_nilpotent_images g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_valuation_ring hN a.2
  have b : ρ.trans τ a - a ∈ mem_valuation_subring_of_over ξ := sub_mem (map_mem_valuation_subring_of_fixing_family (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (intertwining_operator_comparison _ O k exists_rational_intertwiner_of_weight_vanishing _ b (le_sup_right (a := G.K T ξ) (sub_mem (mem_theta_addition_law_iff _ a ha) (mem_theta_addition_law_iff 1 a ha)))
    (e ▸ sub_mem (map_mem_valuation_subring_of_fixing_family (ρ.trans τ : L →+* L) (alg_equiv_fix_generator _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [val_of_cross_mul _ (show ρ (N ^ k * a) ∈ mem_valuation_subring_of_over T from map_mem_valuation_subring_of_fixing_family (ρ : L →+* L) (alg_equiv_fix_generator ρ) hk), val_of_cross_mul _ hk] at r
  exact (eqv _ _).1 r

end finite_scale_index.H.U
