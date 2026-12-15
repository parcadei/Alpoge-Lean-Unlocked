import P.LocalSubgroupData_M31581
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix Finset MvPolynomial PolynomialMethods.AckermannBounds_1
open finite_scale_index.Top (BoundedLieFiltration)
open PolynomialMethods.K.box_parametrization_principle (arithmetic_valuation_condition_holds weighted_vanishing_transfer polynomial_methods_valuation_extension_principle number_field_valuation_condition_holds_6 number_field_valuation_property_holds)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation} {E : BoundedLieFiltration}

theorem graded_fraction_bound_1 (g : GradedFractionGenerators F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (valuation_bound_mono_3 h R).trans (g.le R)
theorem diagonal_exponent_le_add_one (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := graded_fraction_bound_1 g R (k := 0)
theorem definable_vector_combination (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) : ContainsSpecialLinear_1 (F R) := b.trans (diagonal_exponent_le_add_one g R)
theorem graded_fraction_bound_2 (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (h : k ≤ 16384 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ F R := (special_linear_small_rank b h).trans (graded_fraction_bound_1 g R)
theorem up (g : GradedFractionGenerators F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (diagonal_exponent_le_add_one g) h R
theorem contains_special_linear_iterate (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (k : ℕ) : ContainsSpecialLinear_1 (F^[k] R) := b.trans (up g R 0 k)
theorem domain_vector_condition.valuation_le_aeval_pow (h : domain_vector_condition F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem domain_vector_condition.hierarchy_le_of_domain_vector (h : domain_vector_condition F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.valuation_le_aeval_pow R 1)
theorem blm_100 (b : ContainsSpecialLinear_1 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem valuation_tuple_equivalent.mono [CommRing K] {x : σ → K} (h : valuation_tuple_equivalent R x) : valuation_tuple_equivalent R' x := fun i => is_dependent_over_set_mono_1 (h i) l
theorem WeightedIrreducibilityBounds.mono [CommRing K] {M : Matrix σ τ K} (h : WeightedIrreducibilityBounds R M) : WeightedIrreducibilityBounds R' M := fun i j => is_dependent_over_set_mono_1 (h i j) l
theorem EvenHeightInequalities.mono (h : EvenHeightInequalities R L) : EvenHeightInequalities R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem height_growth_bounds_mono_2 (h : HeightGrowthBounds D R) : HeightGrowthBounds D R' := ⟨h.1.trans l, (EvenHeightInequalities.mono l ⟨h.1, h.2.1⟩).2, fun j => is_dependent_over_set_mono_1 (h.2.2 j) l⟩
theorem InvariantLieSubalgebra.mono {U : RootCorootAxioms n} (h : InvariantLieSubalgebra R U) : InvariantLieSubalgebra R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem lowering_eq_inv_smul_raising.mono (h : lowering_eq_inv_smul_raising R E) : lowering_eq_inv_smul_raising R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, is_dependent_over_set_mono_1 a.2 l⟩)
theorem GermExpressionBound.mono {J r U} {A : FiniteReductionBounds r} {P : Lie.ComplexVectorPairData L J E A U} (h : GermExpressionBound R P) : GermExpressionBound R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem lie_filtration_relations_condition.mono {P} (h : lie_filtration_relations_condition R D E P) : lie_filtration_relations_condition R' D E P := ⟨height_growth_bounds_mono_2 l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem hypersurface_root_condition.mono {U} (h : hypersurface_root_condition R D U) : hypersurface_root_condition R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem valuation_differential_condition_1.mono (h : valuation_differential_condition_1 R D) : valuation_differential_condition_1 R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨height_growth_bounds_mono_2 l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem root_coordinate_condition_1.mono {c 𝔱} (h : root_coordinate_condition_1 R D c 𝔱) : root_coordinate_condition_1 R' D c 𝔱 := ⟨height_growth_bounds_mono_2 l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem matrix_pair_coordinate_condition.mono {y t} (h : matrix_pair_coordinate_condition R D y t) : matrix_pair_coordinate_condition R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => WeightedIrreducibilityBounds.mono l (h.2.2.2 i)⟩
theorem presentation_transform_compatible.mono {t H φ c} (h : presentation_transform_compatible R D t H φ c) : presentation_transform_compatible R' D t H φ c := ⟨h.1, height_growth_bounds_mono_2 l h.2.1, WeightedIrreducibilityBounds.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {y : complex_coordinate_condition D.n ℝ}
theorem compatible_coordinate_embedding.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : compatible_coordinate_embedding R ρ ψ a y φ e) : compatible_coordinate_embedding R' ρ ψ a y φ e :=
  ⟨h.1, WeightedIrreducibilityBounds.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => closed_projective_embedding_mono (a.1 i j) l, a.2⟩⟩
theorem BoundedModularDivisibility.mono {z t e} (h : BoundedModularDivisibility R ρ ψ a y z t e) : BoundedModularDivisibility R' ρ ψ a y z t e :=
  let ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := h.sz
  ⟨⟨h.exists_limit_polynomial_system.1, h.exists_limit_polynomial_system.2.mono l⟩, ⟨s1.trans l, fun i => WeightedIrreducibilityBounds.mono l (s2 i), WeightedIrreducibilityBounds.mono l mul_vec_eq_zero_of_det_ne_zero, WeightedIrreducibilityBounds.mono l determinant_product_equations_of_pos, det_102.mono l, fun i => WeightedIrreducibilityBounds.mono l (dominates_ackermann_of_graded_generators i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem ValuationPullbackBounds.mono {t} (h : ValuationPullbackBounds R D y t) : ValuationPullbackBounds R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem has_valuation_pullback_bounds.mono (h : has_valuation_pullback_bounds R D) : has_valuation_pullback_bounds R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem RationalSymplecticTransport.mono [Fintype ι] {J} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] bounded_affine_hypersurface_realization.InvolutionPreservingRepresentation ι} (h : RationalSymplecticTransport R E D J ρ) : RationalSymplecticTransport R' E D J ρ :=
  ⟨height_growth_bounds_mono_2 l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem height_growth_bounds_iff : HeightGrowthBounds D R ↔ EvenHeightInequalities R D.L ∧ valuation_tuple_equivalent R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, valuation_parameter_iff.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, valuation_parameter_iff.2 h.2⟩⟩
theorem hypersurface_root_condition.padic_complex_valuation_partial_deriv {U} (h : hypersurface_root_condition R D U) : Top.hypersurface_root_condition D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem valuation_differential_condition_1.padic_complex_valuation_partial_deriv (h : valuation_differential_condition_1 R D) : polynomial_differentiation_condition_1.valuation_differential_condition_1 D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem ValuationPullbackBounds.padic_complex_valuation_partial_deriv {y t} (h : ValuationPullbackBounds R D y t) : polynomial_differentiation_condition_1.ValuationPullbackBounds D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.exists_limit_polynomial_system.1⟩
theorem has_valuation_pullback_bounds.padic_complex_valuation_partial_deriv (h : has_valuation_pullback_bounds R D) : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D := let ⟨y, t, c⟩ := h; ⟨y, t, c.padic_complex_valuation_partial_deriv⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem dependent_map (f : K →+* K') (h : is_dependent_over_set R x) : is_dependent_over_set R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem dependent_of_injective_map (f : K →+* K') (i : Function.Injective f) (h : is_dependent_over_set R (f x)) : is_dependent_over_set R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem eq_one_iff_eventually_eq_one (b : ContainsSpecialLinear_1 R) : is_dependent_over_set R (1 : K) := Int.cast_one (R := K) ▸ exists_int_eq_coordinate (Int.ofNat_le.2 (blm_100 b (k := 1))) (blm_100 b)
theorem abs_le_of_dependence {c : ℤ} (h : is_dependent_over_set R c) : |c| ≤ R := by
  simpa using ((arithmetic_valuation_condition_holds R c (dependent_map (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem valuation_tuple_single [DecidableEq σ] (b : ContainsSpecialLinear_1 R) (i : σ) : valuation_tuple_equivalent R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one b, zero_is_dependent (blm_100 b)]
theorem WeightedIrreducibilityBounds.map (f : K →+* K') {M : Matrix σ τ K} (h : WeightedIrreducibilityBounds R M) : WeightedIrreducibilityBounds R (M.map f) := fun i j => dependent_map f (h i j)
variable (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R)
include g b
theorem dependent_add (h : is_dependent_over_set R x) (h' : is_dependent_over_set R y) : is_dependent_over_set (F R) (x + y) := is_dependent_over_set_mono_1 (dependent_add_1 h h' (blm_100 b)) (graded_fraction_bound_2 g b)
theorem is_dependent_over_set_mul (h : is_dependent_over_set R x) (h' : is_dependent_over_set R y) : is_dependent_over_set (F R) (x * y) := is_dependent_over_set_mono_1 (dependent_mul h h' (blm_100 b)) (graded_fraction_bound_2 g b)
theorem dependence_sub (h : is_dependent_over_set R x) (h' : is_dependent_over_set R y) : is_dependent_over_set (F R) (x - y) := by
  have := dependent_add_1 (is_dependent_over_set_mono_1 h (le_iterate_bounded_step 4 R)) (dependent_mul (exists_int_eq_coordinate (c := -1) (by simpa using blm_100 b (k := 1)) (blm_100 b)) h' (blm_100 b)) ((blm_100 b).trans (le_iterate_bounded_step 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact is_dependent_over_set_mono_1 this (graded_fraction_bound_2 g b (k := 8))
theorem dependent_neg (h : is_dependent_over_set R x) : is_dependent_over_set (F R) (-x) := zero_sub x ▸ dependence_sub g b (zero_is_dependent (blm_100 b)) h
theorem dependent_finset_sum {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, is_dependent_over_set R (f a)) : is_dependent_over_set (F R) (∑ a ∈ s, f a) := is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 c h) (graded_fraction_bound_2 g b)
theorem product_dependence_bound {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, is_dependent_over_set R (f a)) : is_dependent_over_set (F R) (∏ a ∈ s, f a) := is_dependent_over_set_mono_1 (dependent_finset_prod_1 c h) (graded_fraction_bound_2 g b)
theorem dependent_sum_mul_1 {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : valuation_tuple_equivalent R u) (h' : valuation_tuple_equivalent R v) : is_dependent_over_set (F R) (∑ a ∈ s, u a * v a) :=
  is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (c.trans (le_iterate_bounded_step 4 R)) fun a _ => dependent_mul (h a) (h' a) (blm_100 b)) (graded_fraction_bound_2 g b (k := 8))
theorem valuation_tuple_finset_sum {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, valuation_tuple_equivalent R (f a)) : valuation_tuple_equivalent (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ dependent_finset_sum g b c fun a m => h a m i
theorem weighted_bound_sum {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, WeightedIrreducibilityBounds R (f a)) : WeightedIrreducibilityBounds (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ dependent_finset_sum g b c fun a m => h a m i j
theorem valuation_tuple_equivalent_mul_vec [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : WeightedIrreducibilityBounds R M) (h' : valuation_tuple_equivalent R v) : valuation_tuple_equivalent (F R) (M *ᵥ v) :=
  fun i => dependent_sum_mul_1 g b c (h i) h'
theorem weighted_bounds_mul [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : WeightedIrreducibilityBounds R M) (h' : WeightedIrreducibilityBounds R N) : WeightedIrreducibilityBounds (F R) (M * N) :=
  fun i j => dependent_sum_mul_1 g b c (h i) (h' · j)
theorem det_complexity_bound [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : WeightedIrreducibilityBounds R M) : is_dependent_over_set (F R) M.det := by
  rw [det_apply']
  refine is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) ?_ fun p _ => dependent_mul (exists_int_eq_coordinate ?_ ((blm_100 b).trans (le_iterate_bounded_step 4 R))) (dependent_finset_prod_1 c fun i _ => h _ i)
    ((blm_100 b).trans (le_iterate_bounded_step 4 R))) (graded_fraction_bound_2 g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (is_unit_factorial_of_le_1 R)).trans (iterate_le_iterate_of_le (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((blm_100 b (k := 1)).trans (le_iterate_bounded_step 4 R))
theorem three_pow_le_bound (h : k ≤ R) : 3 ^ k ≤ F R := (pow_le_span_bounded_monomials ((blm_100 b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (graded_fraction_bound_2 g b (k := 1))
theorem exists_quartic_theta_relation (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ exists_uniform_valuation_bound_of_is_algebraic R by nlinarith [reduced_gram_coordinate_bound R]) (graded_fraction_bound_2 g b (k := 1))
omit b
theorem weighted_irreducibility_of_even_height (s : EvenHeightInequalities R L) {v : complex_coordinate_condition n K} (h : valuation_tuple_equivalent R v) : WeightedIrreducibilityBounds (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact dependent_sum_mul_1 g s.1 ((card_fin n).trans_le s.2.1) h fun a => exists_int_eq_coordinate (s.2.2 a i j) (blm_100 s.1)
theorem valuation_tuple_ad_mul_vec (s : EvenHeightInequalities R L) {v w : complex_coordinate_condition n K} (h : valuation_tuple_equivalent R v) (h' : valuation_tuple_equivalent R w) : valuation_tuple_equivalent (F (F R)) (ad L K v *ᵥ w) :=
  valuation_tuple_equivalent_mul_vec g (definable_vector_combination g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (diagonal_exponent_le_add_one g R)) (weighted_irreducibility_of_even_height g s h) (h'.mono (diagonal_exponent_le_add_one g R))
theorem weighted_irreducibility_form (s : EvenHeightInequalities R L) : WeightedIrreducibilityBounds (F^[3] R) (scaled_mul_mem_filtration L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := finite_scale_index.L.dot_killing_mul_vec_eq_trace_2 (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show scaled_mul_mem_filtration L K i j = _ from this) ▸ dependent_finset_sum g (contains_special_linear_iterate g s.1 2) (c 2) fun a _ =>
    weighted_bounds_mul g (definable_vector_combination g s.1) (c 1) (weighted_irreducibility_of_even_height g s (valuation_tuple_single s.1 i)) (weighted_irreducibility_of_even_height g s (valuation_tuple_single s.1 j)) a a
end
theorem invariant_lie_range {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : IteratedIdealBounds R φ) : InvariantLieSubalgebra R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end PolynomialMethods.prime_finset_condition_6
