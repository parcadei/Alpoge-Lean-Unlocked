import P.AuxiliaryPolynomialBounds_M96979
import P.AbsoluteValueValuationConditionHolds_M36025
import P.FiniteConjugatesOfIntegralTuple_M14735
import P.ExistsQuarticDuplicationMatrix_M36957
import P.EventuallyEqChartTransition_M76948
import P.IsHypersurfacePresentation_M66711
import P.ExistsIntegralTupleNonvanishing_M09199
import P.NormalizedCoeffAutomorphism_M49642
import P.ValuationEqOneOfMulEqOne_M53215

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem exists_finset_valuation_bound_of_mem_adjoin [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem lie_102 [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := b.isAlgebraic_field
  have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem pow_mul_aeval_mem (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem exists_monic_of_scaled_root {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (eval_int_mv_polynomial x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (eval_int_mv_polynomial x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem exists_pow_mul_mem_valuation_ring {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ mem_valuation_subring_of_over T) {a : L} (ha : a ∈ mem_valuation_subring_of_over x) : ∃ k, N ^ k * a ∈ mem_valuation_subring_of_over T := by
  obtain ⟨p, hp, e⟩ := mem_iff_is_integral.1 ha
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_monic_of_scaled_root hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, mem_integral_closure_of_monic_root bracket_quadratic_form_le (fun k => ?_) eva_104⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [definable_exists_finite_coefficient_data k c]
    exact mul_mem (pow_mul_aeval_mem _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (definable_formula_exists_arrays ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [bracket_quadratic_form_le.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem generated_ring_le_section_space {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ divisor_section_space_1 T) : mem_valuation_subring_of_over x ≤ divisor_section_space_1 T :=
  fun _ ha => mem_iff_forall_valuation_subrings.2 fun O h1 h2 => mem_valuation_intersection_iff.1 ha O fun i => mem_iff_forall_valuation_subrings.1 (h i) O h1 h2
theorem is_algebraic_of_mem_generated_ring [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ mem_valuation_subring_of_over x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap ℚ L)).2 fun O c => mem_valuation_intersection_iff.1 ha O fun i => (is_integral_adjoin_iff_monic_eval_eq_zero _).1 (h i).isIntegral O c)
theorem finite_place_sum_of_projective_image [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : divisor_section_space_1 T →+* ℂ}
    (h : ProjectiveImageCriterion S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : ClosedProjectiveEmbedding f Y (2 ^ Y)) :
    finite_place_sum T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨pow_mul_aeval_mem _ (fun c => (h.hs (e c)).1) (level_subgroup.analytic_composition_bound _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => SiegelGeometry.weighted_degree_sequence_condition.I.coordinate_mem_divisor_section_space h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => SiegelGeometry.weighted_degree_sequence_condition.I.norm_val_le_pow_mul_pow h φ h1 h2 (e c)
  rw [residue_congr_mul φ (pow_mem (natCast_mem _ N) _) (aeval_mem_of_integral_coeffs _ a1 f), valuation_bound_of_curve_expansion φ (natCast_mem _ N), place_aeval φ a1, val_nat_cast,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem polynomial_relations_transfer_1 [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[matrix_submodule T] L) (E : IntermediateField (matrix_submodule T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (eval_int_mv_polynomial x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (eval_int_mv_polynomial x))
  have ist_101 := RingHom.kerLift_injective (eval_int_mv_polynomial x)
  have ite_101 := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (eval_int_mv_polynomial x)) (f := eval_int_mv_polynomial x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift ist_101, fun P => IsFractionRing.lift_algebraMap ist_101 _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift ite_101, fun P => IsFractionRing.lift_algebraMap ite_101 _⟩
  have hK : ∀ y : matrix_submodule T, (y : L) ∈ α.fieldRange := fun y => exists_finset_valuation_bound_of_mem_adjoin _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := ApproximateDerivation_1.ext F L L α β (fun a => (is_integral_adjoin_iff_monic_eval_eq_zero α).2 fun O c => (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap (matrix_submodule T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have spe_100 : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => exists_finset_valuation_bound_of_mem_adjoin (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨spe_100 P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((spe_100 P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (eval_int_mv_polynomial x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ l Y : ℕ} {I : PairedCoordinateIndices C m} {Λ : iterated_ratio_closure C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : PlaneCurveParametrizationData Λ L} {ξ : Fin m → L}
theorem lift_intertwining_and_commutation (z : complex_valuation_condition C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  exists_finset_valuation_bound_of_mem_adjoin ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem coordinate_derivative_of_simple_root (ok : G.AffineRelationSystem I ξ) : ∃ p, polynomial_valuation_bound_3 p Y ∧ ∀ j a, p.eval₂ (eval_int_mv_polynomial fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := ok.1.2 j
  have e : G.j.comp (eval_int_mv_polynomial fun c => ξ (I.u j c)) = eval_int_mv_polynomial (exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [eval_int_mv_polynomial] using cubic_parameter_bound c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 deformed_anticommutator a
theorem first_component_mem_matrix_space (ok : G.AffineRelationSystem I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ mem_valuation_subring_of_over ξ := by
  obtain ⟨p, s, e⟩ := coordinate_derivative_of_simple_root ok
  exact mem_valuation_intersection_iff.2 fun O h => mem_valuation_intersection_iff.1 (mem_iff_is_integral.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem solution_coordinate_mem_valuation_subring {x : Bool → complex_coordinate_condition D.n ℝ} {S : Fin m → ℂ} (h : EtaleSolution I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ mem_valuation_subring_of_over S :=
  first_component_mem_matrix_space (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem uniform_points_of_local_bounds_1 (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (z : complex_valuation_condition C ζ) (ok : G.AffineRelationSystem I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.exists_ring_maps_with_nilpotent_images g (G.U j) a) := by
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := uniform_points_of_local_bounds_2 D C ζ z s I.c₀ _ x1 _ x1 deformed_anticommutator e fun c => by rw [← cubic_parameter_bound c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.exists_independent_descent s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, iterated_ratio_closure.exists_ring_maps_with_nilpotent_images, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem map_of_bound_le {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem polynomial_valuation_bound_mono {y : complex_coordinate_condition D.n ℝ} {A B : ℝ} (h : projective_point_field_condition D y A) (e : A ≤ B) : projective_point_field_condition D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end finite_scale_index.H.U
