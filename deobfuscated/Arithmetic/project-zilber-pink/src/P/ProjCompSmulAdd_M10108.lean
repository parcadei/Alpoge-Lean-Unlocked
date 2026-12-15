import P.ExistsBoundedAnnihilatorOfAeval_M99127
import P.TendstoOfFlatValuationTransfer_M92134
import P.ExistsUniformIntegralSpanBound_M83926

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.fib_100.coordinate_neighborhood PeriodDomainRepresentation ArithmeticAlgebra ArithmeticAlgebra.ArithmeticCoordinates_1
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators is_dependent_over_set HeightGrowthBounds IteratedIdealBounds ThetaOrbitSeparation)
open PolynomialMethods.AckermannBounds_1 (is_dependent_over_set_mono_1 exists_int_eq_coordinate zero_is_dependent)
open PolynomialMethods.K (det_102 coordinate_row_pairing bound_of_contains_special_linear)
open SiegelGeometry (upper_half_plane_relation)
open is_admissible_matrix (polynomial_sum_bound)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem height_growth_bounds_mono_1 {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D Z) (l : Z ≤ Y) : HeightGrowthBounds D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => is_dependent_over_set_mono_1 (h.2.2 i) l⟩
theorem valuative_approximation_mono {B : PeriodDomainRepresentation g} (h : valuative_approximation B Z) (l : Z ≤ Y) : valuative_approximation B Y :=
  ⟨height_growth_bounds_mono_1 h.1 l, height_growth_bounds_mono_1 h.2.1 l, height_growth_bounds_mono_1 h.2.2.1 l, fun i j k => is_dependent_over_set_mono_1 (h.2.2.2 i j k) l⟩
theorem forall_combined_iff {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (bound_succ_of_transfer e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [transfer_eval_product_index]))
theorem complex_linear_combination_apply {n : ℕ} (b : Fin n → upper_half_plane_relation g ℤ) (a : complex_coordinate_condition n ℂ) (p q) : commute_or_bounded_common_multiple ℂ b a p q = ∑ i, a i * b i p q := by
  simp [fixed_pair_count, Matrix.sum_apply]
theorem dependent_entry_of_approximation {B : PeriodDomainRepresentation g} {b} (e : B.ρ = commute_or_bounded_common_multiple ℚ b) (h : valuative_approximation B Z) (i p q) : is_dependent_over_set Z (b i p q : ℂ) := by
  have := PolynomialMethods.K.P.dependent_map (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, linear_combination_single_one] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem proj_comp_smul_add {D E : IsHypersurfacePresentation} (ε : Fin D.n → Fin E.n) (z : ContainsSpecialLinear_1 Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (exists_integral_commutator_expansion : ∀ x y : complex_coordinate_condition E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, IteratedIdealBounds Z α ∧ ThetaOrbitSeparation E D α 0 ∧ ∀ y, exists_positive_trace_ratio α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, exists_positive_trace_ratio α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, exists_positive_trace_ratio, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ exists_int_eq_coordinate (by simpa using o) o, zero_is_dependent o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, exists_integral_commutator_expansion]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {E₂ : IsHypersurfacePresentation} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b' : Fin B'.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b₂ : Fin B₂.LieDirectSumDecomposition.n → upper_half_plane_relation (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem SeparatingLevelCoordinates.small (h : SeparatingLevelCoordinates e e₂ b b' b₂ Λ) (ρ : B.ρ = commute_or_bounded_common_multiple ℚ b) (ρ' : B'.ρ = commute_or_bounded_common_multiple ℚ b') (ρ₂ : B₂.ρ = commute_or_bounded_common_multiple ℚ b₂) (s : valuative_approximation B Z) (s' : valuative_approximation B' Z)
    (s₂ : valuative_approximation B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => ArithmeticAlgebra.stage_bound_mono_1 (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, is_dependent_over_set Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ exists_int_eq_coordinate (by simpa using o) o, zero_is_dependent o]
  rw [w, forall_combined_iff, forall_combined_iff, forall_combined_iff] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, is_dependent_over_set (A 5 Z) (bound_succ_of_transfer B₂.e t (bound_succ_of_transfer e d d') j) := (forall_combined_iff _).2 ⟨fun j => scale_add 4 1 Z ▸ exists_local_modular_solution ((coordinate_row_pairing z).definable_vector_combination 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => commute_or_bounded_common_multiple ℂ b₂ t p.1 p.2) (fun p i => is_dependent_over_set_mono_1 (dependent_entry_of_approximation ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, block_diagonal_compatibility, reindex_apply, submatrix_apply]
      generalize (is_admissible_matrix.spe_100 g g).symm p.1 = p1
      generalize (is_admissible_matrix.spe_100 g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(complex_linear_combination_apply b a p1 p2).symm.subst (dot_singleton_coordinate z s.2.1.2.1.1 q.1.1 fun i => dependent_entry_of_approximation ρ s i _ _), zero_is_dependent (o.trans (l 1)),
        zero_is_dependent (o.trans (l 1)), (complex_linear_combination_apply b' a' p1 p2).symm.subst (dot_singleton_coordinate z s'.2.1.2.1.1 q.2.1 fun i => dependent_entry_of_approximation ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.common_multiple_map_injective (Matrix.ext fun p p' => (complex_linear_combination_apply _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (complex_linear_combination_apply _ _ _ _).symm⟩) j,
    (forall_combined_iff _).2 ⟨fun j => is_dependent_over_set_mono_1 (q.1.2 j) (l 5), fun j => is_dependent_over_set_mono_1 (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem SeparatingLevelCoordinates.height_bound_of_bounded_transition_matrix (h : SeparatingLevelCoordinates e e₂ b b' b₂ Λ) (a₀ : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (pow_100 : PolynomialMethods.valuation_reduction_principle F) (s₂ : HeightGrowthBounds E₂ Z)
    (s : HeightGrowthBounds B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.lie_subspace_compatible U y) (d : E₂.subalgebra_compatibility U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.subalgebra_compatibility (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := cont_diff_at_smul_fderiv_apply B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (pow_100 E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action t o).1
  obtain ⟨v, wed_100⟩ := ((x.count_le_succ_height_mul_pi E₂ _ _ o').2.1 N).1 (local_approximation_bound.matrix_condition_map t d)
  have sp : finite_index_span_condition _ (F (F Z) * N ^ 2) := InvariantSubmodule.pow_le_restrict_scalars wed_100 o' fun i => Submodule.subset_span ⟨(wed_100.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (pow_100 E₂ _ (height_growth_bounds_mono_1 s₂ (lt_growth_function transfer_invariant_valuation_predicate Z).le)).2.1 _ _ N v q o' wed_100 j i⟩
  obtain ⟨N', nb, exi_145⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (local_approximation_bound.int_mul_vec_cast_rat _ _).symm, fun i => bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (hA i) v⟩))).1 _
    (h.antilinear_part_eq.exists_spanning_field_generators (fun w => by rw [real_of_rat_int_matrix, h.exists_integral_commutator_expansion]) (h.mul_vec_mem_target a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.algebraic_adjoin_of_dimension_gap a₀.G.f.coefficient_norm_1 a₀.G.f.matrix_nondegenerate x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (Nat.zero_le 4) Z
    have z : ContainsSpecialLinear_1 (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (ArithmeticAlgebra.stage_bound_mono_1 u Z).trans (iterate_mono_3 transfer_invariant_valuation_predicate 4 Z)
    have : PolynomialMethods.K.ScaleDominates (det_102 z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : PolynomialMethods.K.ScaleDominates (det_102 z) N 0 := ⟨n.trans l⟩
    have : PolynomialMethods.K.ScaleDominates (det_102 z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : PolynomialMethods.K.ScaleDominates (det_102 z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : PolynomialMethods.K.ScaleDominates (det_102 z) (F (F Z)) 0 := ⟨iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 2) (by omega) Z⟩
    exact (bound_of_contains_special_linear z _).trans (((ArithmeticAlgebra.stage_bound_mono_1 (by omega) _).trans (transfer_invariant_valuation_predicate.le _)).trans (map_le_succ_iterate transfer_invariant_valuation_predicate le_rfl))
  convert local_approximation_bound.matrix_condition_map i exi_145 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (inv_height_bound_iff_mul_mem γ⁻¹), show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
theorem height_comparison_of_valuation_approximations (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (pow_100 : PolynomialMethods.valuation_reduction_principle F) (p : analytic_polynomial_principle e) (p₂ : analytic_polynomial_principle e₂) (s : valuative_approximation B Z) (s' : valuative_approximation B' Z)
    (s₂ : valuative_approximation B₂ Z) (t : HeightGrowthBounds E₂ Z) (G : RootCorootAxioms E₂.n) : ∃ U : RootCorootAxioms B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.lie_subspace_compatible G y → E₂.subalgebra_compatibility G N → ∃ N' ≤ F^[5] Z, B₂.E.subalgebra_compatibility U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), SmallRangeSequence (B := B₂) (𝔥, U) (polynomial_sum_bound x.1 x'.1, thi_100 e x.2 x'.2) ↔ LieFactorIsomorphism B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨b', ρ', m'⟩ := exists_differential_span_certificate_1 B'.real_bound_of_theta_relations
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_differential_span_certificate_1 B₂.real_bound_of_theta_relations
  obtain ⟨Λ, h⟩ := exists_separating_coordinates p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.height_bound_of_bounded_transition_matrix a x cont_diff_at_smul_fderiv_apply transfer_invariant_valuation_predicate pow_100 t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, dot_product_singleton_words⟩ := (is_admissible_matrix.LT.ComplexMatrices.block_sum_mem_iff _ _).1 u.1
  refine and_congr ((image_mem_iff_of_transform B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (image_mem_iff_of_transform B m1) (image_mem_iff_of_transform B' dot_product_singleton_words))).symm))
    (and_congr h.antilinear_part_eq.fg_adjoin_and_is_transcendence_basis ?_)
  rw [h.image_kernel_factorizations a.l m1 dot_product_singleton_words, ← real_of_rat_int_matrix]
  exact h.antilinear_part_eq.pow_mul_mem_of_span_mul_le

end ArithmeticMatrix.T
