import P.ExistsIntegralCommutatorExpansion_M24307

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset finite_scale_index.L
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData RationalLieEmbedding com_124 eval_comp_const com_120 EquivariantThetaMap)
open polynomial_differentiation_condition_1.A is_adjoint_weight_basis is_adjoint_weight_basis.Int_101
open is_adjoint_weight_basis.int_102 hiding M
variable {D H H' : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a f : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : complex_coordinate_condition D.n ℝ} {y : complex_coordinate_condition H.n ℝ} {l α : transform_compatible D.n ℚ}
theorem rho_single (i : Fin D.n) : rho_sq_eq ρ (Pi.single i 1) = ρ i := by simp [rho_sq_eq]
theorem valuation_aeval_eq_sup_coeff : IndependentResidueFamily (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [IndependentResidueFamily, one_mulVec, rho_single]
theorem eval_complexified_matrix_mul_vec (x : complex_coordinate_condition H.n ℚ) : eval_comp_const ρ (com_124 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (rho_sq_eq ρ (φ *ᵥ x)) := (sum_mul_vec_smul _).trans (by
  rw [show rho_sq_eq ρ (φ *ᵥ x) = _ from sum_mul_vec_smul (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, integral_conjugation_bound])
theorem exi_121 {X : transform_compatible m ℂ} : X ∈ com_120 ρ a φ ↔ ∀ s ∈ IndependentResidueFamily ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => eval_complexified_matrix_mul_vec (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, sum_lifted_coordinates_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem add_le_pow_add_succ (x : complex_coordinate_condition H.n ℚ) : rho_sq_eq ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ) :=
  sum_lifted_coordinates_mem (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem centralizer_commute_image (h : f ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a φ)) (x : complex_coordinate_condition H.n ℚ) : Commute f (rho_sq_eq ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (add_le_pow_add_succ x) fun s k => (h s k).symm
theorem representation_mem_of_pair (p : Pair D m ρ ψ a z t e) (x : complex_coordinate_condition D.n ℚ) : rho_sq_eq ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem exists_map_of_commuting_action (d : ModularDivisibilityData ρ ψ a y₀ z t e) (k : AlgebraicCoordinateData ρ ψ z y₀) (u : NaturalMatrixEmbedding H D φ c) (hy : exists_positive_trace_ratio φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ com_120 ρ a φ, b * com_124 f = com_124 f * b) (U : EquivariantThetaMap ρ ψ a (exists_positive_trace_ratio φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, NondegenerateThetaFrame ψ a f (Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ)) (Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a (φ * φ'))) ![LinearMap.range (rho_sq_eq ρ),
      LinearMap.range (rho_sq_eq ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ y + c))) ∧
    ∀ x, rho_sq_eq ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := exists_local_automorphic_expansion p
  have shifted_commutator_sandwich_eq_zero := algebraic_coordinates_of_mem p d.cut.exists_limit_polynomial_system.2.2.2 k hy
  have le : ∀ {H : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => representation_mem_of_pair p _))
  have n1 := nondegenerate_adjoin_frame p (identity_matrix_embedding d.cut.exists_limit_polynomial_system.1) (y := y₀) (by simpa [trace_ratio_one] using d.cut.exists_limit_polynomial_system.2.2.2) (by simpa [trace_ratio_one] using k)
  have congruent_up_to_unit_transfer : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (IndependentResidueFamily (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.congruent_up_to_unit_transfer b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (valuation_aeval_eq_sup_coeff.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (IndependentResidueFamily (H := D) ρ a 1) := le_antisymm (fun x r => mem_of_mem_bicommutant n1 fun b s => commute_of_mem_adjoin (Commute.symm r) (congruent_up_to_unit_transfer b s)) le
  have cm : ∀ {H : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a φ) ↔ com_124 b ∈ com_120 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map up_injective_2⟩).trans exi_121.symm
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ {b}, f * b * f = b → com_124 f * com_124 b * com_124 f = com_124 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [matrix_coordinate_polynomial_of_nondegenerate s, show ∀ v, eval_comp_const ρ (block_mem_lie_algebra_iff v) = Complex.ofRealHom.mapMatrix (real_linear_combination ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [eval_comp_const, real_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply, block_mem_lie_algebra_iff, bifiltration_and_deriv_compatibility_of_over, com_124], ← show _ = com_124 b from map_matrix_up Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have definable_polynomial_system := cm.2 U.clear_denominators_of_polynomial_relation.2.2.1
  refine ⟨⟨Ψ, ⟨sk, conjugation_eq_neg p, d.pair.2, fun b r => ⟨congruent_up_to_unit_transfer b (hS ▸ r), exists_bounded_conjugate_fields p.cm.2.2.2.1 (congruent_up_to_unit_transfer b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, nondegenerate_adjoin_frame p u hy shifted_commutator_sandwich_eq_zero, fun b r => ⟨?_,
    (Commute.of_map up_injective_2 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.clear_denominators_of_polynomial_relation.1, sk.iff.2 U.clear_denominators_of_polynomial_relation.2.1, definable_polynomial_system⟩, fun b r s k =>
    sk.adjoint_commutator_estimate ?_ (r s k), fun b r s exi_122 => ?_, fun g g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration => ?_⟩, valuation_aeval_eq_sup_coeff (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.clear_denominators_of_polynomial_relation.2.2.2 (fun i => x i) (by simpa only [eval_complexified_matrix_mul_vec, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact representation_mem_of_pair p _
  · rintro _ ⟨x, rfl⟩; exact representation_mem_of_pair p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ add_le_pow_add_succ (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [conjugation_eq_neg p, adjoint_representation_eq_neg p _]
  · have := zero_free_polydisc_iff_ring_bifiltration p shifted_commutator_sandwich_eq_zero _ (commute_real_coordinate_matrix p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [coefficient_map_upper_block, ← map_mul, trace_up] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => exi_122 (up_injective_2 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := hΨ g _ rfl (sk.exists_universal_support_polynomial.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (com_124 f, com_124 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (com_124 f, com_124 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (lift_compatibility_of_intertwining _ (mul_mem (mul_mem definable_polynomial_system r) definable_polynomial_system) (by simp only [← mul_assoc, U.clear_denominators_of_polynomial_relation.1, mul_assoc _ f f])).eq)
    (mem_span_centralizer_of_commute (exi_121.1 r))) level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  refine ⟨h1, h2, sk.exists_universal_support_polynomial.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (com_124 1 *ᵥ fun i => x i)
    rw [eval_complexified_matrix_mul_vec, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rho_single i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := abv_100 fun i => x i
  rw [eval_complexified_matrix_mul_vec] at r
  exact ⟨_, sum_lifted_coordinates_mem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem linear_combination_intertwine (p : Pair D m ρ ψ a z t e) {h : transform_compatible D.n ℝ} {A : transform_compatible m ℝ} (u : Lift ρ ψ a h A) :
    coefficient_bound_of_algebraic_independence ψ A * A = 1 ∧ A * coefficient_bound_of_algebraic_independence ψ A = 1 ∧ ∀ v, A * real_linear_combination ρ v * coefficient_bound_of_algebraic_independence ψ A = real_linear_combination ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((exists_local_automorphic_expansion p).exists_universal_support_polynomial.1 u.1)
  ⟨(exists_local_automorphic_expansion p).exists_universal_support_polynomial.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem commute_conj_iff {A A' x y : transform_compatible m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem trace_minimizer_condition (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.OrderedFamilyIso D α) (h : l * α = α * t i) {A : transform_compatible m ℝ} (u : Lift ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) A)
    (v : complex_coordinate_condition D.n ℝ) : exists_positive_trace_ratio l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * coefficient_bound_of_algebraic_independence ψ A) (real_linear_combination ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, bifiltration_and_deriv_compatibility_of_over α *ᵥ w = v := ⟨_, (exists_graded_family_model b).symm.matrix_evaluations_eq_on_domain v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (linear_combination_intertwine p u).2.2, commute_conj_iff (linear_combination_intertwine p u).1, aeval_preserves_congruence (show exists_positive_trace_ratio l * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * exists_positive_trace_ratio (t i) from (matrix_transform_mul_1 l α).symm.trans (h ▸ matrix_transform_mul_1 _ _))]
  refine (Function.LeftInverse.injective (exists_graded_family_model b).matrix_evaluations_eq_on_domain).eq_iff.trans ⟨fun r => (mul_vec_mem_of_generators (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (minor_function_space _).toSubmodule.comap (real_linear_combination ρ))).2 (fun x s => show Commute _ (real_linear_combination ρ (cartier_operator_of_perfect_field x)) from up_real_rational_coordinates (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (mem_real_span_of_rational_duals.2 fun g => (linear_map_comp_rat_mul_vec g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    mem_of_contains_commuting_generators (S := {e i}) (W := LinearMap.eqLocus (exists_positive_trace_ratio (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (lifted_matrix_mul_vec _ x).trans (congrArg cartier_operator_of_perfect_field ((k x).2 (s _ rfl).symm))⟩
theorem commute_of_involution_fixed_space {g g' L : transform_compatible D.n ℝ} (h : SurjectiveParabolicLieEndomorphism D.L g) (i : g * g' = 1) (k : SurjectiveParabolicLieEndomorphism D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [aeval_preserves_congruence (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have shifted_commutator_sandwich_eq_zero : Lᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * L := by rw [← congrArg (· * L) (k.scaled_mul_mem_filtration j), mul_assoc, j, mul_one]
  have mul_106 : g'ᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.exi_104 i).scaled_mul_mem_filtration (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine eq_of_nsmul_eq_of_pos two_pos (((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * scaled_mul_mem_filtration D.L ℝ - scaled_mul_mem_filtration D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * shifted_commutator_sandwich_eq_zero - (1 + Lᵀ) * mul_106 * (L - 1) - shifted_commutator_sandwich_eq_zero * g * (L - 1)
theorem NaturalMatrixEmbedding.exists_residue_specialization (u : NaturalMatrixEmbedding H D φ c) {g : transform_compatible D.n ℝ} (h : SurjectiveParabolicLieEndomorphism D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, exists_positive_trace_ratio φ *ᵥ w = g *ᵥ exists_positive_trace_ratio φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : complex_coordinate_condition H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (exists_positive_trace_ratio φ *ᵥ x + c) = exists_positive_trace_ratio φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((exists_positive_trace_ratio φ *ᵥ · + c) '' H.X) = (exists_positive_trace_ratio φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := aeval_preserves_congruence (show exists_positive_trace_ratio φ * (of w)ᵀ = g * exists_positive_trace_ratio φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : SurjectiveParabolicLieEndomorphism H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.exists_integral_commutator_expansion]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (exists_positive_trace_ratio φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => analytic_matrix_data.MatrixNorms.completion_limit_of_lie_relations m j p p') fun v r => ⟨g'' *ᵥ v,
    analytic_matrix_data.MatrixNorms.completion_limit_of_lie_relations (m.exi_104 j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem coeff_mul_sub_extremes_mem {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem derivation_eq_on_transcendence_basis {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : rational_matrix_bound_2 N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, k⟩ := projection_denominator_iff.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨tendsto_inv_pow_at_top_zero, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem homogeneous_frobenius_lift {q : ℕ} (h : ∃ y : transform_compatible m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem projective_line_zero_count {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (rho_sq_eq ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (rho_sq_eq ρ), ← smul_mulVec, ← h]
  simpa only [rho_sq_eq, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : transform_compatible m ℝ} (h : polynomial_base ψ)
include h
theorem trace_comparison_after_multiplication (p : ZeroFreePolydisc ψ J) (e1 : E * E = E) (e2 : coefficient_bound_of_algebraic_independence ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (coefficient_bound_of_algebraic_independence ψ (k * E) * (k * E)).trace ≤ (coefficient_bound_of_algebraic_independence ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : coefficient_bound_of_algebraic_independence ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : coefficient_bound_of_algebraic_independence ψ E = E)
include g1 g2 e2
theorem pow_mul_pow_mem : g * E = E * g := by
  have := congrArg (coefficient_bound_of_algebraic_independence ψ) (show coefficient_bound_of_algebraic_independence ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.exists_continuous_polynomial_divided_difference, map_sub, h.tendsto_of_flat_valuation_transfer, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (lift_compatibility_of_intertwining : g * (J * E) = J' * E * g) (shifted_commutator_sandwich_eq_zero : k * E = k) (mul_106 : E * k = k) (c' : Commute J' k)
include b lift_compatibility_of_intertwining shifted_commutator_sandwich_eq_zero mul_106 c'
theorem eval_complexity_bound : Commute J (coefficient_bound_of_algebraic_independence ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := pow_mul_pow_mem h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : coefficient_bound_of_algebraic_independence ψ g * k = E * coefficient_bound_of_algebraic_independence ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, mul_106]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + lift_compatibility_of_intertwining * coefficient_bound_of_algebraic_independence ψ g * k * g + J' * E * i * k * g + J' * mul_106 * g - J' * shifted_commutator_sandwich_eq_zero * g +
    c'.eq * E * g - k * lift_compatibility_of_intertwining + k * g * b.eq + k * s * J + shifted_commutator_sandwich_eq_zero * g * J - i * k * g * J
theorem valuation_matrix_approximation (p : ZeroFreePolydisc ψ J) (c : Commute J k) {q N : ℕ} (is_compatible_lie_extension : 0 < N) (derivative_transformed_section : ∀ x ∈ Λ m, q • coefficient_bound_of_algebraic_independence ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (coefficient_bound_of_algebraic_independence ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have h_mem_496 : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := commuting_period_relation h p c (eval_complexity_bound h g1 g2 e2 b lift_compatibility_of_intertwining shifted_commutator_sandwich_eq_zero mul_106 c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.exists_continuous_polynomial_divided_difference, mul_assoc, trace_mul_comm (coefficient_bound_of_algebraic_independence ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • coefficient_bound_of_algebraic_independence ψ (q • k) * (q • coefficient_bound_of_algebraic_independence ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (derivative_transformed_section _ hk) (add_mem (mul_mem (mul_mem (derivative_transformed_section _ hu) hk) h_mem_496) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ is_compatible_lie_extension))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (coefficient_bound_of_algebraic_independence ψ) eg, map_add, h.tendsto_of_flat_valuation_transfer, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end finite_scale_index.PolynomialMatrixIntegrals
