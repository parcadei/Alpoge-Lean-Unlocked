import P.NaturalScalarFamilyCondition_M31695
import P.FiniteVariableFamily_M16108

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma to_complex_mul {G : ℕ} (A B : upper_half_plane_relation G ℚ) : is_admissible_matrix.toC (A * B) = is_admissible_matrix.toC A * is_admissible_matrix.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma complexify_sub {G : ℕ} (A B : upper_half_plane_relation G ℚ) : is_admissible_matrix.toC (A - B) = is_admissible_matrix.toC A - is_admissible_matrix.toC B := by ext i j; simp [is_admissible_matrix.toC]
lemma place_specialization_of_lie_mem {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, PlaceSpecialization A) {X : upper_half_plane_relation G ℂ} (hX : X ∈ exists_uniform_bound_of_small_sq_integral 𝔩) : PlaceSpecialization X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [PlaceSpecialization]
  | add x y _ _ a b => unfold PlaceSpecialization at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold PlaceSpecialization at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : ComplexMatrixIdentities)
include l
lemma theta_elimination_iff {A : upper_half_plane_relation (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : upper_half_plane_relation (g + r) ℚ | rational_block_condition A} ↔ rational_block_condition A := by
  obtain ⟨𝔭, h, -⟩ := (l.module_condition_1 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma rational_block_condition_sup {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, rational_block_condition A) (b : ∀ A ∈ 𝔨, rational_block_condition A) : ∀ A ∈ 𝔩 ⊔ 𝔨, rational_block_condition A := fun _ h =>
  (theta_elimination_iff l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (theta_elimination_iff l).2 (a A x)) fun A x => (theta_elimination_iff l).2 (b A x)) h)
lemma witt_lift_le_arithmetic_lift {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift 𝔲 T) T ∧ witt_lie_lift 𝔲 T ≤ arithmetic_lie_lift 𝔲 T :=
  have a := (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : witt_lie_lift 𝔲 T ≤ arithmetic_lie_lift 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (theta_elimination_iff l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (theta_elimination_iff l).1 x.2, le⟩
lemma analytic_sequence_witt_lift {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (arithmetic_lie_lift 𝔲 T) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T := by
  have a := (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := witt_lift_le_arithmetic_lift l hu hT
  refine ((l.analytic_continuity_2 g r _ T (b.exists_spanning_field_generators l)).2.2.2.1 _ (a.exists_spanning_field_generators l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T := (((l.analytic_matrix_condition_20 g r T hT).2.1 _).2 rfl).1
  have e : derivation_to_triples T = (stacked_period_matrix T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [stacked_period_matrix, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [derivation_to_triples]
  have L : derivation_to_triples T * transfer_invariant_valuation_predicate T = -(I • derivation_to_triples T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (place_specialization_of_lie_mem (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ exists_uniform_bound_of_small_sq_integral (witt_lie_lift 𝔲 T), derivation_to_triples T * (is_admissible_matrix.toC A * X - X * is_admissible_matrix.toC A) * stacked_period_matrix T ∈ eval_eq_sum_of_degree_cover (witt_lie_lift 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← to_complex_mul, ← to_complex_mul, ← complexify_sub]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (transfer_invariant_valuation_predicate T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma lie_le_block_normalizer (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, rational_block_condition A) : 𝔩 ≤ (bounded_doubled_coordinates g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, -⟩ := l.scalar_field_condition g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (dot_product_singleton_words ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (ad_cube_apply_eq_ad_apply 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [PlaceSpecialization])]
  exact (ad_cube_apply_eq_ad_apply 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [bilinear_operation_bound]⟩
lemma analytic_sequence_of_orthogonal_splitting {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {T : WittCoordinateLift (g + r)} {𝔩 : Lie (g + r)} (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T)
    (s : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T) : is_admissible_matrix.lie_subspace_compatible (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) T ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T ∧
      (¬ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T → Module.finrank ℚ 𝔲 < is_admissible_matrix.dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.module_condition_1 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.analytic_continuity_2 g r _ T h).2.2.2.1 _ (a.exists_spanning_field_generators l)).1
  obtain ⟨n1, e1⟩ := ((l.analytic_continuity_2 g r _ T n).2.2.2.1 _ h).2.2.2.2 (lie_le_block_normalizer l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.analytic_continuity_2 g r _ T n).2.2.2.1 _ i).2.2.2.2 (lie_le_block_normalizer l 𝔲 i.2.1)
  have spe_100 := compatible_lie_subspaces l h (a.exists_spanning_field_generators l) s
  have finite_prime_condition_of_max_valuation_diff := dyadic_bound_mono (show bounded_doubled_coordinates g 𝔲 ⊔ 𝔩 ⊓ witt_lie_lift 𝔲 T ≤ (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) ⊓ witt_lie_lift 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have integral_polynomial_hypothesis_of_aux_conditions := dyadic_bound_mono (show bounded_doubled_coordinates g 𝔲 ⊓ (𝔩 ⊓ witt_lie_lift 𝔲 T) ≤ bounded_doubled_coordinates g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.analytic_continuity_2 g r _ T n1).2.2.2.1 _ (a.exists_spanning_field_generators l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.analytic_continuity_2 g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma analytic_sequence_witt_lift_prime {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {p T : WittCoordinateLift (g + r)} (hp : p ∈ theta_coordinate_value_pow_four_transform g r) (h : T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p) :
    is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p := by
  have a := (((l.module_condition_1 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.module_condition_1 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_right p h)
  have b' := b.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : witt_lie_lift 𝔲 T = witt_lie_lift 𝔲 p := le_antisymm (sup_le (a'.transform_subobject_le_lie l) le_sup_right) (sup_le (b'.transform_subobject_le_lie l) le_sup_right)
  rw [e, a.chart_fiber_eq a']
lemma polynomial_expression_sup_bound (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, rational_block_condition A) → PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ A ∈ bounded_doubled_coordinates g 𝔲, exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.group_field_condition g r).1 ℚ).1 _).1 ((l.group_field_condition g r).2.2.1 γ hγ).1
    have := (((l.group_field_condition g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PlaceSpecialization])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← germ_value_mul, mul_inv_cancel, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bilinear_operation_bound]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.coordinate_polynomial_5 g r).1 (bounded_doubled_coordinates g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have galois_valuation_estimate := lie_le_block_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (bounded_doubled_coordinates g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((bounded_doubled_coordinates g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (galois_valuation_estimate hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (galois_valuation_estimate hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : bounded_doubled_coordinates g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := bounded_doubled_coordinates g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma reduced_period_matrix_mono {c c' : ℝ} {τ : WittCoordinateLift g} (h : Med_100 c τ) (hc : c' ≤ c) (c0 : 0 < c') : Med_100 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem ranked_value_space_of_polynomial_relations (q : SiegelGeometry.weighted_degree_sequence_condition.local_valuation_bound_1) (go : analytic_number_field_condition_1) (lc : uniform_height_bound_condition_2) : RankedValueSpace := by
  have one : ∀ G, ThresholdIndexedPath fun M => ∃ c 𝒯, Num_100 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ SiegelGeometry.weighted_degree_sequence_condition.finite_witness_condition U := fun G =>
    ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (reduced_period_matrix_mono x e c0)⟩ }, h.low, h.exists_independent_descent⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => reduced_period_matrix_mono y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (reduced_period_matrix_mono x e h.red.1)⟩, h.exists_independent_descent⟩, hq⟩
  intro g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : ThresholdIndexedPath (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end is_admissible_matrix.galois_equivariant_correspondence_growth
