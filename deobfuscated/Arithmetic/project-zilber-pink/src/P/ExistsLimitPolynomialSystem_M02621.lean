import P.ExistsUniformValuationBoundOfIsAlgebra_M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Module finite_scale_index.L
variable {n m : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {D F : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n}

theorem WeightedIrreducibilityBounds.reindex_bounded_family (i : complex_coordinate_condition m ℚ →ₗ[ℚ] complex_coordinate_condition n ℚ) (p : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    WeightedIrreducibilityBounds L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem WeightedIrreducibilityBounds.hom {ι π} (s : WeightedIrreducibilityBounds D.L F.L ι π) (e : exists_positive_trace_ratio π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.proj_comp_smul_add, fun y a => by
  have := maps_to_substitution_relations (fun _ => (s.derivation_valuation_bound_mono ℝ).field_range_le_of_ratios_generate) a
  rwa [show minpoly_eq_of_monic_irreducible ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def is_lie_invariant (U : RootCorootAxioms D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem is_lie_invariant.tendsto_of_completion_fixed (h : is_lie_invariant D U) : ∃ W, is_lie_invariant D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (scaled_mul_mem_filtration D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (scaled_mul_mem_filtration D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((ad_skew_adjoint x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply'] at a
  · by_contra z
    have i := ad_mem_of_rational_generators (L := D.L) (U := ⊤) (V := U) (W := derivation_residue_set U) (fun x _ y a => rational_cast_mem_real_span (h x y a)) D.y₀ mem_derivation_residue_set_top
    have t : affine_map_intertwines D.L D.y₀ *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U := by
      rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (rational_cast_mem_real_span a) (Submodule.smul_mem _ _ (i _ (i _ (rational_cast_mem_real_span a))))
    have k := mul_vec_mem_of_generators (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field x))).2 (fun u c => by
      have : (((u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', scaled_pairing_comm, ← this]
      simp [scaled_mul_mem_filtration, cartier_operator_of_perfect_field, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := cartier_operator_of_perfect_field x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem is_lie_invariant.exists_limit_polynomial_system (h : is_lie_invariant D U) (h' : is_lie_invariant D W) (c : IsCompl U W) : ∃ (F : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    WeightedIrreducibilityBounds D.L F.L ι π ∧ exists_positive_trace_ratio π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := exists_integral_lie_bracket_model (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [ad_add_3, add_mulVec])) (fun x y z => Subtype.ext (by simp [ad_smul_of_comm_ring, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (ad_mul_vec_eq_neg_swap _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (exists_section_derivative_matrix _ _ _))
  let q := U.projectionOnto W c
  have bracket_quadratic_form_le : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have definable_formula_exists_arrays : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, bracket_quadratic_form_le, definable_formula_exists_arrays w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : WeightedIrreducibilityBounds D.L L' _ _ := WeightedIrreducibilityBounds.reindex_bounded_family (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [bracket_quadratic_form_le]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := definable_formula_exists_arrays _ (by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, bracket_quadratic_form_le, definable_formula_exists_arrays w a, add_zero, ad_add_3, add_mulVec, this]
      rw [z]
      exact congrArg e (bracket_quadratic_form_le ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.derivation_valuation_bound_mono ℝ).field_range_le_of_ratios_generate D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [bracket_quadratic_form_le ⟨x, a⟩]
  · simp [definable_formula_exists_arrays x a]
  · exact (e.symm x).2

theorem eq_zero_of_basepoint_zero (hc : Lie.bounded_convex_lie_chart_laws) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem exists_surjective_lie_charts (hc : Lie.bounded_convex_lie_chart_laws) (N : ℕ) : ∀ D : IsHypersurfacePresentation, D.n = N → ∃ S : Set (Σ F : IsHypersurfacePresentation, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.Isn_100 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [eq_zero_of_basepoint_zero hc z a, ad_zero_2, zero_mulVec]⟩
  by_cases s : Lie.Isn_100 D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : transform_compatible D.n ℚ).map _ = _ from trace_ratio_one, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : is_lie_invariant D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.tendsto_of_completion_fixed
  have key : ∀ U W, is_lie_invariant D U → is_lie_invariant D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : IsHypersurfacePresentation, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.Isn_100 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.exists_limit_polynomial_system i' c
    obtain ⟨S, x1, deformed_anticommutator, cubic_parameter_bound⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := deformed_anticommutator p hp
      refine ⟨mixed_anticommutator_eq_scaled_delta, y2, ⟨s.proj_comp_smul_add.mul h_le_4472.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change exists_positive_trace_ratio (p.2 * π) *ᵥ y ∈ _
        rw [matrix_transform_mul_1, ← mulVec_mulVec]
        exact h_le_4472.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := distinguished_value_2 x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.wei_100]⟩
    · have := cubic_parameter_bound (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * exists_positive_trace_ratio ι = exists_positive_trace_ratio ι * ad F.L ℝ (exists_positive_trace_ratio π *ᵥ y) := (s.derivation_valuation_bound_mono ℝ).definable_formula_forall_of_reindex y
      rw [← a u hu, ← lifted_matrix_mul_vec, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, deformed_anticommutator, cubic_parameter_bound⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union mixed_anticommutator_eq_scaled_delta, fun p a => a.elim (deformed_anticommutator p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [perfect_field_map_add, mulVec_add, cubic_parameter_bound u hu w hw (fun p k => a p (.inl k)) y b,
    h_le_4472 w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem exists_approx_of_decomposition_invariant (hc : Lie.bounded_convex_lie_chart_laws) : polynomial_method_hypothesis := fun D => by
  obtain ⟨S, a, b, c⟩ := exists_surjective_lie_charts hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure LieDirectSumDecomposition (D : IsHypersurfacePresentation) (F : Fin m → IsHypersurfacePresentation) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  cont_diff_at_smul_fderiv_apply : ∀ j, WeightedIrreducibilityBounds D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  mul_vec_eq_zero_iff_of_intertwining : ∀ i j, j ≠ i → π i * ι j = 0
  frame_residual : ∀ j, exists_positive_trace_ratio (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem projection_sum_inclusions (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, complex_coordinate_condition (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem shifted_gaussian_sum_le (e : ∑ j, ι j * π j = 1) (y : complex_coordinate_condition n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem joint_projections_injective (e : ∑ j, ι j * π j = 1) {x y : complex_coordinate_condition n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← shifted_gaussian_sum_le e x, ← shifted_gaussian_sum_le e y]; simp only [h]
theorem matrix_eq_of_projections_eq (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => joint_projections_injective e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem exists_lie_direct_sum_decomposition (F : Fin m → IsHypersurfacePresentation) : ∃ D ι π, LieDirectSumDecomposition D F ι π := by
  obtain ⟨L, e, he⟩ := exists_integral_lie_bracket_model (V := ∀ j, complex_coordinate_condition (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [ad_add_3, add_mulVec]) (fun x y z => funext fun j => by simp [ad_smul_of_comm_ring, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => ad_mul_vec_eq_neg_swap _ _) fun x y z => funext fun j => sub_eq_of_eq_add (exists_section_derivative_matrix _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => complex_coordinate_condition (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => complex_coordinate_condition (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, WeightedIrreducibilityBounds L (F j).L (ι j) (π j) := fun j => WeightedIrreducibilityBounds.reindex_bounded_family _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, ad_zero_2]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := projection_sum_inclusions (fun j => ((s j).derivation_valuation_bound_mono ℝ).one) (fun i j d => by rw [← map_rational_matrix_mul_1, o i j d, matrix_lift_zero]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, coordinate_bound_of_resolution (fun j => (s j).derivation_valuation_bound_mono ℝ) (by simp only [← map_rational_matrix_mul_1, ← polynomial_map_sum, t, matrix_invariant_one]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end finite_scale_index.Top.U
