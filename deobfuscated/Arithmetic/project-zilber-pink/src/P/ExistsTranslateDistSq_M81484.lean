module

public import P.ExistsDualCoordinateExpansion_M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasure_16
open MetricCone Had_100 EquivariantVectorCovectorFamily EquivariantPrimeFamilies
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
theorem exists_projective_frame_action {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem components_zero_mem (Y : EquivariantVectorCovectorFamily a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 l) (Y.change_box_modulus s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := elementary_transform_equivariance Y n
  have m : ∀ s k, large_parameter_bound_add (fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (Y.change_box_modulus s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [large_parameter_bound_add] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have mat_110 : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨mat_110 _ (hc.mem_of_tendsto t₀ ?_), mat_110 _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [inductive_mean_eq_scaled_sum]; exact hs _ _ (m _ _)
theorem nonnegative_halfspace_smul (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, c • z ∈ {z | 0 ≤ matrix_family_bilinear_form z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, bilinear_form_smul_left]; exact mul_nonneg c.coe_nonneg hz
theorem halfspace_add_mem (u : M.F) :
    ∀ z ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, ∀ w ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, z ⊞₂ w ∈ {z | 0 ≤ matrix_family_bilinear_form z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [matrix_family_pairing_comm u] using pairing_box_add_of_opposite u z w)
theorem bilinear_form_vanishes_on_box_change (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) {u : M.F}
    (h : ∀ s t, s ≠ t → matrix_family_bilinear_form u (X.F (g.1 (projective_line_vector_1 s))) + matrix_family_bilinear_form u (X.H (chart_action_reindex g (projective_functional t))) = 0) (s) :
    matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s)) = 0 := by
  have pair : ∀ s t, s ≠ t → matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s)) + matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (bilinear_add_nonpos_of_sum_zero (by rw [← shadow_map_add_pair, X.compatible_pair_of_ne_1 hst]; exact cone_map_zero _ _) u) ?_
    rw [box_action_formula, box_action_formula, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
    push_cast
    linarith [h s t hst, h t s hst.symm, pairing_box_add_of_opposite u (X.F (g.1 (projective_line_vector_1 s))) (X.H (chart_action_reindex g (projective_functional s))),
      pairing_box_add_of_opposite u (X.F (g.1 (projective_line_vector_1 t))) (X.H (chart_action_reindex g (projective_functional t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem exists_translate_dist_sq (g : residue_linear_subgroup p) {n : ℕ} (hn : ∀ i < n, chart_action_reindex g (indexed_coordinate_functional p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, chart_action_reindex (g * residue_elementary_transform p 1 l) (projective_functional s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((residue_linear_subgroup.eventually_fixed_coordinate_functional g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 1 l) (indexed_coordinate_functional p 0)) (e p i) = 0 := by
    rw [residue_elementary_transform, chart_action_perm, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 1 l) (indexed_coordinate_functional p 1)) (e p i) = 0 := by
    rw [residue_elementary_transform, chart_action_perm, Equiv.swap_apply_left, hg, coordinate_functional_apply_basis]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 1 l) (projective_functional s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [projective_functional, chart_action_reindex, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : AdmissibleActionHom a b)
theorem adjoint_map_injective : Function.Injective i.adjoint_sub_eq_smul_imaginary_unit := (induced_map_isometry _ _).injective
theorem adjoint_mem_range {z : N.F} (h : z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) (g : residue_linear_subgroup p) :
    b.adjoint_sub_eq_smul_imaginary_unit g z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.adjoint_sub_eq_smul_imaginary_unit g x, i.map_action_1 g x⟩
theorem is_closed_embedding_range : IsClosed (Set.range i.adjoint_sub_eq_smul_imaginary_unit) :=
  (induced_map_isometry _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_embedding_range (c : ℝ≥0) : ∀ z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, c • z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, map_cone_smul _ _ c x⟩
theorem add_mem_embedding_range : ∀ z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, ∀ w ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, z ⊞₂ w ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, map_binary_sum _ _ x y⟩
variable {Y : EquivariantVectorCovectorFamily b} (hf : Y.f 0 ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) (hh : Y.h 0 ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit)
include hf in
theorem vector_value_mem_range {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : Y.F v ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨j, hj : indexed_coordinate_functional p j v ≠ 0⟩ := Finsupp.ne_iff.1 wed_100
  obtain ⟨g, hg, -⟩ := exists_projective_frame_action (coordinate_functional_condition j) hj
  have := adjoint_mem_range i hf g
  rwa [Y.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), hg, Y.map_smul_of_ne_zero _ _ (inv_ne_zero hj)] at this
include hh in
theorem chart_value_mem_range {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : Y.H φ ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨v, wed_100⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_projective_frame_action hφ (d := v) wed_100
  have := adjoint_mem_range i hh g
  rw [Y.dual_equivariant g _ (coordinate_functional_condition 0)] at this
  exact hg ▸ this
include hf hh in
theorem inverse_residue_equivariance :
    ResidueActionEquivariance a (fun v => Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.F v)) fun φ => Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.adjoint_sub_eq_smul_imaginary_unit (Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.F v)) = Y.F v :=
    fun wed_100 => Function.invFun_eq (vector_value_mem_range i hf wed_100)
  have H' : ∀ {φ}, etale_chart_condition p φ → i.adjoint_sub_eq_smul_imaginary_unit (Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (chart_value_mem_range i hh hφ)
  have h_loc_20220 : ∀ x y, matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _
  have card_mul_pow_le_1 : ∀ x y, i.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = i.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ i.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ _
  have mean' : ∀ x, (i.adjoint_sub_eq_smul_imaginary_unit x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := cone_map_preserves_coordinate _ _
  have compatible_pair_of_eval_ne_zero : ∀ {x y}, Mri_100.compatible_ring_filtrations (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) → Mri_100.compatible_ring_filtrations x y := (compatible_pair_map_iff _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
  have s₂ : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by
    rw [← basis_eq_coordinate_functional, ← basis_eq_coordinate_functional, ← chart_of_coordinates_add]; exact etale_chart_of_ne_zero e₂
  refine
    { equivariant_on_nonzero := fun g v wed_100 => adjoint_map_injective i (by
        rw [i.map_action_1, F' wed_100, F' (g.1.map_ne_zero_iff.2 wed_100), Y.equivariant_on_nonzero g v wed_100])
      dual_equivariant := fun g φ hφ => adjoint_map_injective i (by rw [i.map_action_1, H' hφ, H' (hφ.chart_action_reindex g), Y.dual_equivariant g φ hφ])
      map_smul_of_ne_zero := fun c v hc => by simp only [Y.map_smul_of_ne_zero c v hc]
      h_smul := fun c φ hc => by simp only [Y.h_smul c φ hc]
      mean := (mean' _).symm.trans ?_
      adj_100 := compatible_pair_of_eval_ne_zero ?_
      residue_eq := (h_loc_20220 _ _).symm.trans ?_
      prime_measure_compatibility := (h_loc_20220 _ _).symm.trans ?_
      residue_identity := (h_loc_20220 _ _).symm.trans ?_
      add_independent_shear_invariant := adjoint_map_injective i ?_
      index_injectivity := adjoint_map_injective i ?_ }
  all_goals simp only [card_mul_pow_le_1, F' (exponent_ne_zero_1 0), F' (exponent_ne_zero_1 1), F' e₂, H' (coordinate_functional_condition 0),
    H' (coordinate_functional_condition 1), H' s₂, Y.mean, Y.adj_100, Y.residue_eq, Y.prime_measure_compatibility, Y.residue_identity, Y.add_independent_shear_invariant, Y.index_injectivity]
end Descent
theorem exists_equivariant_coordinate_lift (i : AdmissibleActionHom a b) {Y : EquivariantVectorCovectorFamily b} (h : ∀ s, Y.change_box_modulus s ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) :
    ∃ Z : EquivariantVectorCovectorFamily a, (Z.coordinate_le_of_le i).Eqv Y := by
  obtain ⟨hf, hh⟩ := components_zero_mem Y (is_closed_embedding_range i) (smul_mem_embedding_range i) (add_mem_embedding_range i) 0
    fun _ _ s => adjoint_mem_range i (h s) _
  exact ⟨(inverse_residue_equivariance i hf hh).exists_marked_curve_family, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end Ari_102.PrimeLocalAnalysis.PrimeMeasure_16
