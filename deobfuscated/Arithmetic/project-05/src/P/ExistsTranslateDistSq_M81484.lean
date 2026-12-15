module

public import P.ExistsDualCoordinateExpansion_M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasure_16
open MetricCone Had_100 EquivariantVectorCovectorFamily EquivariantPrimeFamilies
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}

theorem exists_projective_frame_action {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem components_zero_mem (Y : EquivariantVectorCovectorFamily a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 l) (Y.change_box_modulus s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (inductive_mean fun l => a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) (Y.change_box_modulus s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have mat_110 := hc.mem_of_tendsto hz (.of_forall fun k =>
      inductive_mean_pair_mem (admissible_of_smul_and_midpoint hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ mat_110
  exact ⟨lim _ _ (Y.elementary_transform_equivariance n).1, lim _ _ (Y.elementary_transform_equivariance n).2⟩

theorem nonnegative_halfspace_smul (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, c • z ∈ {z | 0 ≤ matrix_family_bilinear_form z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, bilinear_form_smul_left]
  exact mul_nonneg c.2 hz
theorem halfspace_add_mem (u : M.F) : ∀ z ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, ∀ w ∈ {z | 0 ≤ matrix_family_bilinear_form z u}, z ⊞₂ w ∈ {z | 0 ≤ matrix_family_bilinear_form z u} :=
  fun _ hz _ hw => cone_add_mem (nonempty_closed_convex_halfspace u).2 (nonnegative_halfspace_smul u) hz hw

theorem bilinear_form_vanishes_on_box_change (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) {u : M.F}
    (h : ∀ s t, s ≠ t → matrix_family_bilinear_form u (X.F (g.1 (projective_line_vector_1 s))) + matrix_family_bilinear_form u (X.H (chart_action_reindex g (projective_functional t))) = 0) (s) :
    matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s)) = 0 := by
  have pair : ∀ s t, s ≠ t → matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s)) + matrix_family_bilinear_form u (a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus t)) = 0 := fun s t hst => by
    refine le_antisymm (Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform ((compatible_pair_map_iff _ _).2 (X.compatible_pair_of_ne_1 hst)) u) ?_
    rw [box_action_formula, box_action_formula, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, pairing_box_add_of_opposite u (X.F (g.1 (projective_line_vector_1 s))) (X.H (chart_action_reindex g (projective_functional s))),
      pairing_box_add_of_opposite u (X.F (g.1 (projective_line_vector_1 t))) (X.H (chart_action_reindex g (projective_functional t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem exists_translate_dist_sq (g : residue_linear_subgroup p) {n : ℕ} (hn : ∀ i < n, chart_action_reindex g (indexed_coordinate_functional p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, chart_action_reindex (g * residue_elementary_transform p 1 l) (projective_functional s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (residue_linear_subgroup.eventually_fixed_coordinate_functional g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, chart_action_reindex (g * residue_elementary_transform p 1 l) (indexed_coordinate_functional p j) = chart_action_reindex g (indexed_coordinate_functional p (Equiv.swap 1 l j)) := fun j => by
    rw [← chart_action_perm _ (eventually_swap_eq 1 l)]
    rfl
  have h₀ : chart_action_reindex (g * residue_elementary_transform p 1 l) (indexed_coordinate_functional p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : chart_action_reindex (g * residue_elementary_transform p 1 l) (indexed_coordinate_functional p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), coordinate_functional_apply_basis, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • chart_action_reindex (g * residue_elementary_transform p 1 l) (indexed_coordinate_functional p 0) (e p i) - chart_action_reindex (g * residue_elementary_transform p 1 l) (indexed_coordinate_functional p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : AdmissibleActionHom a b)
theorem adjoint_map_injective : Function.Injective i.adjoint_sub_eq_smul_imaginary_unit := (induced_map_isometry _ _).injective
theorem adjoint_mem_range {z : N.F} (h : z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) (g : residue_linear_subgroup p) : b.adjoint_sub_eq_smul_imaginary_unit g z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.map_action_1 g x⟩
theorem is_closed_embedding_range : IsClosed (Set.range i.adjoint_sub_eq_smul_imaginary_unit) := (induced_map_isometry _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_embedding_range (c : ℝ≥0) : ∀ z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, c • z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, map_cone_smul _ _ c x⟩
theorem add_mem_embedding_range : ∀ z ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, ∀ w ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit, z ⊞₂ w ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, map_binary_sum _ _ x y⟩
variable {Y : EquivariantVectorCovectorFamily b} (hf : Y.f 0 ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) (hh : Y.h 0 ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit)
include hf in
theorem vector_value_mem_range {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : Y.F v ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 wed_100
  obtain ⟨g, hg, -⟩ := exists_projective_frame_action (d := v) (coordinate_functional_condition j) hj
  rw [← Y.map_smul_of_ne_zero _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.equivariant_on_nonzero g _ (exponent_ne_zero_1 0)]
  exact adjoint_mem_range i hf g
include hh in
theorem chart_value_mem_range {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : Y.H φ ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit := by
  obtain ⟨v, wed_100⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_projective_frame_action (d := v) hφ wed_100
  rw [← hg, ← Y.dual_equivariant g _ (coordinate_functional_condition 0)]
  exact adjoint_mem_range i hh g
include hf hh in
theorem inverse_residue_equivariance :
    ResidueActionEquivariance a (fun v => Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.F v)) fun φ => Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.adjoint_sub_eq_smul_imaginary_unit (Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.F v)) = Y.F v := fun wed_100 =>
    Function.invFun_eq (vector_value_mem_range i hf wed_100)
  have H : ∀ {φ}, etale_chart_condition p φ → i.adjoint_sub_eq_smul_imaginary_unit (Function.invFun i.adjoint_sub_eq_smul_imaginary_unit (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (chart_value_mem_range i hh hφ)
  have independent_sum_matrix_estimate : ∀ x y, matrix_family_bilinear_form x y = matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) := fun x y => (map_preserves_bilinear_form_1 _ _ x y).symm
  have box : ∀ x y, i.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = i.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ i.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ _
  have F₀ := F (exponent_ne_zero_1 0)
  have F₁ := F (exponent_ne_zero_1 1)
  have H₀ := H (coordinate_functional_condition 0)
  have H₁ := H (coordinate_functional_condition 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := projective_line_vector_one (p := p) ▸ basis_add_smul_ne_zero _
  have h_loc_2348 : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by simpa [chart_of_coordinates_add] using etale_chart_of_ne_zero F₀₁
  refine ⟨fun g d hd => adjoint_map_injective i ?_, fun g φ hφ => adjoint_map_injective i ?_, fun c d hc => by rw [Y.map_smul_of_ne_zero c d hc],
    fun c φ hc => by rw [Y.h_smul c φ hc], ?_, ?_, ?_, ?_, ?_, adjoint_map_injective i ?_, adjoint_map_injective i ?_⟩
  · rw [i.map_action_1, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.equivariant_on_nonzero g d hd]
  · rw [i.map_action_1, H hφ, H (hφ.chart_action_reindex g), Y.dual_equivariant g φ hφ]
  · exact (cone_map_preserves_coordinate _ (i.eta_100 Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (compatible_pair_map_iff _ (i.eta_100 Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.adj_100 :)
  · rw [independent_sum_matrix_estimate, F₀, F₁, Y.residue_eq]
  · rw [independent_sum_matrix_estimate, F₀, H₁, Y.prime_measure_compatibility]
  · rw [independent_sum_matrix_estimate, H₀, H₁, Y.residue_identity]
  · rw [box, box, F F₀₁, F₀, F₁, Y.add_independent_shear_invariant]
  · rw [box, box, H h_loc_2348, H₀, H₁, Y.index_injectivity]
end Descent
theorem exists_equivariant_coordinate_lift (i : AdmissibleActionHom a b) {Y : EquivariantVectorCovectorFamily b} (h : ∀ s, Y.change_box_modulus s ∈ Set.range i.adjoint_sub_eq_smul_imaginary_unit) :
    ∃ Z : EquivariantVectorCovectorFamily a, (Z.coordinate_le_of_le i).Eqv Y := by
  obtain ⟨hf, hh⟩ := components_zero_mem Y (is_closed_embedding_range i) (smul_mem_embedding_range i) (add_mem_embedding_range i) 0
    fun l _ s => adjoint_mem_range i (h s) _
  exact ⟨(inverse_residue_equivariance i hf hh).exists_marked_curve_family, Function.invFun_eq hf, Function.invFun_eq hh⟩

end Ari_102.PrimeLocalAnalysis.PrimeMeasure_16
