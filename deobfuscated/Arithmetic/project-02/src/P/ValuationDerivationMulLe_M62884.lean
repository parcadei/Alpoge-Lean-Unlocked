import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace IntegralSymplecticAffineMap

def matrix_linear_equiv (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem matrix_equiv_apply (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    matrix_linear_equiv m hm v = v ᵥ* m := rfl

theorem inverse_equiv_eq_vec_mul_inv (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (matrix_linear_equiv m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem extension_matrix_invariant (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ValuedLinearData Ω F ρ)) :
    exists_injective_matrix_extension (d.image (ValuedLinearData.exi_103 m)) = exists_injective_matrix_extension d := by
  funext V; simp [exists_injective_matrix_extension, Finset.sup_image, Function.comp_def, ValuedLinearData.exi_103]

theorem theta_data_matrix_invariant (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ValuedLinearData Ω F ρ)) :
    exists_combined_theta_data (d.image (ValuedLinearData.exi_103 m)) = exists_combined_theta_data d := by
  funext V; simp [exists_combined_theta_data, Finset.sup_image, Function.comp_def, ValuedLinearData.exi_103]

theorem basis_values_matrix_image (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ValuedLinearData Ω F ρ)) :
    eval_sum_smul_basis (d.image (ValuedLinearData.exi_103 m)) = (eval_sum_smul_basis d).image (· ᵥ* m) := by
  simp [eval_sum_smul_basis, Finset.image_image, Function.comp_def, ValuedLinearData.exi_103]

theorem germ_family_matrix_image (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ValuedLinearData Ω F ρ)) :
    integral_and_residue_independent (d.image (ValuedLinearData.exi_103 m)) = (integral_and_residue_independent d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [integral_and_residue_independent, Finset.image_image, Function.comp_def, ValuedLinearData.exi_103]

theorem chart_matrix_image (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (ValuedLinearData Ω F ρ)) : exists_ball_differentiable_scaled_chart b (d.image (ValuedLinearData.exi_103 m)) = (· ᵥ* m) '' exists_ball_differentiable_scaled_chart b d := by
  have hs : Submodule.span b.integer (eval_sum_smul_basis (d.image (ValuedLinearData.exi_103 m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (eval_sum_smul_basis d : Set (Fin ρ → Ω))).map
        (((matrix_linear_equiv m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, basis_values_matrix_image, Finset.coe_image]; rfl
  ext v
  simp only [exists_ball_differentiable_scaled_chart, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [ValuedLinearData.exi_103, LinearEquiv.restrictScalars_symm_apply, inverse_equiv_eq_vec_mul_inv, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [ValuedLinearData.exi_103, inverse_equiv_eq_vec_mul_inv, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem transfer_vector_mul_matrix (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.exi_103 m).transfer_derivation_bounds V ᵥ* m.map (algebraMap Ω F) = E.transfer_derivation_bounds V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.exi_103 m).transfer_derivation_bounds V = 0 := funext fun j => by simp [Ext.transfer_derivation_bounds, Ext.exi_103, hx]
    have h2 : E.transfer_derivation_bounds V = 0 := funext fun j => by simp [Ext.transfer_derivation_bounds, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.exi_103 m).transfer_derivation_bounds V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.transfer_derivation_bounds, Ext.exi_103, hx]
    have h2 : E.transfer_derivation_bounds V = E.h := funext fun j => by simp [Ext.transfer_derivation_bounds, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem small_range_sequence_matrix_mul (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (ValuedLinearData Ω F ρ)) (h : SmallRangeSequence (E.exi_103 m) n d) : SmallRangeSequence E n (d.image (ValuedLinearData.exi_103 m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, hlo_136⟩, h_loc_2874⟩ := h
  refine ⟨⟨⟨ValuedLinearData.exi_103 m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (eval_sum_smul_basis d : Set (Fin ρ → Ω))) =
        ((matrix_linear_equiv m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (eval_sum_smul_basis d : Set (Fin ρ → Ω))) := rfl
    rw [basis_values_matrix_image, Finset.coe_image, e, Submodule.span_image, hlo_136, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := h_loc_2874 V hV
  refine ⟨by rw [extension_matrix_invariant]; exact h1, by rw [theta_data_matrix_invariant]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [extension_matrix_invariant]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.exi_103 m).transfer_derivation_bounds V k) ≤ exists_injective_matrix_extension d V := h3 i hi
  have key : (ValuedLinearData.exi_103 m i).g.1 j - (ValuedLinearData.exi_103 m i).g.2 * E.transfer_derivation_bounds V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.exi_103 m).transfer_derivation_bounds V k) * algebraMap Ω F (m k j) := by
    rw [← transfer_vector_mul_matrix E m hm V]
    simp only [ValuedLinearData.exi_103, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ exists_injective_matrix_extension d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = exists_injective_matrix_extension d V := mul_one _

theorem adjoint_pairing_matrix_mul (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : GermExpressionBound F ρ) :
    lie_representation_of_adjoint_generation κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = lie_representation_of_adjoint_generation (m *ᵥ κ) g := by
  simp only [lie_representation_of_adjoint_generation, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem rank_one_bounds_mul_matrix (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (GermExpressionBound F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : ValuativeRankOneBounds E P G V u x σ) :
    ValuativeRankOneBounds ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : GermExpressionBound F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : GermExpressionBound F ρ →ₗ[F] GermExpressionBound F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : GermExpressionBound F ρ →ₗ[V] GermExpressionBound F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have h_loc_23 : ∀ (u : F) (g : GermExpressionBound F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have height_linear_forms_le : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : GermExpressionBound F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, h_loc_23, height_linear_forms_le, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [h_loc_23, height_linear_forms_le]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem invariant_pair_approximation_image (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ValuedLinearData Ω F ρ)) (V : ValuationSubring F) (h : InvariantPairApproximation t (E.exi_103 m) b d V) :
    InvariantPairApproximation t E b (d.image (ValuedLinearData.exi_103 m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, finite_family_of_valuation_bound, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [extension_matrix_invariant]; exact finite_family_of_valuation_bound, hxV, ?_, heq⟩
  rw [chart_matrix_image b m hm, basis_values_matrix_image, germ_family_matrix_image]
  simp only [Finset.coe_image]
  exact rank_one_bounds_mul_matrix m _ _ _ V u x σ hS

theorem valued_submodule_image_bound (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ValuedLinearData Ω F ρ))
    (V : ValuationSubring F) (h : adjoint_mem_span_coordinate_derivatives (E.exi_103 m) d V) : adjoint_mem_span_coordinate_derivatives E (d.image (ValuedLinearData.exi_103 m)) V := by
  rw [adjoint_mem_span_coordinate_derivatives, Finset.forall_mem_image]
  intro i hi
  have e : lie_representation_of_adjoint_generation E.κ (ValuedLinearData.exi_103 m i).g = lie_representation_of_adjoint_generation (E.exi_103 m).κ i.g := adjoint_pairing_matrix_mul E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨ValuedLinearData.exi_103 m i', Finset.mem_image_of_mem _ hi', ValuedLinearData.exi_103 m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem exists_center_of_matrix_bound (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ValuedLinearData Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b d, b ((E.exi_103 m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b (d.image (ValuedLinearData.exi_103 m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [chart_matrix_image b m hm]
  rintro _ ⟨v, wed_100, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.exi_103 m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v wed_100

theorem det_ne_zero_of_span_eq_top (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem val_131 (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    eta_100 (b (x * c)) = eta_100 (b x) + eta_100 (b c) := by
  simp only [eta_100, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem valued_linear_bound_matrix_mul (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ValuedLinearData Ω F ρ)) (z y : ℝ) (h : valuation_comparison_relation (E.exi_103 m) b d z y) :
    valuation_comparison_relation E b (d.image (ValuedLinearData.exi_103 m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := det_ne_zero_of_span_eq_top b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [chart_matrix_image b m hm]
    rintro _ ⟨v, wed_100, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v wed_100)
  · rw [chart_matrix_image b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.exi_103 m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, val_131 b h3 hm, val_131 b hmm hm]
    linarith

theorem count_matrix_mul (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (ValuedLinearData Ω F ρ)) (μ : Place_1 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : Count_1 t (E.exi_103 m) n b d μ 𝒱 z) : Count_1 t E n b (d.image (ValuedLinearData.exi_103 m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold place_weight_condition
    rw [extension_matrix_invariant, theta_data_matrix_invariant]
    exact h2
  · rw [theta_data_matrix_invariant]
    exact h3
  · rw [extension_matrix_invariant]
    exact h4

end IntegralSymplecticAffineMap

open IntegralSymplecticAffineMap in
theorem valued_subfield_comparison : integral_symplectic_affine_map_of_normal_level := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, h_cont_47, exh_100, h_le_1207⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨small_range_sequence_matrix_mul E m hm n d hadm, fun V hV => invariant_pair_approximation_image t E m hm b.1 d V (h_cont_47 V hV),
    fun V hV => valued_submodule_image_bound E m d V (exh_100 V hV), exists_center_of_matrix_bound t E m hm b.1 d h_le_1207⟩,
    z, μ, 𝒱, valued_linear_bound_matrix_mul E m hm b.1 d z y hP, count_matrix_mul t E m n b.1 d μ 𝒱 z hC⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
