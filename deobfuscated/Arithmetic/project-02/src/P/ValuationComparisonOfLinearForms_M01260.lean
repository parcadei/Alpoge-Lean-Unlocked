import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem valued_family_condition.small_range_specialization {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : Fin r → V} (hf : valued_family_condition b ν f) {d : Fin r → Ω}
    (hd : ∀ i, b (d i) = 1) : valued_family_condition b ν fun i => d i • f i := by
  intro a
  have hs : ∑ i, a i • d i • f i = ∑ i, (a i * d i) • f i := by simp only [smul_smul]
  rw [hs, hf]
  simp only [map_mul, hd, mul_one]

theorem span_range_eq {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f e : Fin r → V} (hf : valued_family_condition b ν f)
    (he : LinearIndependent Ω e) (hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) :
    Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) ?_
  rw [finrank_span_eq_card hf.integral_extension_map, finrank_span_eq_card he]

theorem sum_smul_sum_smul (H : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (a : Fin r → Ω) :
    ∑ i, a i • ∑ l, H i l • e l = ∑ l, (∑ i, a i * H i l) • e l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]
  {r : ℕ}

theorem adapted_family_period_correspondence (N : IterateUpperBound L t) (hD : ValuedSubspaceLaws L t V V V) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0}
    {e : Fin r → V} (b : AbsoluteValueExtensionPoint L t) (hind : LinearIndependent Ω e) (log_height_rat_cast_le_1 : is_adapted_family N ν e)
    (h_loc_3002 : PeriodPairCorrespondence b.1 (ν b) (Submodule.span Ω (Set.range e)))
    (com_102 : ∀ v ∈ exists_intermediate_field_with_indep_generators N e, ∃ c ∈ N.1, ν b v = b.1 c) :
    ∃ H : Matrix (Fin r) (Fin r) Ω, (∀ i l, H i l ∈ N.1) ∧ valued_family_condition b.1 (ν b) fun i => ∑ l, H i l • e l := by
  obtain ⟨g, c, hg, h_loc_1051⟩ := hD.exists_supported_symplectic_reduction N ν r e b hind log_height_rat_cast_le_1 h_loc_3002
  choose c' h_arg_12131 h_arg_4076 using fun i => com_102 (∑ l, g i l • e l) ⟨g i, fun l => hg i l, rfl⟩
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := h_loc_1051.apply i
    simp only [h, zero_smul, h_loc_1051.map_zero_1] at h1
    exact zero_ne_one h1
  have wed_100 : ∀ i, b.1 (c' i) = (b.1 (c i))⁻¹ := by
    intro i
    have hs : ∑ l, g i l • e l = (c i)⁻¹ • (c i • ∑ l, g i l • e l) := (inv_smul_smul₀ (hc0 i) _).symm
    rw [← h_arg_4076 i, hs, h_loc_1051.smul _ (Submodule.subset_span ⟨i, rfl⟩), h_loc_1051.apply i, mul_one, Valuation.map_inv]
  have h_ne_zero_1184 : ∀ i, c' i ≠ 0 := by
    intro i h
    have h1 := wed_100 i
    rw [h, Valuation.map_zero] at h1
    exact (inv_ne_zero ((b.1.ne_zero_iff).mpr (hc0 i))) h1.symm
  refine ⟨Matrix.of fun i l => (c' i)⁻¹ * g i l, fun i l => mul_mem (inv_mem (h_arg_12131 i)) (hg i l), ?_⟩
  have hf : (fun i => ∑ l, Matrix.of (fun i l => (c' i)⁻¹ * g i l) i l • e l) =
      fun i => ((c' i)⁻¹ * (c i)⁻¹) • (c i • ∑ l, g i l • e l) := by
    funext i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one, Finset.smul_sum]
    simp only [Matrix.of_apply, smul_smul]
  rw [hf]
  refine valued_family_condition.small_range_specialization h_loc_1051 fun i => ?_
  rw [map_mul, Valuation.map_inv, Valuation.map_inv, wed_100 i, inv_inv]
  exact mul_inv_cancel₀ ((b.1.ne_zero_iff).mpr (hc0 i))

theorem is_adapted_family.valuation_comparison_of_linear_forms {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {e : Fin r → V} (log_height_rat_cast_le_1 : is_adapted_family N ν e)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) : is_adapted_family N ν fun i => ∑ l, H i l • e l := by
  intro γ b b' hm a
  rw [sum_smul_sum_smul, sum_smul_sum_smul, log_height_rat_cast_le_1 γ b b' hm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact γ.commutes ⟨H i l, hH i l⟩

theorem exists_integral_frame_coefficients (N : IterateUpperBound L t) {e : Fin r → V} {H : Matrix (Fin r) (Fin r) Ω}
    (hH : ∀ i l, H i l ∈ N.1) (hli : LinearIndependent Ω fun i => ∑ l, H i l • e l) {v : V}
    (wed_100 : v ∈ exists_intermediate_field_with_indep_generators N e) : ∃ a : Fin r → Ω, (∀ i, a i ∈ N.1) ∧ v = ∑ i, a i • ∑ l, H i l • e l := by
  obtain ⟨g, hg, rfl⟩ := wed_100
  let φ : N.1 →+* Ω := N.1.val.toRingHom
  let weighted_atlas_transform : Matrix (Fin r) (Fin r) N.1 := Matrix.of fun i l => ⟨H i l, hH i l⟩
  have is_unit_of_matrix_base_change : weighted_atlas_transform.map φ = H := by
    ext i l
    rfl
  have dif_105 : H.det ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hx0
    funext i
    refine Fintype.linearIndependent_iff.mp hli x ?_ i
    rw [sum_smul_sum_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrFun hx l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have h_loc_8665 : weighted_atlas_transform.det ≠ 0 := by
    intro h
    apply dif_105
    rw [← is_unit_of_matrix_base_change]
    have := RingHom.map_det φ weighted_atlas_transform
    rw [h, map_zero] at this
    exact this.symm
  let G : Matrix (Fin r) (Fin r) Ω := weighted_atlas_transform⁻¹.map φ
  have hGH : G * H = 1 := by
    rw [← is_unit_of_matrix_base_change, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_loc_8665)]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨fun i => ∑ l, g l * G l i, fun i => sum_mem fun l _ => mul_mem (hg l) (weighted_atlas_transform⁻¹ l i).2, ?_⟩
  rw [sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hm : ∑ i, (∑ l, g l * G l i) * H i m = ∑ l, g l * (G * H) l m := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hm, hGH]
  simp [Matrix.one_apply]

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
