module
public import P.PairedIntegralsEqDiagonal_M72369

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation
open AbcStatement_1 NumberField MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds

section Val
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom_of_mem {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hf]

theorem val_eq_zero_of_not_mem {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [w_arith.V.FieldValuedPoint.val, hf]

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem has_value_at_add {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [val_eq_hom_of_mem z (z.A.add_mem hf hg), val_eq_hom_of_mem z hf, val_eq_hom_of_mem z hg, ← map_add]; rfl

theorem residue_congr_mul {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem hf hg), val_eq_hom_of_mem z hf, val_eq_hom_of_mem z hg, ← map_mul]; rfl

theorem val_flip_signs {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [val_eq_hom_of_mem z (z.A.neg_mem hf), val_eq_hom_of_mem z hf, ← map_neg]; rfl

theorem val_sub_1 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [val_eq_hom_of_mem z (z.A.sub_mem hf hg), val_eq_hom_of_mem z hf, val_eq_hom_of_mem z hg, ← map_sub]; rfl

theorem val_int_cast (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_hom_of_mem z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem valuation_bound_of_curve_expansion {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [val_eq_hom_of_mem z (z.A.pow_mem hf n), val_eq_hom_of_mem z hf, ← map_pow]; rfl

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [place_val_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      has_value_at_add z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem has_value_at_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_100]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_congr_mul z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem two_sided_phase_product_identity {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem det_mem_and_map_1 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [val_eq_hom_of_mem z (two_sided_phase_product_identity z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, two_sided_phase_product_identity z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w_arith.V.FieldValuedPoint.val, dif_pos (hM i j)]; rfl

theorem map_inv_of_mem (hz : ChartedDeformationData z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; exact h0 (place_val_zero z)
  rw [← residue_congr_mul z hi hf, inv_mul_cancel₀ eq_zero_of_rat_mul_integral, val_100]

theorem val_aeval_div (hz : ChartedDeformationData z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, wed_100⟩ := map_inv_of_mem z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [residue_congr_mul z hf hi, wed_100]⟩

end Val
end w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation
