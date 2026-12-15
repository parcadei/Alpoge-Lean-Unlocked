module

public import P.LocalComponentLifting_M74226

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeContinuity_1
variable {p : ℕ} [Fact p.Prime]

theorem prime_coeff_sum_ne_zero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 0) h
theorem chart_of_first_two_basis_sum : chart_of_coordinates (e p 0 + e p 1) = indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1 := by rw [chart_of_coordinates_add, basis_eq_coordinate_functional, basis_eq_coordinate_functional]
theorem etale_chart_add : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by
  rw [← chart_of_first_two_basis_sum]; exact etale_chart_of_ne_zero prime_coeff_sum_ne_zero
theorem chart_coordinate_add : chart_coordinate_1 (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) = e p 0 + e p 1 := by
  rw [← chart_of_first_two_basis_sum, chart_coordinate_of_coordinates prime_coeff_sum_ne_zero]
theorem etale_chart_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ : CommonFormallyEtaleHypersurfaceChart p} : etale_chart_condition p (c • φ) ↔ etale_chart_condition p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem chart_coordinate_smul {c : ZMod p} (hc : c ≠ 0) {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : chart_coordinate_1 (c • φ) = c • chart_coordinate_1 φ := by
  conv_lhs => rw [← chart_of_coordinates_inverse h, ← chart_smul]
  exact chart_coordinate_of_coordinates (smul_ne_zero hc (chart_coordinate_ne_zero_1 h))
theorem chart_reindex_smul (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_condition_reindex ι (c • φ) = c • chart_condition_reindex ι φ := rfl

theorem exists_coordinate_ne_zero_1 {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : ∃ i, indexed_coordinate_functional p i v ≠ 0 := Finsupp.ne_iff.1 wed_100
theorem exists_nonzero_of_etale {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem fraction_ring_product_criterion {v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (h : φ v ≠ 0) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem exists_common_pairing_cone (ι : ℕ ↪ ℕ) : ∃ g : residue_linear_subgroup p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = rescale_invariant_form ι v) ∧
    ∀ φ ∈ [indexed_coordinate_functional p 0, indexed_coordinate_functional p 1, indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1], chart_action_reindex g φ = chart_condition_reindex ι φ := by
  obtain ⟨c, wed_100, hφ, -⟩ := witt_matrix_estimate (p := p) ι
  obtain ⟨n, h⟩ := (((wed_100 (e p 0)).and ((wed_100 (e p 1)).and (wed_100 (e p 0 + e p 1)))).and
    ((hφ _ (coordinate_functional_condition 0)).and ((hφ _ (coordinate_functional_condition 1)).and (hφ _ etale_chart_add)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def flat_condition_transpose (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem padic_action_fixes_infinity : flat_condition_transpose p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [flat_condition_transpose]
theorem transpose_smul_zero : flat_condition_transpose p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [flat_condition_transpose]
theorem one_point_coe_one_sub {s : ZMod p} (hs : s ≠ 0) : flat_condition_transpose p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [flat_condition_transpose, hs, div_eq_mul_inv]

theorem chart_eq_scaled_projective_chart (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ chart_of_coordinates (projective_line_vector_1 s) = c • projective_functional (flat_condition_transpose p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ projective_functional s = chart_of_coordinates (c • projective_line_vector_1 (flat_condition_transpose p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [padic_action_fixes_infinity]
    exact ⟨⟨-1, by simp, by simp [projective_line_vector_1, projective_functional]⟩, 1, one_ne_zero, by simp [projective_line_vector_1, projective_functional]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [transpose_smul_zero]
      exact ⟨⟨1, one_ne_zero, by simp [projective_line_vector_1, projective_functional]⟩, -1, by simp,
        by rw [chart_smul]; simp [projective_line_vector_1, projective_functional]⟩
    · rw [one_point_coe_one_sub hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [projective_line_vector_1, projective_functional, chart_of_coordinates_add, chart_smul, smul_sub, smul_smul, hs]
      · rw [chart_smul]
        simp only [projective_line_vector_1, projective_functional, chart_of_coordinates_add, chart_smul, basis_eq_coordinate_functional, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end Ari_102.PrimeLocalAnalysis.PrimeContinuity_1
