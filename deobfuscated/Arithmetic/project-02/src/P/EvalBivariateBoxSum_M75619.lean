import P.DegreeNonnegOfEffective_M17132

noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialIndependence_5
open IntermediateFieldIndependence_2 FiniteSupportSpan GeneratorIndependence
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem eval_bivariate_box_sum (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (cont_diff_and_polynomial_of_linear_generators D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold cont_diff_and_polynomial_of_linear_generators
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem grid_evaluation_bound (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (h_mem_219 : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (wed_100 : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (cont_diff_and_polynomial_of_linear_generators D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [eval_bivariate_box_sum]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, wed_100]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact h_mem_219 p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [IsCurveFunctionField ℂ K] (L : Bou_101)
include L

theorem degree_bound_of_linear_generators (hP : intermediate_field_polynomial_condition_8) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, frobenius_filtration_independence_bound ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : frobenius_filtration_independence_bound ℂ (MvPolynomial.aeval z (cont_diff_and_polynomial_of_linear_generators D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨inverse_matrix_relations, h_le_4938, h_arg_10042, h0⟩ := (hPl.le (z 0) (frobenius_filtration_independence_bound ℂ (z 0))).mp le_rfl
  obtain ⟨decode_assignment, h_le_768, h_arg_7778, h1⟩ := (hPl.le (z 1) (frobenius_filtration_independence_bound ℂ (z 1))).mp le_rfl
  let E : CartierDivisor ℂ K := (D : ℤ) • inverse_matrix_relations + (D : ℤ) • decode_assignment
  have h_loc_5202 : ∀ P, E P = (D : ℤ) * inverse_matrix_relations P + (D : ℤ) * decode_assignment P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ inverse_matrix_relations P := by simpa using Finsupp.le_def.mp h_le_4938 P
    have a1 : 0 ≤ decode_assignment P := by simpa using Finsupp.le_def.mp h_le_768 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [h_loc_5202]; positivity
  · rw [derivation_functional_linear]
    have exi_122 : inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels ≤ n := by have := hz 0; omega
    have evr_100 : decode_assignment.finrank_adjoin_le_card_of_galois_labels ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [eval_bivariate_box_sum]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, par_101⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 par_101
    rw [L.algebraic_extension_condition_1 ℂ K]; intro P
    have symmetric_shear_conjugation := local_bound_pow L ((L.algebraic_extension_condition_1 ℂ K inverse_matrix_relations _).mp h0 P) m.1
    have g1 := local_bound_pow L ((L.algebraic_extension_condition_1 ℂ K decode_assignment _).mp h1 P) m.2
    apply place_order_antitone L (place_bound_const_mul L symmetric_shear_conjugation g1)
    have a0 : 0 ≤ inverse_matrix_relations P := by simpa using Finsupp.le_def.mp h_le_4938 P
    have a1 : 0 ≤ decode_assignment P := by simpa using Finsupp.le_def.mp h_le_768 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [h_loc_5202]; nlinarith

end w_arith.EffectiveForm_1.PolynomialIndependence_5
