module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

theorem one_mem_ideal_of_no_common_zero {σ κ : Type} [Fintype σ] (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) : (1 : MvPolynomial σ ℚ) ∈ ideal_of_integer_polynomials ℚ f := by
  have hz : zeroLocus ℂ (ideal_of_integer_polynomials ℚ f) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := hf x
    apply hj
    have := hx (map_int_coefficients ℚ (f j)) (Ideal.subset_span ⟨j, rfl⟩)
    rwa [map_int_coefficients, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have h1 : (1 : MvPolynomial σ ℚ) ∈ (ideal_of_integer_polynomials ℚ f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
    simp
  rw [Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)]
  exact Submodule.mem_top

theorem specialization_condition_of_lift : polynomial_specialization_condition_83 := by
  intro G G' hL hS g σ κ _ _ f hcard hb hf
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp (one_mem_ideal_of_no_common_zero f hf)
  let A : Matrix (Fin 1) κ (MvPolynomial σ ℤ) := Matrix.of fun _ j => f j
  let b : Fin 1 → MvPolynomial σ ℤ := fun _ => 1
  have h_loc_18716 : projective_point_field_condition (g + 1) A := ⟨by simp; omega, fun _ j => (bombieri_lang_height_conjecture_holds_1 σ σ g (g + 1) (f j) 0).1 (Nat.le_succ g) (hb j)⟩
  have hme_100 : ∃ x, A.map (map_int_coefficients ℚ) *ᵥ x = map_int_coefficients ℚ ∘ b := by
    refine ⟨c, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, b, Function.comp_apply, map_one]
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, x, hN, h_loc_18399, -, hx⟩ := hS (g + 1) σ (Fin 1) κ A b h_loc_18716 (fun _ => by simpa using (bombieri_lang_height_conjecture_holds_1 σ σ (g + 1) (g + 1) 0 0).2.2.2.1 1 Nat.one_le_two_pow) hme_100
  have hmem : ((N : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f) := by
    have h0 := congrFun hx 0
    simp only [mulVec, dotProduct, Matrix.of_apply, A, b, Pi.smul_apply, nsmul_eq_mul, mul_one] at h0
    rw [← h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : N ≤ G' g := by
    refine hL.le (i := 2) ?_ (by norm_num)
    exact h_loc_18399.trans (hL.1.apply_le_iterate_succ (i := 1) (hL.1.add_le_iterate_succ_of_le_iterate_2 1 g))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hle
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hmem

end w_arith.number_field_absolute_value_condition_33
