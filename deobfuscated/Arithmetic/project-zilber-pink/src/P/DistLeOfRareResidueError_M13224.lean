import P.ReductionBounds_M55320
import P.DistLeOfRareResidueError_M42609

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound.B
open finite_scale_index NumberFieldPolynomials_5 ArithmeticLinearRelations Matrix MvPolynomial
variable {D : IsHypersurfacePresentation} {R : ℕ}
theorem exists_uniform_structure_bound (B : ContainsSpecialLinear_1 R) (h : NumberFieldPolynomials_5.PolynomialExpressionBound D R) : ∃ s ≤ A 3 R, ∀ p : Fin D.n × Fin D.n, (scaled_mul_mem_filtration D.L ℤ p.1 p.2).natAbs ≤ s := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact ⟨_, exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound le_rfl) (polynomial_sum_range_bound le_rfl))), fun p => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le
    (s _ _ fun a => s _ (R * R) fun b => (abs_mul _ _).trans_le
      ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))⟩
theorem sum_nat_abs_structure_constants_le (B : ContainsSpecialLinear_1 R) (h : NumberFieldPolynomials_5.PolynomialExpressionBound D R) : ∑ i, ∑ j, (scaled_mul_mem_filtration D.L ℤ i j).natAbs ≤ A 5 R := by
  obtain ⟨s, a, b⟩ := exists_uniform_structure_bound B h
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ s fun j _ => b (i, j)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) a)
def hypersurface_transform_bound (D : IsHypersurfacePresentation) (P : matrix_transformation_group D.n) (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : finite_scale_index.unlikely_intersection_height_bound ∧ 0 < c => fib_100.InvariantSubmodule.exists_quadratic_lattice_bound (D := D) h.1 P h.2
def matrix_pair_polynomial_bound (D : IsHypersurfacePresentation) (P P' : matrix_transformation_group D.n) (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : fib_100.series_evaluation_algebra ∧ 0 < c => h.1 D P P' c h.2
theorem dist_le_of_rare_residue_error (h : matrix_action_reconstruction_condition D R) : ∃ (c : ℝ) (PP : Finset (matrix_transformation_group D.n)), (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ P ∈ PP, D.CompatibleValuationFamily P c (arithmeticAction_1 γ y)) ∧
    PP.card ≤ R ∧ (∀ P ∈ PP, hypersurface_transform_bound D P c R) ∧ ∃ C : ℝ, ⌈C⌉₊ ≤ R ∧ ∀ P ∈ PP, ∀ P' ∈ PP, matrix_pair_polynomial_bound D P P' c C := by
  obtain ⟨c, PP, ⟨-, a⟩, b, h⟩ := h
  refine ⟨c, PP, a, b, fun P m U y N r o d => ?_, R, (Nat.ceil_natCast R).le, fun P m => (h P m).2⟩
  obtain ⟨v, b, h⟩ := (h P m).1 U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (R * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by norm_cast)
  refine ⟨fib_100.InvariantSubmodule.pow_le_restrict_scalars ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem nat_abs_eval_le_1 {f : ℕ → ℕ} (a : indexed_polynomial_row.AlgebraicFunctions.weighted_norm_bound f) : ∃ c ≤ f 2, ∀ T, f T ≤ (T + 2) ^ c :=
  (exists_polynomial_growth_exponent a).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
theorem ana_100 {c : ℕ → ℕ} {n b : ℕ} (h : ∀ e ≤ n, c e ≤ b) : ∃ C ≤ b, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C :=
  ⟨b, le_rfl, fun e l x => Nat.pow_le_pow_right (by omega) (h e l)⟩
theorem differential_index_le_dimension (D : IsHypersurfacePresentation) : W.differential_anticommutes_with_action D ≤ D.n := show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem exists_integral_lift_of_integer (D : IsHypersurfacePresentation) : indexed_polynomial_row.hypersurface_index D ≤ (D.n + 1) * D.n := by
  refine (Finset.sum_le_card_nsmul _ _ D.n fun j m => ?_).trans_eq (by simp)
  have l := Finset.mem_range.1 m
  have h := (charpoly.univ_coeff_isHomogeneous ℚ (Fin D.n) j (D.n - j) (by rw [Fintype.card_fin]; omega)).eval₂ (n := 1) C
    (fun p => finite_scale_index.ad D.L (MvPolynomial (Fin D.n) ℚ) (fun i => X i) p.1 p.2) (isHomogeneous_C _) fun p => by
      rw [finite_scale_index.ad, Matrix.sum_apply]
      exact .sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (n := 0) (by
        rw [Matrix.map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]; exact isHomogeneous_C _ _)
  rw [← coe_eval₂Hom, charpoly.univ_coeff_eval₂Hom] at h
  exact h.totalDegree_le.trans (by omega)
end PolynomialMethods.number_field_polynomial_bound.B
