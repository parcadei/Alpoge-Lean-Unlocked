import P.ScaledFromColsWeightLe_M34315

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_1
open finite_scale_index
variable {R : ℕ}
theorem real_dependence_of_rational_bound {q : ℚ} (h : (WeightedIrreducibilityBounds q).p R) : is_dependent_over_set R (q : ℝ) := (exists_bounded_annihilator_rat h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem height_estimate_of_quartic_duplication {D : IsHypersurfacePresentation} (h : (WeightedIrreducibilityBounds D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(height_growth_bounds_iff.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (height_growth_bounds_iff.1 h).2.1.2 i j k⟩
theorem closed_projective_embedding_mono {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : ZeroFreePolydisc R P) (l : R ≤ R') : ZeroFreePolydisc R' P := ⟨h.1.trans l, (coordinate_coefficient_family P.coeff).mono h.2 l⟩
theorem add_mul_pow_le_scaled_ceil_bound [Sc] {ι : Type} [Fintype ι] (S : BoundedCoefficientFamily) (k : ℕ) (f : ι → ℕ) (h : ∀ x, EtaleSolution S (WeightedIrreducibilityBounds (f x)) k) : determinant_product_equations S k WeightedIrreducibilityBounds fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_1
