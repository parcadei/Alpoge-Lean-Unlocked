import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
set_option autoImplicit false

noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart

section
variable {ι : Type}
def prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P : MvPolynomial ι ℤ) : MvPolynomial ι ℂ := MvPolynomial.map (algebraMap ℤ ℂ) P
theorem eval_integer_polynomial (y : ι → ℂ) (P : MvPolynomial ι ℤ) : eval y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero P) = aeval y P := by rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, eval_map, aeval_def]
theorem pderiv_map_polynomial (i : ι) (P : MvPolynomial ι ℤ) : pderiv i (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero P) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (pderiv i P) := pderiv_map
theorem aeval_complex_zero_iff (P : MvPolynomial ι ℤ) : (∀ x : ι → ℂ, aeval x P = 0) ↔ P = 0 := by
  refine ⟨fun h => map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _) ?_, fun h x => by rw [h, map_zero]⟩
  rw [map_zero]
  exact MvPolynomial.funext fun x => ((eval_integer_polynomial x P).trans (h x)).trans (map_zero _).symm
variable [Fintype ι]
theorem residue_polynomial_map {b : ℕ} (a : (Fin b → Option ι) → ℤ) : coefficient_ratio_formula (fun w => (a w : ℂ)) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (residue_factors_through_zmod a) := by
  rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, residue_factors_through_zmod, coefficient_ratio_formula, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases w j <;> simp
theorem exists_bounded_coefficients_iff {b : ℕ} (Φ : MvPolynomial ι ℤ → Prop) :
    (∃ c : (Fin b → Option ι) → ℤ, (∀ w, (c w).natAbs ≤ b) ∧ Φ (residue_factors_through_zmod c)) ↔ ∃ P, BoundedLatticePairs b P ∧ Φ P :=
  ⟨fun ⟨c, h, k⟩ => ⟨_, ⟨c, h, rfl⟩, k⟩, fun ⟨_, ⟨c, h, e⟩, k⟩ => ⟨c, h, e ▸ k⟩⟩
theorem residue_algebraic_independent_iff (b : ℕ) (y : ι → ℂ) : (¬ ∃ P, BoundedLatticePairs b P ∧ aeval y P = 0 ∧ ¬ ∀ x : ι → ℂ, aeval x P = 0) ↔ IndependentTriple b y :=
  ⟨fun h P w e => (aeval_complex_zero_iff P).1 (by_contra fun n => h ⟨P, w, e, n⟩), fun h ⟨P, w, e, n⟩ => n ((aeval_complex_zero_iff P).2 (h P w e))⟩
end

section
variable {n d N : ℕ}
theorem weighted_eval_total_degree_le (y : FiniteRelationWitnesses n d N → ℂ) : (weighted_eval_linear y).totalDegree ≤ d := by
  refine IsHomogeneous.totalDegree_le (IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.C_mul ?_ _)
  have h := IsHomogeneous.prod Finset.univ (fun j : Fin d => (X (w j) : MvPolynomial (Fin n) ℂ)) (fun _ => 1) fun j _ => isHomogeneous_X ℂ _
  simpa using h
theorem eval_weighted_linear_eq_sum (y : FiniteRelationWitnesses n d N → ℂ) (x : Fin n → ℂ) : ∑ w : Fin d → Fin n, y (.inl w) * ∏ j, x (w j) = eval x (weighted_eval_linear y) := by
  simp only [weighted_eval_linear, map_sum, map_mul, map_prod, eval_C, eval_X]
theorem operator_compatibility_iff (y : FiniteRelationWitnesses n d N → ℂ) :
    (∀ i (x : Fin n → ℂ), x i ^ N = ∑ j, eval x (coefficient_ratio_formula fun w => y (.inr ((i, j), w))) * eval x (pderiv j (weighted_eval_linear y))) ↔ operator_compatibility y := by
  refine forall_congr' fun i => Iff.trans (forall_congr' fun x => ?_) MvPolynomial.funext_iff.symm
  simp only [map_sum, map_mul, map_pow, eval_X]
  rfl
theorem eval_subst_1 (g : Fin n → Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval (fun i => ∑ j, g i j * x j) F = eval x (subst (Matrix.of g) F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, aeval_X, map_sum, eval_C, Matrix.of_apply]
theorem total_degree_subst_le_1 (g : Matrix (Fin n) (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ) : (subst g F).totalDegree ≤ F.totalDegree := by
  have h : ∀ i, (∑ j, C (g i j) * X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  unfold subst
  conv_lhs => rw [← F.sum_homogeneousComponent, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  have h1 := ((homogeneousComponent_isHomogeneous e F).aeval _ h).totalDegree_le
  have h2 := Finset.mem_range.1 he
  omega
theorem exists_inverse_matrix {ι : Type} [Fintype ι] {p : ℕ} (b : ℕ) (F : MvPolynomial (Fin n) ℂ) (y : ι → ℂ) (τ : Fin p → ℂ) :
    (∃ g g' : Fin n → Fin n → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧ (∀ i j, NaturalScalarFamilyCondition b y (g i j)) ∧
      ∀ u, (∃ m, (subst (Matrix.of g) F).coeff m = u) → NaturalScalarFamilyCondition b τ u) ↔
    ∃ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 ∧ (∀ i j, NaturalScalarFamilyCondition b y (g i j)) ∧ ∀ α, NaturalScalarFamilyCondition b τ ((subst g F).coeff α) := by
  constructor
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨Matrix.of g, Matrix.of g', Matrix.ext fun i k => ?_, h2, fun α => h3 _ ⟨α, rfl⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs with e
    · exact (h1 i k).1 e
    · exact (h1 i k).2 e
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨fun i j => g i j, fun i j => g' i j, fun i k => ⟨fun e => ?_, fun e => ?_⟩, h2, ?_⟩
    · rw [← Matrix.mul_apply, h1, e, Matrix.one_apply_eq]
    · rw [← Matrix.mul_apply, h1, Matrix.one_apply_ne e]
    · rintro _ ⟨m, rfl⟩
      exact h3 m
end
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
