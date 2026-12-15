import P.ExistsFiniteFiberOffExceptionalSet_M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def scaled_corrections_mem_valuation_subring : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def BinaryPolynomial_1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def finite_place_chordal_distance_properties : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  exi_103 w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ exi_103 w ![a, 1] ![b, 1] ≤ 1 ∧
  exi_103 w ![a, 1] ![b, 1] = exi_103 w ![b, 1] ![a, 1] ∧
  exi_103 w ![a, 1] ![c, 1] ≤ max (exi_103 w ![a, 1] ![b, 1]) (exi_103 w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (exi_103 w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def finite_place_discrepancy_triangle_inequality : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : ScaledFiltrationCompatibility s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.matrix_evaluations_eq_on_domain w) ∧ Λ.finite_place_discrepancy D a b = Λ.finite_place_discrepancy D b a ∧
    Λ.finite_place_discrepancy D a c ≤ Λ.finite_place_discrepancy D a b + Λ.finite_place_discrepancy D b c ∧ (1 ≤ D → Λ.finite_place_discrepancy D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ exi_103 w ![a w, 1] ![b w, 1] < 1), Λ.matrix_evaluations_eq_on_domain w ≤ Λ.finite_place_discrepancy D a b

def exists_reverse_compatibility_same_weight : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : ScaledFiltrationCompatibility s s' p₀),
  ∃ Λ' : ScaledFiltrationCompatibility s' s p₀, Λ'.wt = Λ.wt

def local_evaluation_statistic_eq_zero : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L) (τ : FinitePlaceAffineData K L)
  (x : K), S.loc_100 τ (S.coefficient_bound_of_algebraic_independence x) = 0

def exists_embedding_of_dvd_discr : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* Alg_100),
  (∀ σ : K →+* Alg_100, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def log_discr_le_finrank_sq_mul_sum_log_primes : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def num_106 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* Alg_100, σ ≠ σ' → ¬ WronskianValuationBounds σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def local_log_height {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def exists_minor_with_bounded_coordinates_1 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def log_product_ratio_le_matrix_bound : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ local_derivation_defect v M + local_derivation_defect v M' + 2 * local_log_height v r

def sum_finite_place_le_height : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, local_derivation_defect w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, local_derivation_defect v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def spanning_family_vanishing_criterion : Prop := ∀ (L WittCoordinateLift ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (WittCoordinateLift → L)) (g : ι → WittCoordinateLift → L)
  (Z Z' : Finset WittCoordinateLift), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (exi_111 V Z) ↪ WittCoordinateLift) (c : Fin (exi_111 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : WittCoordinateLift → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (exi_111 V Z)), I.card = exi_111 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (exi_111 V Z)), I.card = exi_111 V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ local_derivation_defect v (Matrix.of fun i l => g (c l) (z i)) +
          local_derivation_defect v (Matrix.of fun i l => g (c l) (z' i)) + 2 * local_log_height v (exi_111 V Z)

def dedekind_integrality_condition_5 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : ScaledFiltrationCompatibility s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → ObservableFiltrationHypotheses U n A → ObservableFiltrationHypotheses U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * exi_111 (bivariate_function_space L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = exi_111 (bivariate_function_space L k k) Z ∧ T'.card = exi_111 (bivariate_function_space L k k) Z ∧
    j * (∑ z ∈ T, Λ.finite_place_discrepancy D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.finite_place_discrepancy D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((exi_111 (bivariate_function_space L k k) Z : ℝ) - exi_111 (bivariate_function_space L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * exi_111 (bivariate_function_space L k k) Z * n * U

def absolute_value_bound_condition : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → degree_of_var_sub_const_le_one (G * H) = degree_of_var_sub_const_le_one G + degree_of_var_sub_const_le_one H ∧ bivariate_degree_1 (G * H) = bivariate_degree_1 G + bivariate_degree_1 H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ degree_of_var_sub_const_le_one (swap G) = bivariate_degree_1 G ∧ bivariate_degree_1 (swap G) = degree_of_var_sub_const_le_one G ∧
  (∀ m, IsCurveFunctionField m G → IsCurveFunctionField m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ bivariate_function_space L p q ↔ ∃ G ∈ box p q, ev G = φ

def binary_polynomial_fiber_criterion : Prop := ∀ (L : Type) [Field L] (m : ℕ) (characteristic_locus : L[X][X]) (x : L), IsCurveFunctionField m characteristic_locus →
  exi_113 characteristic_locus x ≠ 0 ∧ (homogeneous_system_of_integral_extension characteristic_locus x).card ≤ bivariate_degree_1 characteristic_locus ∧ ∀ y, y ∈ homogeneous_system_of_integral_extension characteristic_locus x ↔ ev characteristic_locus (x, y) = 0

def absolute_value_condition_40 : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ exi_111 (bivariate_function_space L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, exi_111 (bivariate_function_space L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def number_field_absolute_value_hypothesis : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = bivariate_function_space L k k

def exists_dvd_of_box_dimension : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (characteristic_locus : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), characteristic_locus ≠ 0 → degree_of_var_sub_const_le_one characteristic_locus ≤ p → bivariate_degree_1 characteristic_locus ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - degree_of_var_sub_const_le_one characteristic_locus) * (q + 1 - bivariate_degree_1 characteristic_locus) → ∃ c, c ≠ 0 ∧ characteristic_locus ∣ ψ c

def card_common_zeros_le_of_not_dvd : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (characteristic_locus G : L[X][X]) (Z : Finset (L × L)), IsCurveFunctionField m characteristic_locus → G ∈ box p q →
  ¬ characteristic_locus ∣ G → (∀ z ∈ Z, ev characteristic_locus z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def vanishing_of_many_curve_points_2 : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (characteristic_locus : L[X][X]) (Z : Finset (L × L)), IsCurveFunctionField m characteristic_locus → m ≤ k →
  (∀ z ∈ Z, ev characteristic_locus z = 0) → 2 * m ^ 2 * k < Z.card →
    exi_111 (bivariate_function_space L k k) Z + degree_of_var_sub_const_le_one characteristic_locus * bivariate_degree_1 characteristic_locus = (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1)

def exists_small_kernel_vector_3 : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def curve_point_bound_3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (characteristic_locus : L[X][X]) (Z : Finset (L × L)),
  IsCurveFunctionField m characteristic_locus → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev characteristic_locus z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ determinant_product_equations : Finset (L × L), determinant_product_equations.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev characteristic_locus z = 0 → z ∉ determinant_product_equations →
    bivariate_degree_1 characteristic_locus * (M - 1 : ℝ) * logHeight₁ z.2 ≤ degree_of_var_sub_const_le_one characteristic_locus * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def degree_bound_of_mem_box_1 : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ h_arg_14145 B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → h_arg_14145.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, h_arg_14145.eval y / B₁'.eval y) = 0)

def exists_small_irreducible_factor_set_1 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (EvenAutomorphicFunctionConditions : L[X][X]), EvenAutomorphicFunctionConditions ≠ 0 → EvenAutomorphicFunctionConditions ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev EvenAutomorphicFunctionConditions z = 0 → ∃ characteristic_locus ∈ F, ev characteristic_locus z = 0) ∧ ∀ characteristic_locus ∈ F, characteristic_locus ∣ EvenAutomorphicFunctionConditions ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev characteristic_locus z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → IsCurveFunctionField m characteristic_locus) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → exi_113 EvenAutomorphicFunctionConditions x ≠ 0

def curve_critical_locus_bound : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (characteristic_locus : L[X][X]), IsCurveFunctionField m characteristic_locus →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (exi_113 characteristic_locus x).Splits → (homogeneous_system_of_integral_extension characteristic_locus x).card = bivariate_degree_1 characteristic_locus

def exists_rational_representation : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), IsCurveFunctionField m O₁ → IsCurveFunctionField m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, Full_1 O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * normalized_coordinate_ratio O₁ O₂ x

end NumberFieldPolynomials_1.RationalBoxApproximation
