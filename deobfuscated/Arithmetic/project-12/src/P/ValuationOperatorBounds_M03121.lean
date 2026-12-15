import P.Bounded_M53959
import P.SeparatingFormFamily_M29179

noncomputable section
namespace w_arith.LevelSeven_1.Field
open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

section SmoothCenterResolutionWithNormalizedGap
def exponent_growth_condition_1 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded_1 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def count_1 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def polynomial_bound_spec_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (count_1 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def four_term_equation_condition_1 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def four_term_growth_condition (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    bounded_polynomial_relation_over_extension m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end SmoothCenterResolutionWithNormalizedGap

def four_term_height {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := count_1 fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * scale_dominates_zero n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * polynomial_expression_bound_neg_j G n + 1)).sup fun p =>
    A p.1 (exponential_growth_index n) p.2 (2 * scale_dominates_zero n)) * (1 + G' (d * polynomial_expression_bound_neg_j G n) * (1 + polynomial_expression_bound_neg_j G n)) + (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 7)
def four_term_bounds (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), system_label_condition s →
    (field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * scale_dominates_zero ((e 3 + 3) ^ 3) : ℕ) * four_term_height s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : Bounded_1 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  minimal_relation_of_independent_eval : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (polynomial_expression_bound_map_of_monomials c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  exists_theta_mem_mul_with_smul_identity : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y
  point : system_label_condition s ∧ (∀ i, s i = b * polynomial_expression_bound_map_of_monomials c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def projective_point_field_condition : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ exponential_growth_index n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def field_coordinate_relations : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, polynomial_expression_bound_map_of_monomials c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure PlaneCurveAtInfinity (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  minimal_relation_of_independent_eval : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (polynomial_expression_bound_map_of_monomials c 0 1 Polynomial.X i)
  exists_theta_mem_mul_with_smul_identity : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y
  cover : projective_point_field_condition n f ∧ field_coordinate_relations c f Φ
  field : IsCurveFunctionField k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ system_label_condition (polynomial_expression_bound_map_of_monomials c 1 x y)
def subgroup_growth_condition {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ Place_1 k v ∧ (∃ t, sum_109 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / encard_ge_of_short_vector (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def tensor_valuation_set (P : MvPolynomial (Fin 2) k) : Prop := AffineRelationSystem n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, AffineRelationSystem n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def ValuationOperatorBounds : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], tensor_valuation_set n f Φ Q P) ∧ (∀ i a j, tensor_valuation_set n f Φ Q (E i a j)) ∧ AffineRelationSystem n k Q A ∧ AffineRelationSystem n k Q U ∧
  A.totalDegree + 2 * scale_dominates_zero n < scale_dominates_zero n * f.natDegree ∧ r.Monic ∧ AffineRelationSystem n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ scale_dominates_zero n * E i a 6) * φ ^ (scale_dominates_zero n / encard_ge_of_short_vector a) - π ^ (scale_dominates_zero n / encard_ge_of_short_vector a) * E i a 5)
def four_term_polynomial_condition (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def MatrixNormConvexity (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def uniform_polynomial_criterion : Prop := ∀ e C, exponent_growth_condition_1 e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), system_label_condition s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ Bounded_1 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * four_term_height s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def valuation_tower_compatibility_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  Bounded_1 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → system_label_condition s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def PolynomialIdentityWitness : Prop := MatrixNormConvexity fun n Ψ c _ _ _ => ∃ f, projective_point_field_condition n f ∧ field_coordinate_relations c f (map (Int.castRingHom ℂ) Ψ)
def MatrixSplittingConditions : Prop := MatrixNormConvexity fun n Ψ c _ _ _ => ∀ f, projective_point_field_condition n f → field_coordinate_relations c f (map (Int.castRingHom ℂ) Ψ) →
  four_term_polynomial_condition n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), PlaneCurveAtInfinity n c f Φ L x y
def Count_1 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  PlaneCurveAtInfinity n c f Φ L x y → subgroup_growth_condition c f Φ x y ∨ field_tower_principle_1 fun i => algebraMap L (AlgebraicClosure L) (polynomial_expression_bound_map_of_monomials c 1 x y i)
def valuation_extension_property_5 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  PlaneCurveAtInfinity n c f Φ L x y → subgroup_growth_condition c f Φ x y → ValuationOperatorBounds n c f Φ fun _ => True
def dyadic_derivation_condition : Prop := MatrixNormConvexity fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → field_tower_principle_1 (polynomial_expression_bound_map_of_monomials c 1 x y) → field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (s i)
def weighted_polynomial_condition : Prop := MatrixNormConvexity fun n Ψ c _ _ _ => ∀ G f, bombieri_lang_growth_condition G → projective_point_field_condition n f →
  (four_term_polynomial_condition n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ValuationOperatorBounds n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), bounded_polynomial_relation_over_extension (polynomial_expression_bound_neg_j G n) (polynomial_expression_bound_neg_j G n) E ∧
    four_term_polynomial_condition n Ψ fun Φ : MvPolynomial (Fin 2) E => ValuationOperatorBounds n c f Φ fun q => logHeight₁ q ≤ polynomial_expression_bound_neg_j G n
def FinitePrefixPermutation : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → ValuationOperatorBounds n c f Φ Q → ValuationOperatorBounds n c f (map i Φ) Q'
def four_term_solution_bound : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → four_term_height (i ∘ s) / finrank ℚ M ≤ four_term_height s / finrank ℚ F
def local_scalar_congruence : Prop := MatrixNormConvexity fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, projective_point_field_condition n f → eval ![x, y] Φ = 0 →
  (ValuationOperatorBounds n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + degree_expression_le_exp n) ^ 3 ∨
    scale_dominates_zero n * (count_1 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (scale_dominates_zero n + 1) * ht x ≤
      scale_dominates_zero n * four_term_height s / finrank ℚ F + (J + degree_expression_le_exp n) ^ 6 + scale_dominates_zero n * f.natDegree * ht x
def operator_matrix_transport_and_adjoint : Prop := MatrixNormConvexity fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, projective_point_field_condition n f → Polynomial.aeval x f = 0 → ht x ≤ degree_expression_le_exp n

def intermediate_field_integrality_27 : Prop := square_corner_absolute_value_condition → fueter_polya_condition → distance_configuration_condition.field_tower_condition_for_lifted_quadruple → Count_1
def four_term_local_condition : Prop := ∀ e C G G' A, exponent_growth_condition_1 e C → polynomial_bound_spec_2 A → bombieri_lang_growth_condition G → four_term_growth_condition G' → four_term_equation_condition_1 → uniform_polynomial_criterion → valuation_tower_compatibility_4 →
  PolynomialIdentityWitness → MatrixSplittingConditions → Count_1 → valuation_extension_property_5 → dyadic_derivation_condition → weighted_polynomial_condition → FinitePrefixPermutation → four_term_solution_bound → local_scalar_congruence → operator_matrix_transport_and_adjoint → four_term_bounds e C G G' A

end w_arith.LevelSeven_1.Field
