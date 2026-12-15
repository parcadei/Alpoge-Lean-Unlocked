module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section
namespace w_arith.erdos_szemeredi_conjecture_1
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def derivation_expansion_comparison (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def four_point_expression (a b c u : Fin 2 → F) : F := derivation_expansion_comparison a u * derivation_expansion_comparison b c / (derivation_expansion_comparison a b * derivation_expansion_comparison u c)
def pair_family_condition {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → derivation_expansion_comparison (x i) (x j) ≠ 0
def four_point_invariant {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := four_point_expression (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def permuted_coordinate_product {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, derivation_expansion_comparison (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure HomogeneousBinaryMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace HomogeneousBinaryMap
variable {δ : ℕ} (f : HomogeneousBinaryMap F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def projective_iterates_proportional (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ derivation_expansion_comparison (f.lift^[i] x) (f.lift^[j] x) = 0
def binary_map_bound_condition (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def FilteredMatrixExpansion (g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def MatrixNormConvexity : Prop := f.projective_iterates_proportional ![0, 1] ∧ f.projective_iterates_proportional ![1, 1] ∧ f.projective_iterates_proportional ![1, 0]
def IntegralConjugateFamily : Prop := f.MatrixNormConvexity ∧ ∀ g M, f.FilteredMatrixExpansion g M → g.MatrixNormConvexity → f.size ≤ g.size
def RelatedMatrixImages : Prop := f.IntegralConjugateFamily ∧ IntermediateField.adjoin ℚ {t : F | f.projective_iterates_proportional ![t, 1]} = ⊤
end HomogeneousBinaryMap

def uniform_boundedness_of_preperiodic_points : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition B
def dedekind_weight_condition_2 : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition B
def dedekind_weierstrass_condition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def uniform_torsion_card_bound_of_projective_map : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def pair_family_height_1 (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (four_point_invariant x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def pair_family_height (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (four_point_invariant x q)
def binary_form_degree_condition (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def weierstrass_integrality_condition_4 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), binary_form_degree_condition G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + ε * pair_family_height x + log |(discr F : ℝ)| + C
def binary_form_exceptional_height_bound : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), binary_form_degree_condition G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + ε * pair_family_height x + C * (1 + log |(discr F : ℝ)|)
def dedekind_field_hypothesis : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  pair_family_condition x → pair_family_height x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_coordinate_product x) - pair_family_height_1 x) +
    10 * k ^ 2 * pair_family_height_1 x + C * finrank ℚ F
def ResidueFieldSpecialization : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousBinaryMap F δ, f.RelatedMatrixImages → f.binary_map_bound_condition B) → uniform_boundedness_of_preperiodic_points
def weierstrass_integral_model_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : HomogeneousBinaryMap F δ, f.IntegralConjugateFamily → f.binary_map_bound_condition B) → ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition B
def log_height_le_mul_binary_map_size : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ) x,
  f.projective_iterates_proportional x → logHeight x ≤ C * f.size
def number_ring_ideal_factorization_condition : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def dedekind_arithmetic_condition_9 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), pair_family_condition x → (∀ i, f.projective_iterates_proportional (x i)) → pair_family_height_1 x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : HomogeneousBinaryMap F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def IntegralZeroSetBounds : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ),
  f.IntegralConjugateFamily → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.projective_iterates_proportional (u i)) →
    (∀ s, pair_family_condition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ pair_family_height (choice f u s)
def DifferentialCoordinateSystem : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, binary_form_degree_condition G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ), ¬ f.binary_map_bound_condition B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.projective_iterates_proportional (u i)) ∧ ∀ s, pair_family_condition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def dedekind_field_condition : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def PoleBoundData : Prop := weierstrass_integrality_condition_4 → dedekind_field_hypothesis → ResidueFieldSpecialization → log_height_le_mul_binary_map_size → number_ring_ideal_factorization_condition → dedekind_arithmetic_condition_9 → IntegralZeroSetBounds → DifferentialCoordinateSystem →
  dedekind_field_condition → uniform_boundedness_of_preperiodic_points
def weierstrass_local_bound : Prop := binary_form_exceptional_height_bound → dedekind_field_hypothesis → weierstrass_integral_model_condition → log_height_le_mul_binary_map_size → dedekind_arithmetic_condition_9 → IntegralZeroSetBounds → DifferentialCoordinateSystem →
  dedekind_field_condition → dedekind_weight_condition_2
def weierstrass_global_bound_1 : Prop := (AbcStatement_1.chart_fiber_height_condition → weierstrass_integrality_condition_4) ∧ (AbcStatement_1.parameter_fiber_height_condition → binary_form_exceptional_height_bound)
def weierstrass_reduction_condition_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : HomogeneousBinaryMap F 4, f.binary_map_bound_condition B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end w_arith.erdos_szemeredi_conjecture_1
