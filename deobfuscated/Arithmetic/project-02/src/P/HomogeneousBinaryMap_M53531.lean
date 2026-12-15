module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def derivation_expansion_comparison (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def four_point_expression (a b c u : Fin 2 → F) : F := derivation_expansion_comparison a u * derivation_expansion_comparison b c / (derivation_expansion_comparison a b * derivation_expansion_comparison u c)

def pair_family_condition {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → derivation_expansion_comparison (x i) (x j) ≠ 0

def four_point_invariant {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  four_point_expression (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def permuted_coordinate_product {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, derivation_expansion_comparison (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure HomogeneousBinaryMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace HomogeneousBinaryMap

variable {δ : ℕ} (f : HomogeneousBinaryMap F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def projective_iterates_proportional (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ derivation_expansion_comparison (f.lift^[i] x) (f.lift^[j] x) = 0

def binary_map_bound_condition (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep}.encard ≤ B

def FilteredMatrixExpansion (g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def MatrixNormConvexity : Prop := f.projective_iterates_proportional ![0, 1] ∧ f.projective_iterates_proportional ![1, 1] ∧ f.projective_iterates_proportional ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def RelatedMatrixImages : Prop :=
  f.MatrixNormConvexity ∧ (∀ g M, f.FilteredMatrixExpansion g M → g.MatrixNormConvexity → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.projective_iterates_proportional ![t, 1]} = ⊤

end HomogeneousBinaryMap

def choice {δ k : ℕ} (f : HomogeneousBinaryMap F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def binary_form_degree_condition {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def pair_family_height_1 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (four_point_invariant x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def pair_family_height (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (four_point_invariant x q)

def dedekind_number_field_condition_26 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition B

end w_arith.uniform_boundedness_of_preperiodic_points
