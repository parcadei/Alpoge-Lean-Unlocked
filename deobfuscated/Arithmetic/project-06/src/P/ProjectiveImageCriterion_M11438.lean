module
public import P.ValuationIntegralityCriterion_M78463
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_arg_4229 : Fintype σ]
  [h_arg_6729 : DecidableEq σ]
  [h_arg_4430 : Fintype ν]
  [h_arg_12113 : DecidableEq ν]
  [h_arg_7243 : Fintype B]
  [h_arg_11370 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_arg_4229 System.h_arg_6729 System.h_arg_4430 System.h_arg_12113 System.h_arg_7243 System.h_arg_11370

namespace System
variable (S : System)

def CubicSplittingHeightData {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def min_115 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, fib_104 S.β x (S.β (.inl s)) + ε * ∑ b, fib_104 S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional_1 {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ projective_point_field_condition (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def derivation_scalar_integrality (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v →
    S.Exceptional_1 e x ∨ logHeight (S.min_115 v) ≤ S.rhs ε C x

def valid_leading_assignment (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def leading_coordinate_condition_1 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def leading_coordinate_height_bound (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v →
    S.leading_coordinate_condition_1 lead x → S.Exceptional_1 e x ∨ logHeight (S.min_115 v) ≤ S.rhs ε C x

abbrev IndependentTriple (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def triple_frame_value {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.IndependentTriple lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def evaluate_indexed_coordinates {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.IndependentTriple lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.triple_frame_value lead x k t).det

structure ProjectiveImageCriterion (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  lead_mul_upper_triangular : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  coordinate_inl_eq_ratio : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.IndependentTriple lead
  dual : ∀ j s, P.aev_100 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ProjectiveImageCriterion.gen {S : System} {lead : S.B → S.σ} (M : S.ProjectiveImageCriterion lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def finite_projective_image_cover (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ProjectiveImageCriterion lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ projective_point_field_condition (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : FieldValuedPoint (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def number_field_polynomial_criterion : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.derivation_scalar_integrality ε e C) → ValuationIntegralityCriterion

def arithmetic_elimination_condition_1 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.valid_leading_assignment lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.leading_coordinate_height_bound lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.derivation_scalar_integrality ε e C

def projective_number_field_polynomial_condition : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.CubicSplittingHeightData x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def polynomial_size_arithmetic_bound_1 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead →
  ∃ (k : ℕ) (M : Fin k → S.ProjectiveImageCriterion lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def degree_radius_condition : Prop := ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∀ (M : S.ProjectiveImageCriterion lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ projective_point_field_condition (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : FieldValuedPoint M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def finite_projective_image_cover_of_valid_lead : Prop := polynomial_size_arithmetic_bound_1 → degree_radius_condition → ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → S.finite_projective_image_cover lead

def minor_relation_height_le_adelic_add_fiber_heights : Prop := ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v →
    S.leading_coordinate_condition_1 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (a w) t ≠ 0) ∧
      (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (b w) t ≠ 0) ∧
      logHeight (S.min_115 v) ≤ adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b +
        ∑ s, fib_104 S.β x (S.β (.inl s)) + c * finrank ℚ F

def projective_image_height_discriminant_estimate : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.ProjectiveImageCriterion lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : FieldValuedPoint M.P.K F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (a w) t ≠ 0) →
        (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (b w) t ≠ 0) →
        adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def projective_image_estimate_of_admissible_error : Prop := admissible_error_bound Set.univ (fun C L => C * (1 + L)) → projective_image_height_discriminant_estimate

def log_height_le_sum_fiber_heights : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, fib_104 β x b

def polynomial_complexity_condition_6 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → S.finite_projective_image_cover lead) → minor_relation_height_le_adelic_add_fiber_heights →
  projective_image_height_discriminant_estimate → log_height_le_sum_fiber_heights → projective_number_field_polynomial_condition →
    ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.leading_coordinate_height_bound lead ε e C

theorem place_bound_reduction (curve_equation_bounds : field_valued_point_place_bound_condition) (dual : number_field_arithmetic_condition_7) (contraction : InjectiveCommutingContraction) (gate : finite_index_univ)
    (exists_supported_symplectic_reduction : number_field_height_bound_condition) (bounded_forms : number_field_polynomial_criterion) (normal : arithmetic_elimination_condition_1) (euler : projective_number_field_polynomial_condition)
    (components : polynomial_size_arithmetic_bound_1) (exit : degree_radius_condition) (covering : finite_projective_image_cover_of_valid_lead) (exists_finsupp_finite_place_exponents : minor_relation_height_le_adelic_add_fiber_heights)
    (frames : projective_image_estimate_of_admissible_error) (eventually_uniform_galois_estimate : log_height_le_sum_fiber_heights) (bound : polynomial_complexity_condition_6) : ValuationIntegralityCriterion :=
  bounded_forms fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) exists_finsupp_finite_place_exponents (frames (exists_supported_symplectic_reduction dual contraction _ (gate curve_equation_bounds))) eventually_uniform_galois_estimate euler
      S lead hl ε hε

end w_arith.V.ValuationIntegralityCriterion
