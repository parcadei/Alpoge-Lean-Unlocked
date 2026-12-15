import P.SquareCornerBounds_M83745
import P.BoundedFiltration_M77482
import P.FiniteRelationWitnesses_M99403

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

namespace ProjectiveVarieties_1.E

section CMFieldProperties_1
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def GeneratedFunctionAlgebra (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def point_lies_in_open (Z : Set L) (b : ℕ) (H : J → is_polynomial_map N L) (f : is_polynomial_map N L) : Prop := ∃ q : J → is_polynomial_map N L, (∀ j, GeneratedFunctionAlgebra Z b (q j)) ∧ f = ∑ j, q j * H j

def exists_character_of_lie_compatibility (c : ℕ) (G : J → is_polynomial_map N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → is_polynomial_map N L := Sum.elim G fun u => row_100 G u.1 u.2

def exists_uniform_residue_bound (y : ι → L) : Set L := insert 0 (Set.range y)

def slice_intersection_dimension_bound (F : matrix_coordinate_polynomial s N L) (z : RelationTerm s N → L) : is_polynomial_map N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def WittCoordinateLift (G : J → is_polynomial_map N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def polynomial_map_bounds (n a b e : ℕ) (G : J → is_polynomial_map N L) : Prop := ∃ γ : map_111 N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, WittCoordinateLift G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def bounded_polynomial_map_family (c d e : ℕ) (G : J → is_polynomial_map N L) : Prop := ∀ x, WittCoordinateLift G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (row_100 G ι κ) ≠ 0 ∧ ∀ j, point_lies_in_open Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def polynomial_map_degree_bounds (d e : ℕ) (G : J → is_polynomial_map N L) : Prop := (∀ l : Fin N → L, (∀ x, WittCoordinateLift G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → is_polynomial_map N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, WittCoordinateLift G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, WittCoordinateLift G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : is_polynomial_map N L, f.IsHomogeneous d → (∀ x, WittCoordinateLift G x → eval x f = 0) → point_lies_in_open Set.univ 0 G f

def WeightedFiberEstimate (n d a b e : ℕ) (G : Fin (s + 1) → is_polynomial_map N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, transform_matrix_polynomial Y (analytic_germ_comparison_1 G) = 0 → Y = 0) ∧ bounded_polynomial_map_family (N - (n + 1)) d e G ∧ polynomial_map_degree_bounds d e G ∧
    ((∀ l, point_lies_in_open Set.univ e (exists_character_of_lie_compatibility (N - (n + 1)) G) (X l ^ e)) → polynomial_map_bounds n a b e G)

def coordinate_polynomial_bound (Z : Set L) (c e : ℕ) (F : matrix_coordinate_polynomial s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → RelationTerm s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (transform_matrix_polynomial Y F) = Y u.1 u.2) ∧
      ∀ l, point_lies_in_open Z e (exists_character_of_lie_compatibility c fun t => slice_intersection_dimension_bound F (z t)) (X l ^ e)

def witt_lift_polynomial_map_filtration_condition (Z : Set L) (n a b e e' : ℕ) (G : J → is_polynomial_map N L) (γ : map_111 N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ GeneratedFunctionAlgebra Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → is_polynomial_map N L,
      (∀ u, GeneratedFunctionAlgebra Z e (h u) ∧ ∀ j, point_lies_in_open Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, point_lies_in_open Z e G (X l ^ k - ∑ u, h u * row_100 G u.1 u.2)) ∧
    (∃ k ≤ e, point_lies_in_open Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, point_lies_in_open Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def Mat_100 (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def has_right_inverse_common_zero_rows (Z : Set L) (e : ℕ) (G : J → is_polynomial_map N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, Mat_100 Z e (P i j) ∧ Mat_100 Z e (P' i j)

def polynomial_map_bounds_at (n a b e : ℕ) (G : J → is_polynomial_map N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ EffectiveForm_1.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, witt_lift_polynomial_map_filtration_condition {t | EffectiveForm_1.Val e y (u * t)} n a b e e' G γ) ∧ has_right_inverse_common_zero_rows {t | EffectiveForm_1.Val e y (u * t)} e G

def TranslatedFrame (e : ℕ) (F : matrix_coordinate_polynomial s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, NaturalScalarFamilyCondition e y (g i j)) ∧ ∀ α, NaturalScalarFamilyCondition e τ ((matrix_action_on_polynomial g F).coeff α)

open Classical in
def ordered_iso_mul_inv (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def tuple_eval (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def has_bounded_period_chart_presentation (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveForm_1.IndependentTriple E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, bounded_family_relation e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ bounded_family_relation e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ bounded_family_relation e y (z l) ∧ EffectiveForm_1.LocalPeriodChart e ξ (z l) (v l) ∧ ∀ h a, bounded_family_relation e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    AuxiliaryPolynomialBounds e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t h ∘ u.2))) (fun _ _ => 0) ∧
    AuxiliaryPolynomialBounds e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => tuple_eval (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end CMFieldProperties_1

def homogeneous_linear_nonvanishing_condition : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (is_polynomial_map N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → is_polynomial_map N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : is_polynomial_map (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → is_polynomial_map N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, power_series_evaluation_condition I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def derivation_det_mul_integral_mem_adjoin : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → is_polynomial_map N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (row_100 G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def compact_chart_comparison (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → is_polynomial_map N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → is_polynomial_map N k), (∀ j, (G j).IsHomogeneous d) →
    IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (gen G)) → Q N n a b k J G

def SzpiroConjectureSharp_1 : Prop := compact_chart_comparison fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ IsSaturated_1 (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (row_100 G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def IterateUpperBound : Prop := compact_chart_comparison fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (exists_character_of_lie_compatibility (N - (n + 1)) G)) →
  ∃ γ, ExponentialIntegrabilityBounds n a b e (gen G) γ

def uniform_polynomial_map_criterion (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → is_polynomial_map N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → is_polynomial_map N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def intermediate_field_valuation_extension_condition_3 : Prop := uniform_polynomial_map_criterion fun _ d _ _ _ _ G => ∀ c, polynomial_map_family_bound c G ↔ ∀ e, bounded_polynomial_map_family c d e G

def degree_bounds_iff_direction_ideal_and_span : Prop := uniform_polynomial_map_criterion fun _ d k _ _ _ G => ∀ c, polynomial_map_family_bound c G → ((∀ e, polynomial_map_degree_bounds d e G) ↔ polynomial_direction_condition_1 (gen G) ∧
  linear_form_gluing_mod_ideal (exists_nsmul_mem_lattice_span (gen G)) ∧ ∀ f ∈ exists_nsmul_mem_lattice_span (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def witt_lift_valuation_extension_condition : Prop := uniform_polynomial_map_criterion fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → polynomial_map_family_bound (N - (n + 1)) G →
  (polynomial_map_bounds n a b e G ↔ ∃ γ, ExponentialIntegrabilityBounds n a b e (gen G) γ)

def cone_transform_iff_weighted_fiber_estimates : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → is_polynomial_map N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (cone_transform_condition n d a b (analytic_germ_comparison_1 G) ↔ ∀ e, WeightedFiberEstimate n d a b e G)

def intermediate_field_valuation_condition_11 : Prop := val_166 fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → is_polynomial_map N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ power_series_evaluation_condition (gen G) φ x) →
    ∀ e ≥ c, ∀ f : is_polynomial_map N k, f.IsHomogeneous e → f ∈ gen G

def field_valuation_estimate : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : matrix_coordinate_polynomial s N K), matrix_polynomial_degree_bound d F →
  (∀ Z, coordinate_polynomial_bound Z c e F → coordinate_polynomial_bound (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    coordinate_polynomial_bound Z c e (map φ F) → iterated_derivative_bound c d O F

def bounded_polynomial_family_lift : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → is_polynomial_map N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (has_right_inverse_common_zero_rows Z e (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) → polynomial_direction_condition_1 (gen G)) ∧ ∀ γ, n + 1 ≤ N → witt_lift_polynomial_map_filtration_condition Z n a b e e' (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) γ →
    polynomial_map_family_bound (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ ExponentialIntegrabilityBounds n a b e' (gen G) γ₀

def eventual_polynomial_filtration_base_change : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → is_polynomial_map N K), n + 1 ≤ N →
  polynomial_family_bounds n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : map_111 N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → witt_lift_polynomial_map_filtration_condition Z n a b e e' (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) fun l S => map φ (γ l S)

end ProjectiveVarieties_1.E
