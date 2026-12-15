import P.WittCoordinateLift_M60296
import P.CompatibilityOfLocalConditions_M57935
import P.ExistsLipschitzRemainder_M43994
import P.IsIntegralOfPrimeLocalTests_M07877
import P.RankedValueSpaceOfPolynomialRelations_M49435
import P.ExistsBoundedAnnihilatorOfAeval_M43443

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace
open IntermediateField E291425 ValuedFieldExtensions_6 UniformBounds_1 GT Set NumberField Module Height
open Real (log posLog)
section differential_membership_iff
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def idempotent_transform_condition (v : Place_1 k E) (ζ : E) : Prop := v.valuation_pow_degree_le_of_total_degree_le ζ < 0 ∧ ∀ v' : Place_1 k E, v' ≠ v → v'.domain_vector_condition ζ 0
variable (k) in
def IntegralLieBracketBasis (t ω : E) (d : ℕ) : Prop := ∀ v : Place_1 k E, v.domain_vector_condition ω (d * min (v.valuation_pow_degree_le_of_total_degree_le t) 0)
def lam (ζ : Place_1 k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : Place_1 k E) : ℝ := posLog (w (p (ζ v))) / (-v.valuation_pow_degree_le_of_total_degree_le (ζ v) : ℤ)
def HeightAxioms [NumberField F] (ζ : Place_1 k E → E) (p : E → F) (v : Place_1 k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.valuation_pow_degree_le_of_total_degree_le (ζ v) : ℤ)
open Classical in
def exists_column_choice_for_det_product {σ : Type} (j : E) (u : σ → E) (v : Place_1 k E) : ℤ := -v.valuation_pow_degree_le_of_total_degree_le j - if ∃ i, v.valuation_pow_degree_le_of_total_degree_le (u i) ≠ 0 then 1 else 0
def nonarchimedean_sum_le_of_forall_le {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  pointwise_sum_mem (fun w => log (isi_100 w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def SquareCornerBounds (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), WittCoordinateLift ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def uniform_number_field_property_2 (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), WittCoordinateLift ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end differential_membership_iff
def affine_embedding_principle (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [IsCurveFunctionField k E], q k E
def derivation_tower_condition_1 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := affine_embedding_principle fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def BoundedPolynomialMatrixData (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), affine_embedding_principle fun k E _ _ _ => ∀ p : R → E, WittCoordinateLift ℤ G p → q C k E p (∑ c ∈ T, finrank_adjoin_le_card_of_galois_labels k (p (algebraMap Ω R c)))

def divisor_space_independent_family_bound : Prop := derivation_tower_condition_1 fun k E _ _ _ t => ∀ (ω : Fin (finrank_adjoin_le_card_of_galois_labels k t) → E) (d : Fin (finrank_adjoin_le_card_of_galois_labels k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, IntegralLieBracketBasis k t (ω j) (d j)) →
  ∀ D : Place_1 k E →₀ ℕ, ∃ f : Fin (D.degree + finrank_adjoin_le_card_of_galois_labels k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)
def absolute_value_condition_56 : Prop := affine_embedding_principle fun k E _ _ _ => (∀ D : Place_1 k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - prime_matrix_condition_of_siegel_geometry k E) → E, LinearIndependent k f ∧ ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : Place_1 k E →₀ ℕ, prime_matrix_condition_of_siegel_geometry k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : Place_1 k E, v.domain_vector_condition f (D' v - D v)) ∧
  (∀ v : Place_1 k E, ∃ ζ, idempotent_transform_condition v ζ ∧ finrank_adjoin_le_card_of_galois_labels k ζ ≤ prime_matrix_condition_of_siegel_geometry k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (finrank_adjoin_le_card_of_galois_labels k t) → E) (d : Fin (finrank_adjoin_le_card_of_galois_labels k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, IntegralLieBracketBasis k t (ω j) (d j)) → prime_matrix_condition_of_siegel_geometry k E + finrank_adjoin_le_card_of_galois_labels k t ≤ ∑ j, d j + 1
def valuation_reduction_principle : Prop := derivation_tower_condition_1 fun k E _ _ _ t => ∃ (ω : Fin (finrank_adjoin_le_card_of_galois_labels k t) → E) (d : Fin (finrank_adjoin_le_card_of_galois_labels k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, IntegralLieBracketBasis k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ prime_matrix_condition_of_siegel_geometry k E + finrank_adjoin_le_card_of_galois_labels k t ∧ ∀ r f, IntegralLieBracketBasis k t f r → ∃ c : Fin (finrank_adjoin_le_card_of_galois_labels k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def analytic_derivative_condition_66 : Prop := derivation_tower_condition_1 fun k E _ _ _ t => ∀ a d, IntegralLieBracketBasis k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def number_field_absolute_value_condition_17 : Prop := affine_embedding_principle fun k E _ _ _ => ∀ S : Finset (Place_1 k E), 2 * prime_matrix_condition_of_siegel_geometry k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : IsCurveFunctionField k E')
  (φ : E →ₐ[k] E') (S' : Finset (Place_1 k E')), exi_111 φ = 2 ∧ 2 * prime_matrix_condition_of_siegel_geometry k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : Place_1 k E', (∀ u, v.domain_vector_condition u 0 → w.domain_vector_condition (φ u) 0) → w ∈ S'
def product_locus_dimension_bound_1 : Prop := affine_embedding_principle fun k E _ _ _ => exists_bounded_eliminant_of_invariant_family k E = 2 - 2 * prime_matrix_condition_of_siegel_geometry k E

def intermediate_field_valuation_bound_6 : Prop := affine_embedding_principle fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : Place_1 k E, (∀ y ∈ Y, v.domain_vector_condition y 0) → v.domain_vector_condition a 0) →
  SquareCornerBounds k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def place_family_principle (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (Place_1 k E → E) → Prop) : Prop := affine_embedding_principle fun k E _ _ _ => ∀ ζ, (∀ v, idempotent_transform_condition v (ζ v)) → q k E ζ
def signed_level_compact_cover_criterion : Prop := place_family_principle fun k E _ _ _ ζ => ∀ (S : Finset (Place_1 k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.valuation_pow_degree_le_of_total_degree_le f = 0) → SquareCornerBounds k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.valuation_pow_degree_le_of_total_degree_le f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def valuation_approximation_condition_10 : Prop := place_family_principle fun k E _ _ _ ζ => ∀ (v₀ v : Place_1 k E) (y : E), ∀ δ > (0 : ℝ), uniform_number_field_property_2 k E fun _ _ _ p e =>
  |HeightAxioms ζ p v - HeightAxioms ζ p v₀| ≤ δ * HeightAxioms ζ p v₀ + e ∧ |logHeight₁ (p y) - finrank_adjoin_le_card_of_galois_labels k y * HeightAxioms ζ p v₀| ≤ δ * HeightAxioms ζ p v₀ + e
def absolute_value_condition_79 : Prop := place_family_principle fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : Place_1 k E → B) (S : Finset (Place_1 k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.valuation_pow_degree_le_of_total_degree_le (j β) = 0 ∧ ∀ i, v.valuation_pow_degree_le_of_total_degree_le (u β i) = 0) → uniform_number_field_property_2 k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, exists_column_choice_for_det_product (j (b v)) (u (b v)) v * HeightAxioms ζ p v ≤ nonarchimedean_sum_le_of_forall_le p j u a b' + e
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def etale_solution_specialization_lift : Prop := derivation_tower_condition_1 fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  WittCoordinateLift ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    finrank_adjoin_le_card_of_galois_labels k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (prime_matrix_condition_of_siegel_geometry k E + finrank_adjoin_le_card_of_galois_labels k t - 1 : ℕ) * log b + C)
def monomial_parameter_count_condition : Prop := affine_embedding_principle fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), WittCoordinateLift ℤ G p → ∀ a b,
    nonarchimedean_sum_le_of_forall_le p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : Place_1 k E → B, (∑ᶠ v, exists_column_choice_for_det_product (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * finrank_adjoin_le_card_of_galois_labels k (y i) + 4 * C * prime_matrix_condition_of_siegel_geometry k E

def representation_family_condition (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  lie_valuation_induction fun Ω R _ _ _ => ∀ n z D, uniform_derivation_property z D → q Ω R n z D
def number_field_absolute_value_condition_68 : Prop := representation_family_condition fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, eval_coordinate_pair D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), WittCoordinateLift ℤ G p → ∀ a b,
    nonarchimedean_sum_le_of_forall_le p (fun β => eval_coordinate_pair D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def algebraic_specialization_finrank_bound : Prop := lie_valuation_induction fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  BoundedPolynomialMatrixData Ω R fun C k _ _ _ _ p h => finrank_adjoin_le_card_of_galois_labels k (p y) ≤ C * (∑ i, finrank_adjoin_le_card_of_galois_labels k (p (s i)) + h)
def absolute_value_bound_condition_23 : Prop := representation_family_condition fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, eval_coordinate_pair D (u β) ≠ 0) → ∀ ε > (0 : ℝ), BoundedPolynomialMatrixData Ω R fun C k E _ _ _ p h =>
  ∀ b : Place_1 k E → B, (∑ᶠ v, exists_column_choice_for_det_product (p (eval_coordinate_pair D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, finrank_adjoin_le_card_of_galois_labels k (p (z i)) + C * (prime_matrix_condition_of_siegel_geometry k E + h)
def exists_valuation_preserving_comparisons : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), WittCoordinateLift ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def ultrafilter_weight_splitting_principle : Prop := lie_valuation_induction fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ sup_coordinate_valuation O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ UniformBounds_1.ht (fun c : T => algebraMap Ω R c) O * sup_coordinate_valuation O y
def etale_solution_of_paired_bounds : Prop := representation_family_condition fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, PairedRepresentationBounds D m (fun O => UniformBounds_1.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → EtaleSolution D O m g 1
def tagged_matrix_family_condition (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := representation_family_condition fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def number_field_place_condition_23 : Prop := tagged_matrix_family_condition fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, Log_1 D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, eval_coordinate_pair D u ≠ 0 ∧
  (uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (sup_coordinate_valuation O a * O.valuation (eval_coordinate_pair D u) ^ m) ^ A * sup_coordinate_valuation O x
def log_family_specialization_height_bound : Prop := tagged_matrix_family_condition fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, Log_1 D J x m a (f i)) → ∀ ε > (0 : ℝ), BoundedPolynomialMatrixData Ω R fun C k E _ _ _ p h =>
  (E291425.ht k (p ∘ f) : ℝ) ≤ m * count_1 k J (p ∘ x) + E291425.ht k (p ∘ a) + ε * (E291425.ht k (p ∘ x) + ∑ i, finrank_adjoin_le_card_of_galois_labels k (p (z i))) + C * (prime_matrix_condition_of_siegel_geometry k E + h)
def coordinate_height_bound_of_subset_condition : Prop := lie_valuation_induction fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → coordinate_subset_condition Ω J x →
  BoundedPolynomialMatrixData Ω R fun C k E _ _ _ p h => E291425.ht k (p ∘ x) ≤ (C * (2 * prime_matrix_condition_of_siegel_geometry k E + count_1 k J (p ∘ x) - 2 + h) : ℕ)
def coordinate_subset_iff_general_type : Prop := lie_valuation_induction fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), coordinate_subset_condition Ω univ x ↔ GeneralType_1 Ω R
def local_height_condition_27 : Prop := algebraic_specialization_finrank_bound → (log_family_specialization_height_bound → height_bound_with_error) ∧ (coordinate_height_bound_of_subset_condition → witt_lift_valuation_condition)
def parabolic_automorphism_condition_1 : Prop := parabolic_automorphism_condition → local_compatibility_valuation_condition → coordinate_subset_iff_general_type → coordinate_height_bound_of_subset_condition → Hyperbolic_1
def modular_matrix_condition_9 : Prop := dehomogenization_coeff_spec_1 → height_bound_with_error → vanishing_relation_or_matrix_point_bound
end root_coordinate_subspace
