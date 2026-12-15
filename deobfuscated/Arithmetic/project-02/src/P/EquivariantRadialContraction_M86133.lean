import P.FgAdjoinAndIsTranscendenceBasis_M98866
import P.HomogeneousVanishingBound_M21158

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open Module IntermediateFieldIndependence_2 IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def pointwise_sum_mem (c : k) (ψ : Place_1 k K → k) : k := ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), ψ y

def eq_zero_of_grid_vanishing (L : ℕ) : Set (Place_1 k K) := {P | P.finrank_le_sum_local_contributions 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def BlockNormalForm : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def Dua_100 (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def exists_eq_of_mixed_moments (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  pointwise_sum_mem X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section residue_polynomial_condition

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure TwoPointTestFunction : Prop where
  const : EventuallyFieldHom (U : Filter I) (B := fun _ => k) φ
  hom : EventuallyFieldHom (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def tends_to_order (Q : ∀ i, Place_1 k (F i)) (P : Place_1 k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def IndependentTriple (Q : ∀ i, Place_1 k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure PlaceSpecialization (sp : ∀ i, Place_1 k₀ F₀ → Place_1 k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).valuation_pow_degree_le_of_total_degree_le (Φ i f) = P.valuation_pow_degree_le_of_total_degree_le f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).finrank_le_sum_local_contributions n (Φ i f) ↔ P.finrank_le_sum_local_contributions n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, Place_1 k (F i), IndependentTriple U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  exists_theta_mem_mul_with_smul_identity : ∀ f, ∀ᶠ i in U, ∀ Q : Place_1 k (F i), Q.valuation_pow_degree_le_of_total_degree_le (Φ i f) ≠ 0 → ∃ P, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 ∧ Q = sp i P

end residue_polynomial_condition

def ultrafilter_extension_principle (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), TwoPointTestFunction U φ Φ → p I U k₀ F₀ k F φ Φ

def frame_extension_condition (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, Place_1 k₀ F₀ → Place_1 k (F i)) → Prop) : Prop :=
  ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, Place_1 k₀ F₀ → Place_1 k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → PlaceSpecialization U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def integral_extension_condition_1 : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def Fra_100 : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def field_polynomial_system_condition_1 : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, Place_1 k (F i),
  (IndependentTriple U Φ Q ∨ ∃ P : Place_1 k₀ F₀, tends_to_order U Φ Q P) ∧ ∀ P : Place_1 k₀ F₀, tends_to_order U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) ∧ (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) = P.valuation_pow_degree_le_of_total_degree_le f * (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def frame_index_condition : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def SubspaceDegree : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def exists_place_family_tending_to_order : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : Place_1 k₀ F₀, ∃ Q : ∀ i, Place_1 k (F i),
  tends_to_order U Φ Q P ∧ (∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) = 1) ∧ ∀ Q', tends_to_order U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def MarkedSubalgebraFamily : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, PlaceSpecialization U φ Φ sp

def padic_abelian_variety_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (Q : Place_1 k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.finrank_le_sum_local_contributions 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.finrank_le_sum_local_contributions 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.finrank_le_sum_local_contributions 0 (a j l : K)) → X.K Q = 0

def LevelIndexedCoordinateFamily : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, prime_matrix_condition_of_siegel_geometry k (F i) = prime_matrix_condition_of_siegel_geometry k₀ F₀

def ring_prime_ideal_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (w : ℕ),
  2 ≤ prime_matrix_condition_of_siegel_geometry k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = prime_matrix_condition_of_siegel_geometry k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (prime_matrix_condition_of_siegel_geometry k K) w)

def DifferentialExactness : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ prime_matrix_condition_of_siegel_geometry k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    Dua_100 X₀ w f → ∀ᶠ i in U, Dua_100 (X i) w fun j => Φ i (f j))

def differential_extension_condition_6 : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, PolynomialIdentityWitness (X i) (fun j => φ i (b j)) ↔ PolynomialIdentityWitness X₀ b) ∧
    (BlockNormalForm X₀ b → ∀ᶠ i in U, BlockNormalForm (X i) fun j => φ i (b j))

def intermediate_field_polynomial_condition_10 : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (h_loc_16503 : Place_1 k₀ F₀ → k₀) (ψ : ∀ i, Place_1 k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_loc_16503 P)) →
    ∀ᶠ i in U, pointwise_sum_mem (X i) (φ i c) (ψ i) = φ i (pointwise_sum_mem X₀ c h_loc_16503)) ∧
  (∀ z J f, ∀ᶠ i in U, exists_eq_of_mixed_moments (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (exists_eq_of_mixed_moments X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (eq_zero_of_grid_vanishing X₀ b L).Finite ∧
    ∀ᶠ i in U, eq_zero_of_grid_vanishing (X i) (fun j => φ i (b j)) L = sp i '' eq_zero_of_grid_vanishing X₀ b L

def WeightedSequenceRelations : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), PolynomialIdentityWitness X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, exi_114 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (exi_114 X₀ b u η)

def intermediate_field_valuation_comparison_1 : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, IsCurveFunctionField k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IsCurveFunctionField k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), TwoPointTestFunction U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def bombieri_lang_height_hypothesis : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [IsCurveFunctionField k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : IsCurveFunctionField k F) (j : F₀ →+* F), TwoPointTestFunction (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    TwoPointTestFunction (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def integral_extension_of_nonsingular_lift_data : Prop := Bou_101 → integral_extension_condition_1
def number_field_valuation_comparison_2 : Prop := Bou_101 → integral_extension_condition_1 → Fra_100
def independence_of_projective_valuation_bounds : Prop := Bou_101 → integral_extension_condition_1 → Fra_100 → Indep
def polynomial_adjoin_condition_3 : Prop := Bou_101 → field_polynomial_system_condition_1
def intermediate_field_polynomial_condition_95 : Prop := frame_index_condition
def subspace_degree_of_pairing_cone : Prop := Bou_101 → Fra_100 → Indep → field_polynomial_system_condition_1 → frame_index_condition → SubspaceDegree
def intermediate_field_polynomial_relation : Prop := Bou_101 → field_polynomial_system_condition_1 → SubspaceDegree → exists_place_family_tending_to_order
def marked_subalgebra_of_local_global_conditions : Prop := Bou_101 → field_polynomial_system_condition_1 → exists_place_family_tending_to_order → MarkedSubalgebraFamily
def intermediate_coordinate_condition : Prop := Bou_101 → TranscendentalPlaceData.valuation_extension_compatibility_1 → padic_abelian_variety_condition
def intermediate_relation_condition : Prop := Bou_101 → integral_extension_condition_1 → frame_index_condition → padic_abelian_variety_condition → LevelIndexedCoordinateFamily
def prime_ideal_condition_of_finite_submodule : Prop := Bou_101 → ring_prime_ideal_condition
def valuation_independence_bound_2 : Prop := Bou_101 → Indep → LevelIndexedCoordinateFamily → ring_prime_ideal_condition → DifferentialExactness
def differential_extension_of_arithmetic_product : Prop := Bou_101 → LevelIndexedCoordinateFamily → differential_extension_condition_6
def field_polynomial_system : Prop := Bou_101 → intermediate_field_polynomial_condition_10
def modular_independence_reduction_2 : Prop := Val.place_sum_eq_residue_sum → Val.InnerProductRingAction → DifferentialExactness → differential_extension_condition_6 → intermediate_field_polynomial_condition_10 → WeightedSequenceRelations
def bounded_valuations_of_tower_hypotheses : Prop := intermediate_field_valuation_comparison_1
def intermediate_field_polynomial_condition_56 : Prop := Bou_101 → intermediate_field_valuation_comparison_1 → Exists
def intermediate_field_condition_12 : Prop := Bou_101 → bombieri_lang_height_hypothesis

structure EquivariantRadialContraction : Prop where
  deriv : integral_extension_condition_1
  frames : Fra_100
  degree : SubspaceDegree
  exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily
  canon : LevelIndexedCoordinateFamily
  dim : ring_prime_ideal_condition
  filtered_piece_le_homogeneous_image : DifferentialExactness
  intermediate_field_differential_condition : differential_extension_condition_6
  fiber_card_prod_le_card_fin : intermediate_field_polynomial_condition_10
  encard_bounded_polynomial_pairs_le : WeightedSequenceRelations
  exists_of_small_exception : Exists
  extend : bombieri_lang_height_hypothesis

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
