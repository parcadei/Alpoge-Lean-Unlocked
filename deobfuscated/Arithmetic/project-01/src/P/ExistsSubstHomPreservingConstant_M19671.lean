import P.FieldRangeLeOfRatiosGenerate_M86899
import P.SquareCornerBounds_M87876

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField Set
open Filter hiding map
open UniformBounds_1 (lie_valuation_induction uniform_hypersurface_condition universal_height_condition is_valuation_minimal ht)
open SmoothHypersurfaces_1.EffectiveForm_1 (val_166)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open E291425 (Place_1 IsCurveFunctionField finrank_adjoin_le_card_of_galois_labels)
open Fintype (card)
section differential_membership_iff
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def adjoin_image_eq_top_of_base_change (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def coefficient_degree_condition (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def specialize_coefficients (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def scaled_from_cols_weight_le (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def exists_subst_hom_preserving_constant (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def NormalizedMultiplicativeWeight (v : Place_1 k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.domain_vector_condition (α j - algebraMap k K (t j)) 1
def ProjectiveBoxChart (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsCurveFunctionField k E) (α : ν → E) (v v' : Place_1 k E), NormalizedMultiplicativeWeight v α x ∧ NormalizedMultiplicativeWeight v' α x' ∧ ∀ w t, NormalizedMultiplicativeWeight w α t → t ∈ X
variable (k) (y : ι → K)
def specialization_height_pow_condition (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), coefficient_degree_condition δ P → adjoin_image_eq_top_of_base_change O (specialize_coefficients y P) = ht y O ^ δ
def sum_sq_norm_inner_matrix_mul_vec_eq (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def ideal_tuple_condition (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), coefficient_degree_condition δ P ∧ sum_sq_norm_inner_matrix_mul_vec_eq k y F = C c * specialize_coefficients (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, specialization_height_pow_condition k y O → O.valuation φ * adjoin_image_eq_top_of_base_change O F ≤ adjoin_image_eq_top_of_base_change O G * ht y O ^ g
def BoundedMatrixComparison (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end differential_membership_iff
def derivation_tower_condition (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  universal_height_condition fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def projective_box_power_comparison : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), adjoin_image_eq_top_of_base_change O (F * G) = adjoin_image_eq_top_of_base_change O F * adjoin_image_eq_top_of_base_change O G
def valuation_extension_condition_170 : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, specialization_height_pow_condition k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def coeff_mem_adjoin_and_nonzero_criterion : Prop := derivation_tower_condition fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (sum_sq_norm_inner_matrix_mul_vec_eq k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, ideal_tuple_condition k y δ F)
def ideal_tuple_product_and_comparison_laws : Prop := derivation_tower_condition fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), ideal_tuple_condition k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', ideal_tuple_condition k y δ F → (∀ G, ideal_tuple_condition k y δ' G → ideal_tuple_condition k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), ideal_tuple_condition k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def tagged_matrix_inverse_separation_condition : Prop := derivation_tower_condition fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, scaled_from_cols_weight_le (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), ideal_tuple_condition k y δ B ∧ (∀ c, Le k y 0 (scaled_from_cols_weight_le (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, ideal_tuple_condition k y δ (scaled_from_cols_weight_le (algebraMap k K c) R)
def substitution_intermediate_valuation_condition : Prop := root_coordinate_subspace.derivation_tower_condition_1 fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (finrank_adjoin_le_card_of_galois_labels k ψ) → Place_1 k E) (t : Fin (finrank_adjoin_le_card_of_galois_labels k ψ) → ν → k),
  scaled_from_cols_weight_le c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.domain_vector_condition (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, NormalizedMultiplicativeWeight (v i) (e • α) (t i)
def projective_box_power_comparison_1 : Prop := derivation_tower_condition fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, ideal_tuple_condition k y δ (∑ j, t j • μ j)) → ProjectiveBoxChart X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def subst_hom_valuation_extension : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def valued_field_transfer_condition : Prop := uniform_hypersurface_condition fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | eval_eq_zero_of_mapped_theta_vanishing k ξ ≤ eval_eq_zero_of_mapped_theta_vanishing k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ ProjectiveBoxChart X x s)
def period_tuple_condition : Prop := val_166 fun σ B => uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ ProjectiveBoxChart X x s
def intermediate_field_elimination_condition_1 : Prop := uniform_hypersurface_condition fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), coefficient_degree_condition δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def valuation_extension_condition_17 : Prop := val_166 fun σ B => uniform_hypersurface_condition fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), coefficient_degree_condition δ P ∧ exists_subst_hom_preserving_constant t N = C c * P}
def substitution_valuation_extension_condition : Prop := derivation_tower_condition fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → adjoin_image_eq_top_of_base_change O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, sum_sq_norm_inner_matrix_mul_vec_eq k y (∑ j, t j • μ j) = specialize_coefficients (algebraMap K _ ∘ y) (exists_subst_hom_preserving_constant t N)
def valuation_ring_condition_of_equal_heights : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, BoundedMatrixComparison k x σ O b → specialization_height_pow_condition k y O
def integer_matrix_family_condition : Prop := val_166 fun s B => universal_height_condition fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → Bou_100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, BoundedMatrixComparison k x σ O b → O.valuation φ * sup_coordinate_valuation O (U j) ^ J ≤ sup_coordinate_valuation O (U i) ^ J * ht x O ^ g
def matrix_family_of_valuation_compatibility : Prop := subst_hom_valuation_extension → substitution_valuation_extension_condition → valuation_extension_condition_17 → period_tuple_condition → projective_box_power_comparison_1 → valuation_ring_condition_of_equal_heights → integer_matrix_family_condition
end UniformPoints_1
