module
public import P.DifferentialExpression_M29544
public import P.ExistsEmbeddingTensorRetraction_M93004
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

structure witt_homogeneous_certificate (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace witt_homogeneous_certificate
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : witt_homogeneous_certificate r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def coordinate_derivation (l : Fin (r + 1)) : K := X.W (.inr l)

def coordinate_weight (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.coordinate_derivation l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.coordinate_weight (X.J s t) t').det

structure CubicSplittingHeightData [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  gen_eq_adjoin_of_range_eq : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, Alg_102 g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.coordinate_derivation t') = if t = t' then 1 else 0
  bounded : ∀ i b l, Bounded_1 g (X.q i b l)
  value_at_origin_eq_one : X.coordinate_derivation X.o = 1
  exists_chart_for_parameter_fiber : ∀ b, X.coordinate_derivation b ≠ 0 → (∀ l ∈ X.Λ b, X.coordinate_derivation l ≠ 0) ∧ ∀ i t, X.coordinate_weight i t = differential_expression (X.Λ b) b X.coordinate_derivation
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.coordinate_derivation j / X.coordinate_derivation b) (X.q i b l)) (X.D t)
  coeff_none_ne_zero : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def tangent_minor_cross_identity (b l : Fin (r + 1)) : K := X.coordinate_derivation l / X.coordinate_derivation b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.tangent_minor_cross_identity b)) (X.q i b l)

def thr_101 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.tangent_minor_cross_identity b l else X.tangent_minor_cross_identity b l

def weighted_norm_mul_le (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.thr_101 b ε l

def valuation_comparison_of_linear_forms (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.thr_101 b ε (φ t)

open Classical in
def adapted_derivation_basis (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, aev_100 (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, aev_100 (.inr t) = X.D t

variable {F : Type} [Field F]

def based_coordinate (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def projective_coefficient (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (based_coordinate x b)) (X.q i b l)

def signed_based_coordinate (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + based_coordinate x b l else based_coordinate x b l

def valuation_unit_chart_of_integral (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.signed_based_coordinate x b ε l

def local_coordinate_choice (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.signed_based_coordinate x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev exists_embedding_tensor_retraction : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := number_field_valuation_condition_17.extend_finite_family X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def exi_114 (hX : X.CubicSplittingHeightData g) (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : AbcStatement_1.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.exists_embedding_tensor_retraction
  x_zero := by simp [number_field_valuation_condition_17.extend_finite_family]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [number_field_valuation_condition_17.extend_finite_family] at h
    | succ b => exact number_field_valuation_condition_17.indexed_coordinate_ne_zero_1 X.W _ (by simpa [number_field_valuation_condition_17.extend_finite_family] using h)
  integral_comparison_eq := (number_field_valuation_condition_17.adjoin_extended_family_eq X.W).trans hX.gen_eq_adjoin_of_range_eq
  n := Fintype.card (X.U ⊕ X.T)
  aev_100 := aev_100.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def height_index_map (hX : X.CubicSplittingHeightData g) (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.exi_114 hX aev_100).n → Fin ((X.exi_114 hX aev_100).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def splitting_coordinates (hX : X.CubicSplittingHeightData g) (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.exi_114 hX aev_100).n → (X.exi_114 hX aev_100).K :=
  fun i => X.valuation_comparison_of_linear_forms b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end witt_homogeneous_certificate

end Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data
