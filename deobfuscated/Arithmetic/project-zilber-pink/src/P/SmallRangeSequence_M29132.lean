module

public import P.ExistsResidueSpecialization_M57832
public import P.Value_M32970
public import P.RadicalBoundCondition_M07174

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

abbrev truncate_ultrascale (R : UltrafilterScale) (n : ℕ) : UltrafilterScale := { R with n := n }

structure CoprimeTripleSequence (R : UltrafilterScale) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  eventually_distance_bound_of_rationality : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  inv_product_pos_and_le_inv_mul_pow : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure ThreeColorScaleFamily (R : UltrafilterScale) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 < (PadicComplexValuation.fin (u f)).depth R
  disjoint_span_image_1 : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))

attribute [instance] ThreeColorScaleFamily.fin

def subgroup_set_condition.τ (k : subgroup_set_condition) : Fin 7 → ℝ≥0 := ![k.residue_mass, k.theta_sign_exponent, k.residue_mass, k.theta_sign_exponent, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : WittCoordinateLift prime_measure_index_1 := ![algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, 0, 0, 0, 0, 0]
def z₂ : WittCoordinateLift prime_measure_index_1 := ![algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, 0, 0, 0]
def valuation_subring_coordinate_criterion (u u' : ℕ → ℕ) : WittCoordinateLift prime_measure_index_1 := ![algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, 0, 0, algebraic_relation_of_cofinite_specializations u, algebraic_relation_of_cofinite_specializations u', algebraic_relation_of_cofinite_specializations u]
def mixed_monomial_coordinate (u : ℕ → ℕ) : WittCoordinateLift prime_measure_index_1 := ![algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, algebraic_relation_of_cofinite_specializations a, algebraic_relation_of_cofinite_specializations b, 0, 0, algebraic_relation_of_cofinite_specializations u]
end Points

abbrev finite_family (V : Type) := BoundedLatticePairs (SevenIndexConstraint V) × BoundedLatticePairs (SevenIndexConstraint V)

namespace subgroup_set_condition
variable (k : subgroup_set_condition) {R : UltrafilterScale} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)) := .atom (.t (z₁ a b) tendsto_of_flat_valuation_transfer (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def scale_family_coordinate_list (F : ThreeColorScaleFamily R k.r₀ a b c) (f : F.ι) : List (finite_family (WittCoordinateLift prime_measure_index_1)) :=
  let z := valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def indexed_witt_list (a b c : ℕ → ℕ) (v : Fin 3) : List (finite_family (WittCoordinateLift prime_measure_index_1)) :=
  let z := mixed_monomial_coordinate a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) tendsto_of_flat_valuation_transfer (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def encard_bounded_polynomial_pairs_le (F : ThreeColorScaleFamily R k.r₀ a b c) : List (finite_family (WittCoordinateLift prime_measure_index_1)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.scale_family_coordinate_list F)) ++ k.indexed_witt_list a b c 1 ++ k.indexed_witt_list a b c 2
def valuation_specialization (a b : ℕ → ℕ) : finite_family (WittCoordinateLift prime_measure_index_1) := (k.S₂ a b, up _ k.k₂)
structure WeightParameterBounds : Prop where
  θ : 0 < k.θ
  residue_mass : 0 < k.residue_mass ∧ k.residue_mass ≤ 1
  theta_sign_exponent : 1 / 2 < k.theta_sign_exponent ∧ k.theta_sign_exponent ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end subgroup_set_condition

def SevenIndexConstraint.SmallRangeSequence (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0) : SevenIndexConstraint (WittCoordinateLift prime_measure_index_1) → Prop
  | .t z _ _ => Pri_101.SmallRangeSequence R τ z
  | .c _ _ => True

def RankedValueSpace.ev {X : determinant_product_equations} {R : UltrafilterScale} {τ} (W : RankedValueSpace X R τ) (s : RationalUltrascale) (x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1))) : W.𝔏 :=
  (x.is_homogeneous_bind_bihomogeneous (s.S R.n)).eval W.val

end Ari_102.Pri_101
