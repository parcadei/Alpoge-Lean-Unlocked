import P.PrimeFamilyCompatibility_M09895

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

class Pol_100 where
  sz : ℕ → ℕ
  exi_138 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  eq_zero_of_grid_vanishing : ℕ → ℕ → ℕ → ℕ
  uniform_power_bound : ∀ d n M, eq_zero_of_grid_vanishing d n M ≤ fueter_polya_parameter_bound d n M

variable [Pol_100]

abbrev indexed_polynomial_data (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Pol_100.sz k)) × (Fin s → Fin (k * k * Pol_100.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def finite_type_polynomial_complexity_bound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n
    (ArithmeticGrowth.monomial_count_bound k s)
def bounded_complexity_index {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1))
    (m : ι) : Fin (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Pol_100.uniform_power_bound _ _ _))

section finite_variables_of_polynomial
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure RelationCountingBound : Prop where
  le : s ≤ k
  pos : 0 < ArithmeticGrowth.real_place_factor_1 k s
  count : ArithmeticGrowth.polynomial_weight_2 k s s / Pol_100.sz k < (ArithmeticGrowth.real_place_factor_1 k s / 2) ^ Fintype.card (RelationTerm
      (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s))
  theta : 3 ≤ ArithmeticGrowth.real_place_factor_1 k s * Pol_100.sz k
  eq_zero_of_grid_vanishing : finite_type_polynomial_complexity_bound ι n s k < Pol_100.sz k
  log : (k + 1 : ℝ) * Real.log ((ArithmeticGrowth.four_parameter_polynomial_complexity_bound (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ ArithmeticGrowth.degree_constant_3 k / k * Pol_100.sz k
  differential_membership_iff : (k + 2) ^ s * ((1 + (finite_type_polynomial_complexity_bound ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Pol_100.sz k

variable {ι κ φ s k}
def coordinate_norm (x : indexed_polynomial_data ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (Pol_100.sz k : ℝ≥0)
def prime_family_weight (x : indexed_polynomial_data ι φ s k) : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℝ≥0
  | .inl l => coordinate_norm x l
  | .inr (.inr (.inr (.inl (_, l)))) => coordinate_norm x l
  | _ => 1
def indexed_coordinate_weight (x : indexed_polynomial_data ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Pol_100.sz k : ℝ)

variable (κ)
open Classical in
def coordinate_lattice_pairs (i : Fin s) : BoundedLatticePairs (SevenIndexConstraint (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) (ArithmeticGrowth.FieldPointFunctor ι s
    (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) :=
  .fold_lattice_pairs (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (ArithmeticGrowth.level_indices κ i) (2 * ArithmeticGrowth.real_place_factor_1 k s)))
    ((Finset.univ : Finset (ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, bounded_complexity_index g))) (ArithmeticGrowth.level_indices κ i) (2 * ArithmeticGrowth.real_place_factor_1
          k s)))

open Classical in
def prime_family_norm (x : indexed_polynomial_data ι φ s k) (i : Fin s) : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ ArithmeticGrowth.level_indices κ i then prime_family_weight x l else 0

open Classical in
def polynomial_point_functor (x : indexed_polynomial_data ι φ s k) (i : Fin s) (Pre : BoundedLatticePairs (SevenIndexConstraint (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s)
    (ArithmeticGrowth.FieldPointFunctor ι s
    (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)))) :
    WeightedFiniteSupport (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) (ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)) where
  z := .inr (.inl i)
  T := ArithmeticGrowth.level_indices κ i
  θ := ArithmeticGrowth.real_place_factor_1 k s
  ω := prime_family_norm κ x i
  γ := ArithmeticGrowth.weighted_degree_scale k s (i + 1) (indexed_coordinate_weight x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ coordinate_lattice_pairs κ n i ⊓ ArithmeticGrowth.bounded_parameter_pairs κ n }

def iterated_lattice_inf_1 (x : indexed_polynomial_data ι φ s k) : ℕ → BoundedLatticePairs (SevenIndexConstraint (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s)
    (ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)))
  | 0 => ArithmeticGrowth.bounded_parameter_pairs κ n
  | j + 1 => if h : j < s then iterated_lattice_inf_1 x j ⊓ (polynomial_point_functor κ n x ⟨j, h⟩ (iterated_lattice_inf_1 x j)).K (.inl
      ()) else iterated_lattice_inf_1 x j

def indexed_lattice_pair_1 (x : indexed_polynomial_data ι φ s k) (i : Fin s) : BoundedLatticePairs (SevenIndexConstraint (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s)
    (ArithmeticGrowth.FieldPointFunctor ι s
    (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) :=
  (polynomial_point_functor κ n x i (iterated_lattice_inf_1 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def finite_variables_of_polynomial (x : indexed_polynomial_data ι φ s k) : FiniteVariableData where
  ι := ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s
  V := ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)
  fin := inferInstance
  dec := ArithmeticGrowth.h_arg_9049 ι κ φ s
  k := Pol_100.sz k
  n := n
  dep := ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s
  τ := prime_family_weight x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => polynomial_point_functor κ n x i (iterated_lattice_inf_1 κ n x i)
end finite_variables_of_polynomial

end ExplicitBounds_1.FinitePolynomialData
