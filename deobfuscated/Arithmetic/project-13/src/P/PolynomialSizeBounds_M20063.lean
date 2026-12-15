import P.ExistsUniformRelationBounds_M72764

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

class Pol_100 where
  sz : ℕ → ℕ
  exi_138 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  eq_zero_of_grid_vanishing : ℕ → ℕ → ℕ → ℕ
  uniform_power_bound : ∀ d n M, eq_zero_of_grid_vanishing d n M ≤ fueter_polya_parameter_bound d n M

variable [Pol_100]

abbrev PairedCoordinateIndices (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Pol_100.sz k)) × (Fin s → Fin (k * k * Pol_100.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def max_101 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (polynomial_size_bound_5 k s)
def lift_exponent_index {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (max_101 ι n s k + 1)) (m : ι) :
    Fin (derivation_pairing ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Pol_100.uniform_power_bound _ _ _))

section paired_variable_data
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure CountingScaleBounds : Prop where
  le : s ≤ k
  pos : 0 < period_point_functional k s
  count : degree_weight_3 k s s / Pol_100.sz k < (period_point_functional k s / 2) ^ Fintype.card (RelationTerm (summand_degree ι κ φ n s))
  theta : 3 ≤ period_point_functional k s * Pol_100.sz k
  eq_zero_of_grid_vanishing : max_101 ι n s k < Pol_100.sz k
  log : (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      assemble_modular_levels k / k * Pol_100.sz k
  differential_membership_iff : (k + 2) ^ s * ((1 + (max_101 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Pol_100.sz k

variable {ι κ φ s k}
def paired_coordinate_weight (x : PairedCoordinateIndices ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (Pol_100.sz k : ℝ≥0)
def level_operator_weight (x : PairedCoordinateIndices ι φ s k) : CompatibleLevelOperators ι κ φ s → ℝ≥0
  | .inl l => paired_coordinate_weight x l
  | .inr (.inr (.inr (.inl (_, l)))) => paired_coordinate_weight x l
  | _ => 1
def lift_subspace_1 (x : PairedCoordinateIndices ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Pol_100.sz k : ℝ)

variable (κ)
open Classical in
def map_111 (i : Fin s) : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))) :=
  .fold_lattice_pairs (.atom (.t (.inr (.inr (i, fun _ => 0))) (valuation_test_family κ i) (2 * period_point_functional k s)))
    ((Finset.univ : Finset (ι → Fin (max_101 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, lift_exponent_index g))) (valuation_test_family κ i) (2 * period_point_functional k s)))

open Classical in
def paired_coordinate_weight_1 (x : PairedCoordinateIndices ι φ s k) (i : Fin s) : CompatibleLevelOperators ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ valuation_test_family κ i then level_operator_weight x l else 0

open Classical in
def paired_coordinate_data (x : PairedCoordinateIndices ι φ s k) (i : Fin s) (Pre : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) :
    WeightedFiniteSupport (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)) where
  z := .inr (.inl i)
  T := valuation_test_family κ i
  θ := period_point_functional k s
  ω := paired_coordinate_weight_1 κ x i
  γ := degree_weight k s (i + 1) (lift_subspace_1 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n }

def iterated_lattice_inf (x : PairedCoordinateIndices ι φ s k) : ℕ → BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))
  | 0 => level_operator_lattice_pairs κ n
  | j + 1 => if h : j < s then iterated_lattice_inf x j ⊓ (paired_coordinate_data κ n x ⟨j, h⟩ (iterated_lattice_inf x j)).K (.inl ()) else iterated_lattice_inf x j

def coordinate_lattice_pair (x : PairedCoordinateIndices ι φ s k) (i : Fin s) : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))) :=
  (paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def paired_variable_data (x : PairedCoordinateIndices ι φ s k) : FiniteVariableData where
  ι := CompatibleLevelOperators ι κ φ s
  V := analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)
  fin := inferInstance
  dec := h_arg_10624 ι κ φ s
  k := Pol_100.sz k
  n := n
  dep := summand_degree ι κ φ n s
  τ := level_operator_weight x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)
end paired_variable_data

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
