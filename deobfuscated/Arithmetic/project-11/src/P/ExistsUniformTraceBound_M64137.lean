module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace Ari_102

class SizedAtLeastTwo (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def indexed_three_by_three_matrix : Type := ℕ
instance : DecidableEq indexed_three_by_three_matrix := inferInstanceAs (DecidableEq ℕ)
instance : SizedAtLeastTwo indexed_three_by_three_matrix := ⟨fun _ => 2, fun _ => le_rfl⟩

def prime_measure_index : Type := ℕ × ℕ
instance : DecidableEq prime_measure_index := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : SizedAtLeastTwo prime_measure_index := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [SizedAtLeastTwo N] [DecidableEq N]

abbrev local_residue_space : Type := (n : N) → Fin (SizedAtLeastTwo.size n)

abbrev RelationTerm : Type := Setoid (local_residue_space N)

variable {N}

instance (n : N) : NeZero (SizedAtLeastTwo.size n) := ⟨by have := SizedAtLeastTwo.two_le n; omega⟩

def exists_integral_tuple_of_valuation_bound (I : Finset N) : RelationTerm N := Setoid.ker fun (ω : local_residue_space N) (n : I) => ω n

def exists_common_exceptional_integer (I : Finset N) : RelationTerm N := Setoid.ker fun (ω : local_residue_space N) (n : {n // n ∉ I}) => ω n

def RelationTerm.power_series_evaluation_condition (Y : RelationTerm N) (I : Finset N) : Prop := exists_integral_tuple_of_valuation_bound I ≤ Y

def Renaming (g : Equiv.Perm (local_residue_space N)) (I : Finset N) : Prop :=
  (∀ ω, (exists_common_exceptional_integer I) (g ω) ω) ∧ ∀ ω ω', (exists_integral_tuple_of_valuation_bound I) ω ω' → (exists_integral_tuple_of_valuation_bound I) (g ω) (g ω')

def admissible_permutation (g : Equiv.Perm (local_residue_space N)) : Prop := ∃ I, Renaming g I

def RelationTerm.move (g : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : RelationTerm N := Setoid.comap g.symm Y

def exists_countable_compatible_extension (I : Finset N) (a : (n : I) → Fin (SizedAtLeastTwo.size (n : N))) : local_residue_space N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def exists_uniform_residue_bound (I : Finset N) (Y : RelationTerm N) : ℝ :=
  𝔼 a : (n : I) → Fin (SizedAtLeastTwo.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) =>
      Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b)) : ℝ)

abbrev configuration_space (N : Type) [SizedAtLeastTwo N] : Type := ℝ → Setoid ((n : N) → Fin (SizedAtLeastTwo.size n))

namespace configuration_space

def relative_differential_annulus_bound (x : configuration_space N) (I : Finset N) (t : ℝ) : RelationTerm N := x t ⊔ exists_integral_tuple_of_valuation_bound I

structure FiniteLeftContinuousFiltration (x : configuration_space N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → RelationTerm.power_series_evaluation_condition (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.relative_differential_annulus_bound I t ⊓ exists_common_exceptional_integer I

def EventualResidueModel (x : configuration_space N) : Prop := ∃ I, x.FiniteLeftContinuousFiltration I
def ProjectiveKobayashiChain (x : configuration_space N) : Prop := x.EventualResidueModel ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : RelationTerm N) : configuration_space N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def finite_family_element (Y : RelationTerm N) (I : Finset N) : configuration_space N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ exists_common_exceptional_integer I else ⊤
noncomputable def exists_bounded_local_ideal_expansion : configuration_space N := F ⊤
noncomputable def eval_weighted_homogeneous_scale (ξ : ℝ) (x : configuration_space N) : configuration_space N := fun t => x (t / ξ)
noncomputable def add (x x' : configuration_space N) : configuration_space N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (local_residue_space N)) (x : configuration_space N) : configuration_space N := fun t => RelationTerm.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : configuration_space N) : configuration_space N :=
  fun t => if t ≤ 0 then x.relative_differential_annulus_bound I (t - ϱ) ⊓ exists_common_exceptional_integer I else x.relative_differential_annulus_bound I (t - ϱ)

def agree_on_finset (I : Finset N) (x x' : configuration_space N) : Prop :=
  x.FiniteLeftContinuousFiltration I ∧ x'.FiniteLeftContinuousFiltration I ∧ ∀ s t, x.relative_differential_annulus_bound I s ≤ x'.relative_differential_annulus_bound I t ∨ x'.relative_differential_annulus_bound I t ≤ x.relative_differential_annulus_bound I s

noncomputable def hom_congruence_of_trace_nondegenerate (x : configuration_space N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)}

noncomputable def pairing_eq_weighted_sum (I : Finset N) (x x' : configuration_space N) : ℝ :=
  ∫ h in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), x.hom_congruence_of_trace_nondegenerate I h * x'.hom_congruence_of_trace_nondegenerate I h

noncomputable def configuration_dist (I : Finset N) (x x' : configuration_space N) : ℝ :=
  √(∫ h in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), (x.hom_congruence_of_trace_nondegenerate I h - x'.hom_congruence_of_trace_nondegenerate I h) ^ 2)

end configuration_space

structure DerivationEmbeddingInvariance (N : Type) [SizedAtLeastTwo N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → configuration_space N
  β : κ → ℝ

namespace DerivationEmbeddingInvariance
variable {ρ κ ρ' κ' : Type}

def theta_value_entry_nonvanishing [DecidableEq ρ] (Q : configuration_space N → Prop) (s : DerivationEmbeddingInvariance N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def power_series_evaluation_condition (s : DerivationEmbeddingInvariance N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).FiniteLeftContinuousFiltration I

def bal_100 (s : DerivationEmbeddingInvariance N ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance N ρ' κ') : DerivationEmbeddingInvariance N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def pol_100 (s : DerivationEmbeddingInvariance N ρ κ) (s' : DerivationEmbeddingInvariance N ρ' κ') : DerivationEmbeddingInvariance N (ρ ⊕ ρ') (κ ⊕ κ') := s.bal_100 0 s'

def exists_rational_shift_diagonal [DecidableEq ρ] (x : ρ → configuration_space N) (β : ρ → ℝ) : DerivationEmbeddingInvariance N ρ ρ := ⟨1, x, β⟩

def transform_theta_relations (f : configuration_space N → configuration_space N) (s : DerivationEmbeddingInvariance N ρ κ) : DerivationEmbeddingInvariance N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def reweight_theta_relations (s : DerivationEmbeddingInvariance N ρ κ) (β : κ → ℝ) : DerivationEmbeddingInvariance N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def eval_weighted_homogeneous_scale (ξ : ℝ) (s : DerivationEmbeddingInvariance N ρ κ) : DerivationEmbeddingInvariance N ρ κ :=
  ⟨s.v, fun i => (s.x i).eval_weighted_homogeneous_scale ξ, fun i => ξ * s.β i⟩

def invariant_of_normalized_gap_basis [DecidableEq κ] (s : DerivationEmbeddingInvariance N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : DerivationEmbeddingInvariance N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def exi_114 (x x' : configuration_space N) (ϑ : ℝ) : DerivationEmbeddingInvariance N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end DerivationEmbeddingInvariance

abbrev prime_measure_space_type (N : Type) [SizedAtLeastTwo N] : Type 1 := ∀ {ρ κ : Type}, DerivationEmbeddingInvariance N ρ κ → ℝ

structure SupportedStochasticMatrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def int_real_matrix_pairing {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def shifted_theta_relation_condition {ρ κ : Type} [Fintype κ] (J : prime_measure_space_type N) (s : DerivationEmbeddingInvariance N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.reweight_theta_relations β)

structure EquivariantRadialContraction (Q : configuration_space N → Prop) (f : prime_measure_space_type N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ) (s' : DerivationEmbeddingInvariance N ρ' κ'), s.theta_value_entry_nonvanishing Q → s'.theta_value_entry_nonvanishing Q →
    f (s.pol_100 s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → configuration_space N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ) (s' : DerivationEmbeddingInvariance N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.theta_value_entry_nonvanishing Q → s'.theta_value_entry_nonvanishing Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  exi_200 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance N ρ' κ'), s.theta_value_entry_nonvanishing Q → s'.theta_value_entry_nonvanishing Q →
    (s.bal_100 u s').theta_value_entry_nonvanishing Q → f (s.pol_100 s') ≤ f (s.bal_100 u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ)
    (g : Equiv.Perm (local_residue_space N)), s.theta_value_entry_nonvanishing Q → admissible_permutation g → f (s.transform_theta_relations (configuration_space.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (I I' : Finset N)
    (x' : configuration_space N), s.theta_value_entry_nonvanishing Q → s.power_series_evaluation_condition I → Q x' → x'.FiniteLeftContinuousFiltration I' → Disjoint I I' →
    f (s.transform_theta_relations fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (c : ℝ),
    s.theta_value_entry_nonvanishing Q → f (s.reweight_theta_relations fun i => s.β i + c) = f s + Fintype.card ρ * c

structure PrimeFamilyCompatibility (Q : configuration_space N → Prop) (J : prime_measure_space_type N) (Δ : ℕ → prime_measure_space_type N) : Prop where
  exists_bihomogeneous_coordinates : ∀ ℓ, ℓ.Prime → EquivariantRadialContraction Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : DerivationEmbeddingInvariance N ρ κ) (i : κ), s.theta_value_entry_nonvanishing Q → (s.invariant_of_normalized_gap_basis i ℓ 1).theta_value_entry_nonvanishing Q → Δ ℓ (s.invariant_of_normalized_gap_basis i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ),
    s.theta_value_entry_nonvanishing Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, shifted_theta_relation_condition J s sh ∧ SupportedStochasticMatrix s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ int_real_matrix_pairing s.v w + ε

noncomputable def scale_threshold_1 (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure IntegralProjectiveFamily (Q : configuration_space N → Prop) (J : prime_measure_space_type N) (Δ : ℕ → prime_measure_space_type N) : Prop where
  exists_bihomogeneous_coordinates : EquivariantRadialContraction Q J
  prime_family_compatible_of_local : PrimeFamilyCompatibility Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : DerivationEmbeddingInvariance N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.theta_value_entry_nonvanishing Q → (s.invariant_of_normalized_gap_basis i q 0).theta_value_entry_nonvanishing Q → J (s.invariant_of_normalized_gap_basis i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (ξ : ℝ), 0 < ξ →
    s.theta_value_entry_nonvanishing Q → J (s.eval_weighted_homogeneous_scale ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q →
    ConvexOn ℝ Set.univ fun β => J (s.reweight_theta_relations β)
  pair : ∀ (I : Finset N) (x x' : configuration_space N) (ϑ : ℝ), Q x → Q x' → configuration_space.agree_on_finset I x x' →
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ

noncomputable def local_factor (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end Ari_102
