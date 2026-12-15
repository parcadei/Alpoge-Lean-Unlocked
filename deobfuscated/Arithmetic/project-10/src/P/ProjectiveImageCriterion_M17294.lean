module

public import P.Core_M84332
public import P.ExistsUniformTraceBound_M64137

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

open Classical in
def int_102.Sub.sum_bilinear_columns_mul_transpose {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (int_102.Sub.wei_100 fun _ : κ => S) ⊓
    (int_102.Sub.wei_100 fun _ : ι => T).exi_108 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {K : Type} [Field K]

def matrix_subspace {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : K)) (U i)

open Classical in
def configuration_measure {M : Fin_101.{u} K} (F : configuration_space N → M.F) : prime_measure_space_type N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (Fin_101.eta_100 (matrix_subspace s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def configuration_subspaces {M : Fin_101.{u} K} (Q : configuration_space N → Prop) (F : configuration_space N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.FiniteLeftContinuousFiltration I ∧ U = (F x).step a}

def configuration_measure_condition_1 {M : Fin_101.{u} K} (Q : configuration_space N → Prop) (F : configuration_space N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), int_102.GeneratedSublattice (configuration_subspaces Q F I) ι S → int_102.GeneratedSublattice (configuration_subspaces Q F I') κ T →
    Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T

def configuration_function_condition {M : Fin_101.{u} K} (Q : configuration_space N → Prop) (F : configuration_space N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : configuration_space N), Q x → Q x' → configuration_space.agree_on_finset I x x' → ∀ p q r : ℝ,
    p ^ 2 = configuration_space.pairing_eq_weighted_sum I x x → p * q = configuration_space.pairing_eq_weighted_sum I x x' →
    q ^ 2 + r ^ 2 = configuration_space.pairing_eq_weighted_sum I x' x' →
    ∀ a b, Fin_101.eta_100 (M := M) ((F x).step a ⊓ (F x').step b) = local_factor p q r a b

open MetricCone in
structure ProjectiveImageCriterion where
  M : Fin_101.{0} ℚ
  mass : M.paired_integrals_eq_diagonal = 1
  F : configuration_space indexed_three_by_three_matrix → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → configuration_space indexed_three_by_three_matrix) (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)), (∀ i, (x i).ProjectiveKobayashiChain) → admissible_permutation g →
    Fin_101.eta_100 (matrix_subspace v fun i => (F ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (F (x i)).step (a i))
  normal : configuration_function_condition configuration_space.ProjectiveKobayashiChain F
  add : ∀ (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix), x.ProjectiveKobayashiChain → x'.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain F
  Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix
  prime_family_compatible_of_local : PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain (configuration_measure F) Δ

def exponent_growth_condition : Prop := Nonempty ProjectiveImageCriterion

end Ari_102
