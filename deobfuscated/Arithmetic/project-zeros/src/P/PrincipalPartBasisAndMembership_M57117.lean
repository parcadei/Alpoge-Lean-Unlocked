module
public import P.ScalarSubobjectTransform_M21319
public import P.ScalarTransformMem_M31637
public import P.MapIntegerMatrixLe_M09676
public import P.BlockImageLeScalarSup_M10212
public import P.MapPowLe_M41877
public import P.ScalarSubobjectTransformMono_M40818
public import P.FrameBaseChangeScalar_M16769
public import P.AdicSequenceValuationEstimate_M09765
public import P.PrimePowerCongruenceApproximation_M11791

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem exists_compatible_adic_family {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) :
    ∃ u, subobject_family_compatible T ω ε u :=
  exists_compatible_adic_subobject_family T ω hT hε

theorem principal_part_basis_and_membership {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) :
    T.PrincipalPartBasis (u κ) ∧ indexed_submodule_condition T ω (u κ) :=
  compatible_family_basis_and_indexed T ω hT hε hu

theorem block_image_le {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (t : Matrix κ' κ O) :
    block_matrix_image T ω t (u κ) ≤ u κ' :=
  block_image_compatible_le T ω hT hε hu t

theorem action_fixes_admissible {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) {Γ : Type} [Group Γ]
    (a : T.AdmissibleSubobjectAction Γ) (g : Γ) : a.app g (u κ) = u κ :=
  admissible_action_fixes_family T ω hT hε hu a g

theorem compatible_subobjects_complementary {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  compatible_families_complement T ω hT hε hu hu'

theorem valuation_of_prime_power [IsDedekindDomain O] {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O}
    (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : indexed_submodule_condition T ω S) (φ : ℝ) (hle : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    scalar_subobject_transform T ω a S = T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have h_mem_1963 : scalar_subobject_transform T ω (((P : ℕ) : O) ^ val a) S = T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) S := by
    have h := scalar_transform_eq_valuation T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← h_mem_1963]
    exact submodule_condition_of_shift T ω hT hu S hS hst φ hle a _
      (fun N => (adic_sequence_valuation_estimate hε 𝔓 val com_102 hP congruent_one_pow hε0 a ha N).1)
  · rw [← h_mem_1963]
    exact submodule_condition_of_shift T ω hT hu S hS hst φ hle _ a
      (fun N => (adic_sequence_valuation_estimate hε 𝔓 val com_102 hP congruent_one_pow hε0 a ha N).2)

theorem adic_sequence_matrix_condition [IsDedekindDomain O] {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O}
    (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : indexed_submodule_condition T ω S) (φ : ℝ) (hle : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u' κ))
    (a : O) (ha : ∀ h_arg_14111 : Ideal O, h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → a ∉ h_arg_14111) :
    scalar_subobject_transform T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := submodule_condition_of_shift T ω hT hu' S hS hst φ hle 1 a
    (fun N => prime_power_congruence_approximation hε 𝔓 congruent_one_pow hε0 a ha N)
  rwa [scalar_transform_one_1] at h1

end com_125.Field
