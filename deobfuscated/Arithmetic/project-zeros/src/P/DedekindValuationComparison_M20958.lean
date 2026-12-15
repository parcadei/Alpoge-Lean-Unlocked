module
public import P.SublatticeTransformVal_M11735
public import P.PrincipalPartBasisAndMembership_M57117

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem dedekind_valuation_comparison [IsDedekindDomain O] {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {f : ℕ} (B : PairedPrincipalPartBases T ω f) (hu : subobject_family_compatible T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : indexed_submodule_condition T ω X) (hIn : B.GeneratedFunctionAlgebra X) (a : O) (ha : a ≠ 0) :
    scalar_subobject_transform T ω a X = T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.iterate_mem_ratio_closure _ _ B.mem_adjoin_and_derivation)
  have hS : ∀ φ : ℝ, indexed_submodule_condition T ω (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := fun φ =>
    indexed_submodule_condition_inf_1 (h := hst) (h' := indexed_submodule_condition_scale B.mem_adjoin_and_derivation (B.der_100 κ) _)
  have aev_102 : ∀ φ : ℝ, scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) = T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) :=
    fun φ => valuation_of_prime_power T ω hT hε 𝔓 val com_102 hP congruent_one_pow hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.rel_inf_right _ _).symm)
  have polynomial_condition_6 : ∀ φ : ℝ, scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) ≤ scalar_subobject_transform T ω a X := fun φ =>
    int_102.Sub.map_monomial_1 _ inf_le_left
  have polynomial_compatibility_6 : ∀ φ : ℝ, scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X := fun φ => by
    rw [aev_102 φ]
    exact (Closed_1.transform_le_transform_iff _ (hC φ) hX).2 inf_le_left
  have exists_root_action_scalar : ∀ φ : ℝ, T.rel (scalar_subobject_transform T ω a X) (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) ≤ T.rel X (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (scalar_subobject_transform T ω a X) (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X)
          ≤ T.rel (scalar_subobject_transform T ω a X) (scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)))
            + T.rel (scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) :=
            RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
        _ = T.rel (scalar_subobject_transform T ω a X) (scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) := by
            rw [T.ree_100 (polynomial_compatibility_6 φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := RelativeSubmoduleMeasure.rel_map_le _ _ _ _
  have grading_compatibility_of_conjugation : ∀ φ : ℝ, T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) (scalar_subobject_transform T ω a X) ≤ T.rel X (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) (scalar_subobject_transform T ω a X)
          ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) (scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)))
            + T.rel (scalar_subobject_transform T ω a (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) (scalar_subobject_transform T ω a X) :=
            RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
        _ = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) := by
            rw [T.ree_100 (polynomial_condition_6 φ), add_zero, aev_102 φ]
        _ = T.rel X (X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := Closed_1.rel_transform_eq _ hX (hC φ)
  have h1 : T.rel (scalar_subobject_transform T ω a X) (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim exists_root_action_scalar
  have h2 : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) X) (scalar_subobject_transform T ω a X) ≤ 0 := ge_of_tendsto' hlim grading_compatibility_of_conjugation
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end com_125.Field
