module
public import P.LeadingTermEqNegSum_M00266

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem scalar_transform_preserves_lattice (a : O) : scalar_subobject_transform T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := FiniteMatrixBounds_1.map_scaled_power_le (T := T) (0 : ℝ) (derivation_frame_base_change ω (a • (1 : Matrix κ κ O)))
  rw [Closed_1.zero_stage_eq_self Closed_1.origin_mem_unit_cone_1] at h
  exact h

theorem scalar_transform_le_sup_of_congruence {P : Nat.Primes} (hT : T.matrix_measure_condition P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a (T.o.pow (κ × D)) ≤ scalar_subobject_transform T ω b (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  have h2 := PolynomialMatrixMethods.map_le_sup_of_congruence (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := derivation_frame_base_change ω (a • (1 : Matrix κ κ O))) (t' := derivation_frame_base_change ω (b • (1 : Matrix κ κ O)))
    (fun k i => frame_base_change_sub ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_prime_pow_2] at h2
  exact h2

theorem scalar_transform_le_of_divisibility {P : Nat.Primes} (hT : T.matrix_measure_condition P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a (T.o.pow (κ × D)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  refine (scalar_transform_le_sup_of_congruence T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [scalar_transform_zero_1]
  exact bot_le

theorem prime_power_lattice_comparison [IsDedekindDomain O] {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    (h_loc_1568 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 h_arg_14111 : Ideal O} [𝔓.IsPrime] [h_arg_14111.IsPrime] (hP' : ((P : ℕ) : O) ∈ h_arg_14111) (eva_108 : h_arg_14111 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : adic_sequence_condition P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : adic_sequence_condition P ε') (h_loc_3309 : ∀ N : ℕ, ε' N - 1 ∈ h_arg_14111 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ h_arg_14111 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (wed_100 : subobject_family_compatible T ω ε' v)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have height_bound_prod : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    h_loc_1568 N _ fun 𝔔 h_arg_12172 h_arg_5070 => by
      by_cases h : 𝔔 = 𝔓
      · have h_loc_6804 : ((P : ℕ) : O) ∈ 𝔓 := h ▸ h_arg_5070
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance h_loc_6804 eva_108.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 h_arg_12172 h_arg_5070 h)
  refine Closed_1.le_of_forall_le_sup (wed_100 κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ scalar_subobject_transform T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ scalar_subobject_transform T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (wed_100 κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc scalar_subobject_transform T ω (ε' N) (T.o.pow (κ × D))
      ≤ scalar_subobject_transform T ω (ε' N) (scalar_subobject_transform T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D))) :=
        scalar_subobject_transform_mono T ω _ (le_sup_scalar_transforms T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = scalar_subobject_transform T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ scalar_subobject_transform T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [scalar_transform_sup, scalar_transform_mul_1, scalar_transform_mul_1, mul_comm (ε' N) (1 - ε N)]
    _ ≤ scalar_subobject_transform T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (scalar_transform_le_of_divisibility T ω hT N (height_bound_prod N))
        rw [← scalar_transform_mul_1]
        exact scalar_subobject_transform_mono T ω _ (scalar_transform_preserves_lattice T ω _)

theorem indexed_submodule_condition_inf {S S' : T.Sub (κ × D)} (hS : indexed_submodule_condition T ω S) (hS' : indexed_submodule_condition T ω S') :
    indexed_submodule_condition T ω (S ⊓ S') := fun a =>
  (int_102.Sub.map_inf_le_1 _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem prime_span_valuation_bound [IsDedekindDomain O] {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    (h_loc_1568 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, adic_sequence_condition P (ε 𝔓)) (congruent_one_pow : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, subobject_family_compatible T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_mem_2445 : indexed_submodule_condition T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_loc_20007 : indexed_submodule_condition T ω S') (h_le_1764 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS h_mem_2445 hSo hS' h_loc_20007 h_le_1764 hs hε congruent_one_pow hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s h_prime_20 ih =>
    intro hs hε congruent_one_pow hε0 hu S S' hS h_mem_2445 hSo hS' h_loc_20007 h_le_1764
    have h_mem_731 : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 h_mem_731).1
    obtain ⟨u', hu'⟩ := exists_compatible_adic_family T ω hT (adic_condition_one_sub (hε 𝔓 h_mem_731))
    have h_mem_520 := principal_part_basis_and_membership T ω hT (adic_condition_one_sub (hε 𝔓 h_mem_731)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 h_arg_12172
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 h_arg_12172)).1
      have eva_108 : 𝔔 ≠ 𝔓 := fun e => h_prime_20 (e ▸ h_arg_12172)
      exact prime_power_lattice_comparison T ω hT h_loc_1568 (hs 𝔔 (ms 𝔔 h_arg_12172)).2 eva_108 (hε 𝔓 h_mem_731) (congruent_one_pow 𝔓 h_mem_731) (hε0 𝔓 h_mem_731)
        (hε 𝔔 (ms 𝔔 h_arg_12172)) (congruent_one_pow 𝔔 (ms 𝔔 h_arg_12172)) (hε0 𝔔 (ms 𝔔 h_arg_12172)) (hu 𝔔 (ms 𝔔 h_arg_12172)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 h_arg_12172
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 h_arg_12172)]
    have h_loc_17198 := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => congruent_one_pow 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (indexed_submodule_condition_inf T ω h_mem_2445 h_mem_520.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (indexed_submodule_condition_inf T ω h_loc_20007 h_mem_520.2)
      (inf_le_left.trans h_le_1764)
    rw [Finset.sum_insert h_prime_20, Finset.sum_congr rfl hrw,
      compatible_subobject_comparison T ω hT (hε 𝔓 h_mem_731) (hu 𝔓 h_mem_731) hu' S S' hS h_mem_2445 hSo hS' h_loc_20007 h_le_1764]
    exact add_le_add le_rfl h_loc_17198

end com_125.Field
