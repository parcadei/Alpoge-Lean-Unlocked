module
public import P.PrincipalPartBasisAndMembership_M57117
public import P.MapPowLePow_M05773
public import P.ArithmeticAction_M87623

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure RelativeMeasureTransfer (T : Closed_1) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed_1
  relative_submodule_measure_3 : RelativeSubmoduleMeasure.{0} O
  iso : ∀ (κ : Type) [Fintype κ], relative_submodule_measure_3.toint_102.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  product_submodule_compat : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ indexed_submodule_condition T ω S
  rel_map_eq_smul : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  eval_pow_eq : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  map_int_symplectic_form_1 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ))) atTop (𝓝 0)
  pow_prime_mem : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.exists_uniform_valuation_bound_of_is_algebraic r S) = T.exists_uniform_valuation_bound_of_is_algebraic r (J κ S)
  map_symplectic_matrix_1 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = block_matrix_image T ω (toPol_101 t) (J κ S)
  integer_matrix_action_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.exi_108 t) = subspace_pullback T ω (toPol_101 t) (J κ' S)
  matrix_action : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = block_matrix_image T ω t (J κ S)
  submodule_matrix_condition : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).exi_108 t)) = subspace_pullback T ω t (J κ' S)
  rel_iso : ∀ {κ : Type} [Fintype κ] (A B : relative_submodule_measure_3.toint_102.Sub κ), T'.rel (iso κ A) (iso κ B) = relative_submodule_measure_3.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : relative_submodule_measure_3.toint_102.Sub κ),
    iso κ' (A.map (toPol_101 t)) = (iso κ A).map t
  integer_matrix_compat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso κ (B.exi_108 (toPol_101 t)) = (iso κ' B).exi_108 t
  subobject_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : relative_submodule_measure_3.toint_102.Sub κ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso (κ ⊕ κ') (A.sum_index_submodule B) = (iso κ A).sum_index_submodule (iso κ' B)
  matrix_class_compat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  matrix_compatibility_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').exi_108 t) ∈ T'.C κ
  iterated_derivation_mem_pow_1 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.exists_uniform_valuation_bound_of_is_algebraic r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.exists_uniform_valuation_bound_of_is_algebraic r S)).map t)
  matrix_action_condition : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.exists_uniform_valuation_bound_of_is_algebraic r (S ⊓ iso κ (((iso κ').symm S').exi_108 t)) =
      T'.exists_uniform_valuation_bound_of_is_algebraic r S ⊓ iso κ (((iso κ').symm (T'.exists_uniform_valuation_bound_of_is_algebraic r S')).exi_108 t)
  matrix_action_1 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  sub_residue_mem_next : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_prime_eq_one : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) S

namespace RelativeMeasureTransfer
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (prime_ideal_data : RelativeMeasureTransfer T ω P 𝔓 u f)

open Classical in
def project_submodule {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : prime_ideal_data.T'.Sub κ :=
  if h : ∃ A, prime_ideal_data.J κ A = S then h.choose else ⊥

end RelativeMeasureTransfer

theorem prime_power_membership_valuation [IsDedekindDomain O] (T : Closed_1) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (dif_105 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ prime_ideal_data : RelativeMeasureTransfer T ω P 𝔓 u f, prime_ideal_data.val = val := by
  classical
  obtain ⟨h_ne_99⟩ := character_sum_action T ω f hf
  obtain ⟨B, hB⟩ := prime_ideal_valuation_measure_bound hT hε 𝔓 val com_102 hP congruent_one_pow hε0 hu f hf hcard dif_105
  subst hB
  exact ⟨{ T' := SubmoduleMeasure.closed_of_paired_bases hf h_ne_99 B
           relative_submodule_measure_3 := h_ne_99.relative_submodule_measure_3
           iso := h_ne_99.iso
           J := h_ne_99.J
           product_submodule_compat := h_ne_99.product_submodule_compat
           rel_map_eq_smul := h_ne_99.rel_map_eq_smul
           eval_pow_eq := SubmoduleMeasure.statistic_pow_eq
           map_int_symplectic_form_1 := fun _ => Iff.rfl
           pow_prime_mem := fun r => fun S hS => SubmoduleMeasure.submodule_invariant_scale hS r
           map_symplectic_matrix_1 := h_ne_99.map_symplectic_matrix_1
           integer_matrix_action_2 := h_ne_99.integer_matrix_action_2
           matrix_action := SubmoduleMeasure.block_matrix_image_naturality
           submodule_matrix_condition := SubmoduleMeasure.subobject_iso_matrix_map
           rel_iso := h_ne_99.rel_iso
           iso_map := h_ne_99.iso_map
           integer_matrix_compat := h_ne_99.integer_matrix_compat
           subobject_compatibility := h_ne_99.subobject_compatibility
           matrix_class_compat := SubmoduleMeasure.coordinate_sublattice_map_mem
           matrix_compatibility_2 := SubmoduleMeasure.coordinate_sublattice_comap_mem
           iterated_derivation_mem_pow_1 := fun r => fun t S hS => SubmoduleMeasure.scale_map_iso r t hS
           matrix_action_condition := fun r => fun t S hS S' hS' => SubmoduleMeasure.scale_inf_comap_iso r t hS hS'
           matrix_action_1 := SubmoduleMeasure.map_pow_le_pow_2
           val := val
           sub_residue_mem_next := com_102
           val_prime_eq_one := hP
           scalar := fun a ha S hS => (h_ne_99.J _).injective (by
             refine (SubmoduleMeasure.block_matrix_image_naturality (a • (1 : Matrix _ _ O)) S).trans ?_
             change scalar_subobject_transform T ω a (h_ne_99.J _ S) = h_ne_99.J _ (SubmoduleMeasure.add_mul_mul_le_pow h_ne_99 (val a : ℝ) S)
             rw [SubmoduleMeasure.submodule_invariant_scale hS]
             exact dedekind_valuation_comparison hT hε 𝔓 val com_102 hP congruent_one_pow hε0 B hu hS.1 (h_ne_99.indexed_submodule_image_1 S) hS.2 a ha) }, rfl⟩

theorem relative_measure_transfer_estimate {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    {ε : ℕ → O} (hε : adic_sequence_condition P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : subobject_family_compatible T ω ε u) {f : ℕ} (prime_ideal_data : RelativeMeasureTransfer T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) :
    ∃ a' : prime_ideal_data.T'.AdmissibleSubobjectAction Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ prime_ideal_data.T'.C κ, prime_ideal_data.J κ (a'.app g S) = a.app g (prime_ideal_data.J κ S) :=
  subobject_order_embedding_bound hT hε hu ⟨prime_ideal_data.T', prime_ideal_data.J, prime_ideal_data.product_submodule_compat, prime_ideal_data.rel_map_eq_smul, prime_ideal_data.eval_pow_eq, prime_ideal_data.map_int_symplectic_form_1, prime_ideal_data.pow_prime_mem, prime_ideal_data.map_symplectic_matrix_1, prime_ideal_data.integer_matrix_action_2⟩ a

end com_125.Field
