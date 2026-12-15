module
public import P.StatisticPowEq_M43186
public import P.MemConeOfRelTendstoZero_M57668
public import P.RelEqISupTruncations_M36442
public import P.RelSumIndexSubmoduleLe_M85659
public import P.DedekindValuationComparison_M20958
public import P.AdicSequencePrimeValuation_M42818

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ}

def closed_of_paired_bases (hf : 0 < f) (h_ne_99 : SubmoduleRankComparison T ω f) (B : PairedPrincipalPartBases T ω f) : Closed_1 where
  toCompleteStrictRank := h_ne_99.Q
  o := h_ne_99.is_unit_of_not_dvd_1 B
  L := coordinate_sublattice_1 h_ne_99 B
  mem_valuation_subring_of_is_integral_2 := unit_pow_mem_sublattice
  fin := rel_base_ne_top hf
  inf_matrix_preimage := inf_comap_mem_coordinate_sublattice
  map_sup_mem := map_sup_mem_coordinate_sublattice_1
  map_mem' t s h := by classical exact map_comap_mem_of_right_inverse t s h
  sum_index_mem := sum_mem_coordinate_sublattice
  closed A A' hA h := mem_coordinate_sublattice_of_tendsto hf A A' hA h
  shift := coordinate_sublattice_order_iso h_ne_99 B
  shift_add s t κ _ A := coordinate_shift_add s t κ A
  rel_shift_shift s κ _ A A' := rel_coordinate_shift hf s κ A A'
  shift_bounds s κ _ hs := base_le_shift_and_rel hf s κ hs
  shift_map s {ι κ} _ _ t A A' := by
    change add_mul_mul_le_pow h_ne_99 (-s) (A.1.map t ⊔ A'.1) = (add_mul_mul_le_pow h_ne_99 (-s) A.1).map t ⊔ add_mul_mul_le_pow h_ne_99 (-s) A'.1
    rw [scale_sup _ (map_mem_coordinate_sublattice t _ A.2.1) A'.2.1, transform_map _ t A.2.1]
  matrix_family_compatibility s {ι κ} _ _ t A A' := by
    change add_mul_mul_le_pow h_ne_99 (-s) (A.1 ⊓ A'.1.exi_108 t) = add_mul_mul_le_pow h_ne_99 (-s) A.1 ⊓ (add_mul_mul_le_pow h_ne_99 (-s) A'.1).exi_108 t
    exact reduction_inf_comap _ t A.2.1 A'.2.1
  rectangular_matrix_relation r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨transform_map _ t A.2.1, scale_comap_of_left_inverse _ h A.2.1⟩
  scalar_family_compatibility r {ι κ} _ _ A A' := by
    change add_mul_mul_le_pow h_ne_99 (-r) (A.1.sum_index_submodule A'.1) = (add_mul_mul_le_pow h_ne_99 (-r) A.1).sum_index_submodule (add_mul_mul_le_pow h_ne_99 (-r) A'.1)
    exact scale_direct_sum _ A.2.1 A'.2.1
  C := coordinate_sublattice_2 h_ne_99 B
  matrix_card_le := coordinate_lattice_le_completion
  bot_mem' _ _ := bot_mem_coordinate_sublattice
  matrix_mem_1 := map_mem_coordinate_sublattice
  subspace_correspondence_inf_matrix := inf_matrix_pullback_mem
  matrix_mem_closed := coordinate_sublattice_sum_mem
  exists_uniform_valuation_bound_of_is_algebraic r := fun A => add_mul_mul_le_pow h_ne_99 r A
  iterate_mem_ratio_closure r := fun S hS => scaled_matrix_mem hS r
  matrix_family_identity t := fun A => by
    change add_mul_mul_le_pow h_ne_99 t A.1 = add_mul_mul_le_pow h_ne_99 (-(-t)) A.1
    rw [neg_neg]
  ackermann_iterate_bound t ht := fun S hS => scale_le_self_of_nonneg t ht S hS
  shift_sup_initial t φ := fun S hS => scale_sup_shift t φ S hS
  matrix_mem φ := fun S hS => sup_scaled_base_mem_lattice φ S hS
  relative_measure_eq_of_le := rel_eq_i_sup_truncations hf
  limit S hS h := exists_limit_of_compatible_lattices hf S hS h
  tails := tendsto_rel_scaled_base hf

variable {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem block_matrix_image_naturality (t : Matrix κ' κ O) (S : h_ne_99.Q.toint_102.Sub κ) :
    h_ne_99.J κ' (h_ne_99.iso κ' (((h_ne_99.iso κ).symm S).map t)) = block_matrix_image T ω t (h_ne_99.J κ S) := by
  have h := h_ne_99.matrix_action t ((h_ne_99.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem subobject_iso_matrix_map (t : Matrix κ' κ O) (S : h_ne_99.Q.toint_102.Sub κ') :
    h_ne_99.J κ (h_ne_99.iso κ (((h_ne_99.iso κ').symm S).exi_108 t)) = subspace_pullback T ω t (h_ne_99.J κ' S) := by
  have h := h_ne_99.submodule_matrix_condition t ((h_ne_99.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem coordinate_sublattice_map_mem (t : Matrix κ' κ O) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B κ, h_ne_99.iso κ' (((h_ne_99.iso κ).symm S).map t) ∈ coordinate_sublattice_2 h_ne_99 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [block_matrix_image_naturality]
  exacts [T.matrix_mem_1 _ _ hS.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.frobenius_descent_of_stable B hS.2 t]

theorem coordinate_sublattice_comap_mem (t : Matrix κ' κ O) : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B κ, ∀ S' ∈ coordinate_sublattice_2 h_ne_99 B κ',
    S ⊓ h_ne_99.iso κ (((h_ne_99.iso κ').symm S').exi_108 t) ∈ coordinate_sublattice_2 h_ne_99 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_99.matrix_operator_inf, subobject_iso_matrix_map]
  exacts [T.subspace_correspondence_inf_matrix _ _ hS.1 _ hS'.1, PairedPrincipalPartBases.GeneratedFunctionAlgebra.mono B hS.2 inf_le_left]

theorem scale_map_iso (r : ℝ) (t : Matrix κ' κ O) {S : h_ne_99.Q.toint_102.Sub κ} (hS : S ∈ coordinate_sublattice_2 h_ne_99 B κ) :
    add_mul_mul_le_pow h_ne_99 r (h_ne_99.iso κ' (((h_ne_99.iso κ).symm S).map t)) = h_ne_99.iso κ' (((h_ne_99.iso κ).symm (add_mul_mul_le_pow h_ne_99 r S)).map t) := by
  apply (h_ne_99.J κ').injective
  rw [submodule_invariant_scale (coordinate_sublattice_map_mem t S hS), block_matrix_image_naturality, block_matrix_image_naturality, submodule_invariant_scale hS]
  exact Closed_1.map_end_pow_apply _ _ hS.1

theorem scale_inf_comap_iso (r : ℝ) (t : Matrix κ' κ O) {S : h_ne_99.Q.toint_102.Sub κ} (hS : S ∈ coordinate_sublattice_2 h_ne_99 B κ)
    {S' : h_ne_99.Q.toint_102.Sub κ'} (hS' : S' ∈ coordinate_sublattice_2 h_ne_99 B κ') :
    add_mul_mul_le_pow h_ne_99 r (S ⊓ h_ne_99.iso κ (((h_ne_99.iso κ').symm S').exi_108 t)) =
      add_mul_mul_le_pow h_ne_99 r S ⊓ h_ne_99.iso κ (((h_ne_99.iso κ').symm (add_mul_mul_le_pow h_ne_99 r S')).exi_108 t) := by
  apply (h_ne_99.J κ).injective
  rw [submodule_invariant_scale (coordinate_sublattice_comap_mem t S hS S' hS'), h_ne_99.matrix_operator_inf, h_ne_99.matrix_operator_inf, subobject_iso_matrix_map, subobject_iso_matrix_map, submodule_invariant_scale hS, submodule_invariant_scale hS']
  exact Closed_1.scale_inf_comap _ _ hS.1 hS'.1

theorem map_pow_le_pow_2 (t : Matrix κ' κ O) :
    h_ne_99.iso κ' (((h_ne_99.iso κ).symm ((h_ne_99.is_unit_of_not_dvd_1 B).pow κ)).map t) ≤ (h_ne_99.is_unit_of_not_dvd_1 B).pow κ' := by
  rw [← (h_ne_99.J κ').le_iff_le, block_matrix_image_naturality, statistic_pow_eq, statistic_pow_eq]
  exact B.op t

end SubmoduleMeasure

theorem prime_ideal_valuation_measure_bound [IsDedekindDomain O] {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (dif_105 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : PairedPrincipalPartBases T ω f, B.u = u := by
  classical
  have hε' : adic_sequence_condition P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := exists_compatible_adic_family T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (principal_part_basis_and_membership T ω hT hε hu).1
           pure' := fun κ _ => (principal_part_basis_and_membership T ω hT hε' hu').1
           der_100 := fun κ _ _ => (principal_part_basis_and_membership T ω hT hε hu).2
           prime_component_eq := fun κ _ _ => (principal_part_basis_and_membership T ω hT hε' hu').2
           op := fun t => block_image_le T ω hT hε hu t
           sup := fun κ _ => (compatible_subobjects_complementary T ω hT hε hu hu').1
           inf := fun κ _ => (compatible_subobjects_complementary T ω hT hε hu hu').2
           rk := fun κ _ => adic_sequence_prime_valuation hT hε 𝔓 val com_102 hP congruent_one_pow hε0 hu f hf hcard dif_105 κ }, rfl⟩

end com_125.Field
