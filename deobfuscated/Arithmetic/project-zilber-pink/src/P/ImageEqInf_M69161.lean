module
public import P.MapSmulLe_M02932
public import P.AdicSequenceValuationBound_M31403
public import P.LocalMatrixErrorScalar_M12982

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : PadicComplexValuation L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (prime_ideal_data : RelativeMeasureTransfer (h.A.pl p.1.P).T h.ω p.1.P p.1.pol_102 u f)

def transport_subspace {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : prime_ideal_data.T'.Sub κ :=
  prime_ideal_data.project_submodule ((h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S)) ⊓ u κ)

theorem image_eq_inf {ε : ℕ → 𝓞 L} (hε : adic_sequence_condition p.1.P ε) (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    prime_ideal_data.J κ (h.transport_subspace p prime_ideal_data S) = h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ :=
  prime_ideal_data.submodule_reconstruction_eq (indexed_submodule_inf (h.prime_local_condition_1 _ S) (principal_part_basis_and_membership _ _ (h.matrix_measure_at_prime _) hε hu).2)

theorem transport_subspace_mem {ε : ℕ → 𝓞 L} (hε : adic_sequence_condition p.1.P ε) (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.transport_subspace p prime_ideal_data S ∈ prime_ideal_data.T'.C κ := by
  rw [prime_ideal_data.map_int_symplectic_form_1, h.image_eq_inf p prime_ideal_data hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.prime_congruence_1 _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.ree_100 ?_).symm
  calc h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 0 (u κ) := (Closed_1.zero_stage_eq_self (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (u κ) := Closed_1.span_power_bound_antitone_1 (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem adic_sequence_congruence (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    prime_ideal_data.J κ (h.transport_subspace p prime_ideal_data S) = h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.image_eq_inf p prime_ideal_data hε hu S

theorem adic_sequence_local_estimate (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.transport_subspace p prime_ideal_data (κ := κ)) := by
  classical
  intro S S' h_loc_12597
  apply (prime_ideal_data.J κ).le_iff_le.1
  rw [h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu]
  exact inf_le_inf_right _ ((h.A.disjoint_average_norm_dist_bounds _).monotone (OrderHomClass.mono _ h_loc_12597))

theorem exists_prime_approximation (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    prime_ideal_data.T'.PrincipalPartBasis (h.transport_subspace p prime_ideal_data S) ∧ prime_ideal_data.T'.exi_111 (h.transport_subspace p prime_ideal_data S) = Fin_101.eta_100 S := by
  classical
  have hT : (h.A.pl p.1.P).T.matrix_measure_condition p.1.P := h.matrix_measure_at_prime p.1.P
  have hm := h.transport_subspace_mem p prime_ideal_data hε hu S
  have height_linear_forms_le : (h.A.pl p.1.P).T.PrincipalPartBasis (u κ) := (principal_part_basis_and_membership (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.prime_congruence_1 p.1.P (h.e κ S)).1
  have h_ne_zero_1238 : (h.A.pl p.1.P).T.PrincipalPartBasis (h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ) := hB.log_quadratic_bound height_linear_forms_le
  have hY : prime_ideal_data.T'.PrincipalPartBasis (h.transport_subspace p prime_ideal_data S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (prime_ideal_data.J κ).le_iff_le.1
      rw [h.image_eq_inf p prime_ideal_data hε hu, prime_ideal_data.eval_pow_eq]
      exact inf_le_right
    · apply (prime_ideal_data.J κ).injective
      rw [prime_ideal_data.prime_component_inf, prime_ideal_data.pow_prime_mem r _ hm, prime_ideal_data.pow_prime_mem r _ (Closed_1.origin_mem_unit_cone_1 (T := prime_ideal_data.T') (ι := κ)), prime_ideal_data.eval_pow_eq,
        h.image_eq_inf p prime_ideal_data hε hu, ← height_linear_forms_le.2.2 r hr, ← inf_assoc, inf_right_idem, h_ne_zero_1238.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.pol_102) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.pol_102 := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ Fin_101.eta_100 S := by
    have := Fin_101.subspace_measure_strict_mono.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [Fin_101.bottom_weight_eq_zero] at this
  have hrel := prime_ideal_data.rel_map_eq_smul (h.transport_subspace p prime_ideal_data S) (prime_ideal_data.T'.exists_uniform_valuation_bound_of_is_algebraic 1 (prime_ideal_data.T'.o.pow κ))
  rw [h.image_eq_inf p prime_ideal_data hε hu, prime_ideal_data.pow_prime_mem 1 _ (Closed_1.origin_mem_unit_cone_1 (T := prime_ideal_data.T') (ι := κ)), prime_ideal_data.eval_pow_eq,
    GaloisFixedFields.adic_sequence_local_factor h p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have eq_zero_of_rat_mul_integral : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj eq_zero_of_rat_mul_integral (ENNReal.natCast_ne_top f)).1 hrel
  show (prime_ideal_data.T'.rel (h.transport_subspace p prime_ideal_data S) (prime_ideal_data.T'.exists_uniform_valuation_bound_of_is_algebraic 1 (prime_ideal_data.T'.o.pow κ))).toReal = Fin_101.eta_100 S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem prime_power_approximation (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.transport_subspace p prime_ideal_data (S ⊓ S'.exi_108 (toF t)) =
      h.transport_subspace p prime_ideal_data S ⊓ prime_ideal_data.iso κ (((prime_ideal_data.iso κ').symm (h.transport_subspace p prime_ideal_data S')).exi_108 t) := by
  classical
  apply (prime_ideal_data.J κ).injective
  rw [prime_ideal_data.prime_component_inf, prime_ideal_data.submodule_matrix_condition, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu,
    map_inf, h.frame_base_change_bound, h.A.local_lattice_map_eq_inf]
  unfold subspace_pullback
  rw [int_102.Sub.comap_inf_1]
  have huc : u κ ≤ (u κ').exi_108 (derivation_frame_base_change h.ω t) :=
    int_102.Sub.map_le_iff_le_comap_2.1 (block_image_le _ _ (h.matrix_measure_at_prime _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem adic_sequence_prime_power_bound (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.transport_subspace p prime_ideal_data (S.sum_index_submodule S' : h.W.M.Sub (κ ⊕ κ')) = (h.transport_subspace p prime_ideal_data S).sum_index_submodule (h.transport_subspace p prime_ideal_data S') := by
  classical
  have htop : h.transport_subspace p prime_ideal_data (⊤ : h.W.M.Sub (κ ⊕ κ')) = prime_ideal_data.T'.o.pow (κ ⊕ κ') := by
    apply (prime_ideal_data.J _).injective
    rw [h.image_eq_inf p prime_ideal_data hε hu, prime_ideal_data.eval_pow_eq, map_top, h.A.image_top_eq_power]
    exact inf_eq_right.2 (principal_part_basis_and_membership (h.A.pl p.1.P).T h.ω (h.matrix_measure_at_prime p.1.P) hε hu).1.2.1
  have hsplit : (S.sum_index_submodule S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.exi_108 (toF (complexity_select_option (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.exi_108 (toF (complexity_select_option (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, int_102.Sub.sum_index_submodule_eq_inf, toF, toF, modular_condition_map, modular_condition_map]
  have hc1 : prime_ideal_data.iso (κ ⊕ κ') (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).exi_108 (complexity_select_option (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.transport_subspace p prime_ideal_data S).exi_108 (complexity_select_option ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← modular_condition_map (Int.castRingHom (𝓞 L)), ← toPol_101, prime_ideal_data.integer_matrix_compat, OrderIso.apply_symm_apply]
  have nor_101 : prime_ideal_data.iso (κ ⊕ κ') (((prime_ideal_data.iso κ').symm (h.transport_subspace p prime_ideal_data S')).exi_108 (complexity_select_option (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.transport_subspace p prime_ideal_data S').exi_108 (complexity_select_option ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← modular_condition_map (Int.castRingHom (𝓞 L)), ← toPol_101, prime_ideal_data.integer_matrix_compat, OrderIso.apply_symm_apply]
  have hpo := ((h.exists_prime_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S).1.sum_index_submodule
    (h.exists_prime_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S').1).1
  rw [hsplit, h.prime_power_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard, h.prime_power_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard,
    htop, hc1, nor_101, inf_assoc, ← int_102.Sub.sum_index_submodule_eq_inf]
  exact inf_eq_right.2 hpo.2.1

theorem adic_sequence_valuation_comparison (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t) ≤ h.transport_subspace p prime_ideal_data (S.map (toF t)) := by
  classical
  apply (prime_ideal_data.J κ').le_iff_le.1
  rw [prime_ideal_data.matrix_action, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu, h.embedding_map_base_change]
  unfold block_matrix_image
  exact le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (h.A.local_subspace_map _ _ _))
    ((int_102.Sub.map_monomial_1 _ inf_le_right).trans (block_image_le _ _ (h.matrix_measure_at_prime _) hε hu t))

theorem adic_lifting_estimate (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) (a : prime_ideal_data.T'.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index))
    (ha : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ], ∀ S ∈ prime_ideal_data.T'.C κ, prime_ideal_data.J κ (a.app g S) = (h.A.exists_universal_polynomial_system p.1.P).app g (prime_ideal_data.J κ S))
    (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.transport_subspace p prime_ideal_data S) = h.transport_subspace p prime_ideal_data ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.transport_subspace_mem p prime_ideal_data hε hu S
  apply (prime_ideal_data.J κ).injective
  rw [ha g _ hm, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu,
    (h.A.exists_universal_polynomial_system p.1.P).log_quadratic_bound g (h.A.prime_congruence_1 _ _).1.1 (hu κ).1, h.A.finite_set_identity_at_prime, ← h.eqv_mul_vec,
    action_fixes_admissible _ _ (h.matrix_measure_at_prime _) hε hu]

theorem adic_projection_estimate (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.arithmetic_bounds_of_common_scale) (hU' : U' ∈ h.W.arithmetic_bounds_of_common_scale) :
    h.transport_subspace p prime_ideal_data (U ⊔ U') = h.transport_subspace p prime_ideal_data U ⊔ h.transport_subspace p prime_ideal_data U' := by
  classical
  apply (prime_ideal_data.J Unit).injective
  rw [prime_ideal_data.prime_ideal_map_sup, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu, h.image_eq_inf p prime_ideal_data hε hu, map_sup,
    h.average_norm_sup p.1.P hU hU']
  exact adic_subobject_compatibility _ _ (h.matrix_measure_at_prime _) hε hu hu' _ _ (h.A.prime_congruence_1 _ _).1.1 (h.prime_local_condition_1 _ _)
    (h.A.prime_congruence_1 _ _).1.2.1 (h.A.prime_congruence_1 _ _).1.1 (h.prime_local_condition_1 _ _) (h.A.prime_congruence_1 _ _).1.2.1

def pri_103 (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) : PrimeIdealModel L (𝓞 L) h.W.M p.1.P p.1.pol_102 where
  inj := IsFractionRing.injective (𝓞 L) L
  pairing_singleton_eq_integral := h.W.mass
  T := prime_ideal_data.T'
  relative_submodule_measure_3 := prime_ideal_data.relative_submodule_measure_3
  iso := prime_ideal_data.iso
  rel_iso := prime_ideal_data.rel_iso
  iso_map := prime_ideal_data.iso_map
  integer_matrix_compat := prime_ideal_data.integer_matrix_compat
  subobject_compatibility := prime_ideal_data.subobject_compatibility
  matrix_class_compat := prime_ideal_data.matrix_class_compat
  matrix_compatibility_2 := prime_ideal_data.matrix_compatibility_2
  iterated_derivation_mem_pow_1 := prime_ideal_data.iterated_derivation_mem_pow_1
  matrix_action_condition := prime_ideal_data.matrix_action_condition
  matrix_action_1 := prime_ideal_data.matrix_action_1
  val := prime_ideal_data.val
  sub_residue_mem_next := prime_ideal_data.sub_residue_mem_next
  val_prime_eq_one := prime_ideal_data.val_prime_eq_one
  scalar := prime_ideal_data.scalar
  disjoint_average_norm_dist_bounds {κ} _ := ⟨h.transport_subspace p prime_ideal_data, h.adic_sequence_local_estimate p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard⟩
  prime_congruence_1 S := h.exists_prime_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S
  prime_comparison_eq S S' := h.adic_sequence_prime_power_bound p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S S'
  local_lattice_map_eq_inf t S S' := h.prime_power_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S S'
  local_subspace_map t S := h.adic_sequence_valuation_comparison p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S

end Ext

end com_125.Field
