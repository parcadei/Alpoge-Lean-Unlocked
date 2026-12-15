module
public import P.ImageEqInf_M69161
public import P.BaseChangeMatrixIntertwining_M50123
public import P.IntegralBasisReductionMono_M86804
public import P.MapSmulLe_M02932
public import P.LeadingTermEqNegSum_M00266
public import P.DomainMul_M02695
public import P.PowUnit_M38715
public import P.TransformMemOfMem_M65676
public import P.MapAddLeSup_M69789
public import P.RelTriangle_M51352

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.DedekindIdeal_2
open Ari_102 com_125.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)

theorem dvd_scalar_base_change_sub {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) k i - derivation_frame_base_change ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [derivation_frame_base_change, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem scalar_transform_zero {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω (0 : O) S = ⊥ := by
  have e : derivation_frame_base_change ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [derivation_frame_base_change]
  simp only [scalar_subobject_transform, block_matrix_image, e, int_102.Sub.map_zero_matrix]

theorem scalar_transform_mul {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (scalar_subobject_transform T ω b S) = scalar_subobject_transform T ω (a * b) S := by
  classical
  have e : derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) * derivation_frame_base_change ω (b • (1 : Matrix κ κ O)) =
      derivation_frame_base_change ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← domain_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [scalar_subobject_transform, block_matrix_image, int_102.Sub.ring_map_comp_compatible, e]

theorem padic_val_prime_pow_1 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem compatible_family_of_prime_divisibility {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.matrix_measure_condition P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (wed_100 : subobject_family_compatible T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a (v κ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ scalar_subobject_transform T ω (η N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) := by
    rw [← ((wed_100 κ).2 N)]; exact le_sup_left
  refine (int_102.Sub.map_monomial_1 _ h1).trans ?_
  rw [int_102.Sub.subspace_correspondence_map_sup]
  change scalar_subobject_transform T ω a (scalar_subobject_transform T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [scalar_transform_mul]
  refine sup_le ?_ (FiniteMatrixBounds_1.map_scaled_power_le (T := T) (N : ℝ) (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))))
  have h2 := PolynomialMatrixMethods.map_le_sup_of_congruence (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := derivation_frame_base_change ω ((a * η N) • (1 : Matrix κ κ O))) (t' := derivation_frame_base_change ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => dvd_scalar_base_change_sub ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_prime_pow_1] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := scalar_transform_zero T ω (T.o.pow (κ × D))
  simp only [scalar_subobject_transform, block_matrix_image] at h3
  rw [h3]
  exact bot_le

theorem prime_power_membership_of_valuation [IsDedekindDomain O] {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O}
    (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : indexed_submodule_condition T ω B)
    (h_loc_490 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (derivation_frame_base_change ω (ε 1 • t))) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D))) =
      T.rel (block_matrix_image T ω t (B ⊓ u κ)) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ')) := by
  classical
  have hε' : adic_sequence_condition (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have eva_108 : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using congruent_one_pow 1
  have h_loc_9311 : ε 1 ∉ 𝔓 := fun hm => eva_108 (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have h_ne_zero_451 : ε 1 ≠ 0 := fun h0 => h_loc_9311 (h0 ▸ 𝔓.zero_mem)
  have height_cons_one_le_sum : val (ε 1) = 0 := by
    by_contra wed_100
    exact h_loc_9311 (by simpa using (com_102 _ h_ne_zero_451 1).2 (Nat.one_le_iff_ne_zero.2 wed_100))
  have height_linear_forms_le := principal_part_basis_and_membership T ω hT hε hu (κ := κ)
  have hvp := principal_part_basis_and_membership T ω hT hε hu (κ := κ')
  have hcompl := compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ')
  have h_ne_zero_1238 : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB height_linear_forms_le.1.1
  have hs : scalar_subobject_transform T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [valuation_of_prime_power T ω hT hε 𝔓 val com_102 hP congruent_one_pow hε0 hu (B ⊓ u κ) h_ne_zero_1238 (indexed_submodule_inf hBs height_linear_forms_le.2) 0
      (by rw [neg_zero, Closed_1.zero_stage_eq_self height_linear_forms_le.1.1]; exact inf_le_right) (ε 1) h_ne_zero_451, height_cons_one_le_sum, Nat.cast_zero,
      Closed_1.zero_stage_eq_self h_ne_zero_1238]
  have hX1 : (B ⊓ u κ).map (derivation_frame_base_change ω (ε 1 • t)) = block_matrix_image T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, domain_mul, ← int_102.Sub.ring_map_comp_compatible]
    change block_matrix_image T ω t (scalar_subobject_transform T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have h_le_3073 : block_matrix_image T ω t (B ⊓ u κ) ≤ u κ' :=
    (int_102.Sub.map_monomial_1 _ inf_le_right).trans (block_image_le T ω hT hε hu t)
  have h_le_7496 : (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ≤ u' κ' :=
    (int_102.Sub.map_monomial_1 _ inf_le_right).trans (block_image_le T ω hT hε' hu' (ε 1 • t))
  have h_le_1901 : (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, domain_mul, ← int_102.Sub.ring_map_comp_compatible]
    refine (int_102.Sub.map_monomial_1 _ ((int_102.Sub.map_monomial_1 _ inf_le_right).trans
      (block_image_le T ω hT hε' hu' t))).trans ?_
    have height_bound_prod : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := compatible_family_of_prime_divisibility T ω (κ := κ') hT hu' (ε 1) 1 height_bound_prod
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (derivation_frame_base_change ω (ε 1 • t)) = block_matrix_image T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) := by
    conv_lhs => rw [leading_term_eq_neg_sum T ω hT hε hu hu' B hB hBs h_loc_490]
    rw [int_102.Sub.subspace_correspondence_map_sup, hX1]
  have h_mem_223 : B.map (derivation_frame_base_change ω (ε 1 • t)) ∈ T.C (κ' × D) := T.matrix_mem_1 _ B hB
  have hXs : indexed_submodule_condition T ω (B.map (derivation_frame_base_change ω (ε 1 • t))) := indexed_submodule_block_image (ε 1 • t) hBs
  have h_loc_23015 : B.map (derivation_frame_base_change ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (int_102.Sub.map_monomial_1 _ h_loc_490).trans (map_power_le_power _)
  have h_loc_5735 : T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.iterate_mem_ratio_closure 1 _ Closed_1.origin_mem_unit_cone_1
  have hPs : indexed_submodule_condition T ω (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D))) := fun a =>
    FiniteMatrixBounds_1.map_scaled_power_le (T := T) 1 _
  have h_loc_10913 : T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.ackermann_iterate_bound 1 zero_le_one _ Closed_1.origin_mem_unit_cone_1
  have hm1 : (block_matrix_image T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t))) ⊓ u κ' = block_matrix_image T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ h_le_3073]
    have e : (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans h_le_7496)
    rw [e, sup_bot_eq]
  have par_101 : (block_matrix_image T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ h_le_7496]
    have e : block_matrix_image T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans h_le_3073) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have house_zero_2 : T.rel ((B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t))) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf h_le_1901 h_le_7496
    rw [MatrixSubspaces_1.rel_eq_of_inf_eq _ (show (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (derivation_frame_base_change ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      MatrixSubspaces_1.rel_self]
  rw [compatible_subobject_comparison T ω hT hε hu hu' _ _ h_mem_223 hXs h_loc_23015 h_loc_5735 hPs h_loc_10913, hX, hm1, par_101, hp1, house_zero_2, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : PadicComplexValuation L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (prime_ideal_data : RelativeMeasureTransfer (h.A.pl p.1.P).T h.ω p.1.P p.1.pol_102 u f)

theorem prime_power_separator_bound (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.exi_111 ((h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S)).map (derivation_frame_base_change h.ω (ε 1 • t))) =
      (f : ℝ) * prime_ideal_data.T'.exi_111 (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) := by
  classical
  haveI : p.1.pol_102.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.matrix_measure_condition p.1.P := h.matrix_measure_at_prime p.1.P
  have blo_104 := Ext.adic_sequence_congruence h p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S
  have h_loc_19980 := (h.A.prime_congruence_1 p.1.P (h.e κ S)).1
  have hBs := h.prime_local_condition_1 p.1.P S
  have h_loc_15115 : (f : ℝ) * prime_ideal_data.T'.exi_111 (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) =
      ((h.A.pl p.1.P).T.rel (block_matrix_image (h.A.pl p.1.P).T h.ω t (h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ'))).toReal := by
    rw [Closed_1.exi_111, ← blo_104, ← prime_ideal_data.matrix_action, ← prime_ideal_data.eval_pow_eq κ', ← prime_ideal_data.pow_prime_mem 1 (prime_ideal_data.T'.o.pow κ') Closed_1.origin_mem_unit_cone_1, prime_ideal_data.rel_map_eq_smul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [h_loc_15115, Closed_1.exi_111]
  congr 1
  exact prime_power_membership_of_valuation (h.A.pl p.1.P).T h.ω hT hε p.1.pol_102 prime_ideal_data.val prime_ideal_data.sub_residue_mem_next prime_ideal_data.val_prime_eq_one congruent_one_pow hε0 hu hu' t _
    h_loc_19980.1 hBs h_loc_19980.2.1

end com_125.Field.DedekindIdeal_2
