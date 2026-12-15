module
public import P.MapSmulLe_M02932
public import P.RelativeMeasureTransfer_M05017
public import P.LeadingTermEqNegSum_M00266
public import P.PadicComplexValuation_M73159
public import P.LocalMatrixErrorScalar_M12982
public import P.RelTriangle_M51352

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.GaloisFixedFields
open Ari_102

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem adic_sequence_valuation_bound {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (com_102 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ h_arg_14111 : Ideal (𝓞 L), h_arg_14111.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → a ∉ h_arg_14111 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (com_102 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (com_102 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (congruent_one_pow 2)
  have polynomial_differentiation : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have harnack_imaginary_part : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => polynomial_differentiation (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, harnack_imaginary_part, polynomial_differentiation, ?_⟩
  · have h1 := (com_102 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => polynomial_differentiation ((com_102 _ ha0 2).2 h)
    omega
  · intro h_arg_14111 h_arg_1522 hp' _hne hmem
    have he : ε 2 ∈ h_arg_14111 := Ideal.pow_le_self two_ne_zero (hε0 2 h_arg_14111 h_arg_1522 hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ h_arg_14111 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact h_arg_14111.add_mem (h_arg_14111.sub_mem hmem (h_arg_14111.mul_mem_left _ he)) he
    exact h_arg_1522.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem adic_sequence_residue_card {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (harnack_imaginary_part : a ∈ 𝔓) (polynomial_differentiation : a ∉ 𝔓 ^ 2)
    (h_arg_6739 : ∀ h_arg_14111 : Ideal (𝓞 L), h_arg_14111.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → a ∉ h_arg_14111) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 harnack_imaginary_part)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra eva_108
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ eva_108
    have hIm : I ≤ m := le_sup_left.trans hle
    have h_loc_542 : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_le_4670 : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (h_le_4670 haI)
    by_cases h_arg_7753 : m = 𝔓
    · rw [h_arg_7753] at hIm
      exact polynomial_differentiation (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact h_arg_6739 m hm.isPrime h_loc_542 h_arg_7753 ham
  have h_loc_5459 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 h_loc_5459
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, h_loc_19008⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [h_loc_19008, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_loc_5459, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : PadicComplexValuation L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (prime_ideal_data : RelativeMeasureTransfer (h.A.pl p.1.P).T h.ω p.1.P p.1.pol_102 u f)

include prime_ideal_data in
theorem adic_sequence_local_factor (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * Fin_101.eta_100 S) := by
  classical
  haveI : p.1.pol_102.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.matrix_measure_condition p.1.P := h.matrix_measure_at_prime p.1.P
  have hε' : adic_sequence_condition (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, harnack_imaginary_part, polynomial_differentiation, h_arg_6739⟩ :=
    adic_sequence_valuation_bound (P := p.1.P) p.1.pol_102 prime_ideal_data.val prime_ideal_data.sub_residue_mem_next prime_ideal_data.val_prime_eq_one ε congruent_one_pow hε0
  have hnorm := adic_sequence_residue_card (P := p.1.P) p.1.pol_102 hcard a ha0 harnack_imaginary_part polynomial_differentiation h_arg_6739
  have h_ne_zero_72 : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have h_loc_6126 := h.local_matrix_error_scalar p.1.P S a ha0
  rw [hnorm] at h_loc_6126
  unfold DenseRationalPlaceSystem.local_matrix_error at h_loc_6126
  rw [← h.embedding_map_base_change, Ext.to_field_scalar_matrix, h.submodule_map_smul S h_ne_zero_72] at h_loc_6126
  have h_loc_19980 := (h.A.prime_congruence_1 p.1.P (h.e κ S)).1
  have hBs := h.prime_local_condition_1 p.1.P S
  have height_linear_forms_le := principal_part_basis_and_membership (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have h_loc_20714 := principal_part_basis_and_membership (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := compatible_subobjects_complementary (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.disjoint_average_norm_dist_bounds p.1.P (h.e κ S) = B at h_loc_6126 h_loc_19980 hBs ⊢
  have h_loc_24344 : (h.A.pl p.1.P).T.rel B (scalar_subobject_transform (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S) := h_loc_6126
  have h_mem_2022 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_loc_19980.1 height_linear_forms_le.1.1
  have h_mem_1328 : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem h_loc_19980.1 h_loc_20714.1.1
  have h_loc_6264 : (h.A.pl p.1.P).T.PrincipalPartBasis (B ⊓ u κ) := h_loc_19980.log_quadratic_bound height_linear_forms_le.1
  have hX : scalar_subobject_transform (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) := by
    have e := valuation_of_prime_power (h.A.pl p.1.P).T h.ω hT hε p.1.pol_102 prime_ideal_data.val prime_ideal_data.sub_residue_mem_next prime_ideal_data.val_prime_eq_one congruent_one_pow hε0 hu
      (B ⊓ u κ) h_mem_2022 (indexed_submodule_inf hBs height_linear_forms_le.2) 0
      (by rw [neg_zero, Closed_1.zero_stage_eq_self height_linear_forms_le.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : scalar_subobject_transform (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    adic_sequence_matrix_condition (h.A.pl p.1.P).T h.ω hT hε p.1.pol_102 congruent_one_pow hε0 hu' (B ⊓ u' κ) h_mem_1328
      (indexed_submodule_inf hBs h_loc_20714.2) 0 (by rw [neg_zero, Closed_1.zero_stage_eq_self h_loc_20714.1.1]; exact inf_le_right) a h_arg_6739
  have hsplit := leading_term_eq_neg_sum (h.A.pl p.1.P).T h.ω hT hε hu hu' B h_loc_19980.1 hBs h_loc_19980.2.1
  have is_unit_of_matrix_base_change : scalar_subobject_transform (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : scalar_subobject_transform (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        scalar_subobject_transform (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ scalar_subobject_transform (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      int_102.Sub.subspace_correspondence_map_sup _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [is_unit_of_matrix_base_change] at h_loc_24344
  have h_loc_10840 : (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.ackermann_iterate_bound 1 zero_le_one _ h_mem_2022
  have h_mem_2424 : (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.iterate_mem_ratio_closure 1 _ h_mem_2022) h_mem_1328
  have h_loc_20007 : indexed_submodule_condition (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← is_unit_of_matrix_base_change]
    exact indexed_submodule_block_image _ hBs
  have h_le_1764 : (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (h_loc_10840.trans inf_le_left) inf_le_left).trans h_loc_19980.2.1
  have hrel := compatible_subobject_comparison (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ h_loc_19980.1 hBs h_loc_19980.2.1 h_mem_2424 h_loc_20007 h_le_1764
  have hm1 : ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (h_loc_10840.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have par_101 : ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (h_loc_10840.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, par_101, MatrixSubspaces_1.rel_self, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.exists_uniform_valuation_bound_of_is_algebraic 1 (B ⊓ u κ)) := by
    apply MatrixSubspaces_1.rel_eq_of_inf_eq
    rw [inf_eq_right.2 h_loc_10840]
    apply le_antisymm
    · rw [← h_loc_6264.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((Closed_1.transform_le_transform_iff 1 height_linear_forms_le.1.1 Closed_1.origin_mem_unit_cone_1).2 height_linear_forms_le.1.2.1)
    · exact le_inf h_loc_10840 ((Closed_1.transform_le_transform_iff 1 h_mem_2022 height_linear_forms_le.1.1).2 inf_le_right)
  rw [hcong, ← hrel, h_loc_24344, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end com_125.Field.GaloisFixedFields
