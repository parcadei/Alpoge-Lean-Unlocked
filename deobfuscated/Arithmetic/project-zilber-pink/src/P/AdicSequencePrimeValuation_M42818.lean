module
public import P.SublatticeTransformVal_M11735
public import P.PrincipalPartBasisAndMembership_M57117
public import P.RelTriangle_M51352
public import P.DetScalarBaseChange_M07834
public import P.PrimeIdealUniformizerCondition_M76750

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem adic_sequence_prime_valuation [IsDedekindDomain O] {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (com_102 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal O), h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (dif_105 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.exi_111 (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : adic_sequence_condition P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := exists_compatible_adic_family T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (com_102 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (com_102 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with h_arg_1638
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (congruent_one_pow 2)
  have harnack_imaginary_part : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [h_arg_1638]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have polynomial_differentiation : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [h_arg_1638]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (congruent_one_pow 2)))
  have ha' : ∀ h_arg_14111 : Ideal O, h_arg_14111.IsPrime → ((P : ℕ) : O) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → a ∉ h_arg_14111 := by
    intro h_arg_14111 h_arg_1522 hP' eva_108 h
    have h2 : ε 2 ∈ h_arg_14111 := Ideal.pow_le_self two_ne_zero (hε0 2 h_arg_14111 h_arg_1522 hP' eva_108)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [h_arg_1638]; ring
    exact h_arg_1522.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ h_arg_14111.sub_mem h (h_arg_14111.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => polynomial_differentiation (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (com_102 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => polynomial_differentiation ((com_102 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_loc_11548 : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := principal_part_basis_and_membership T ω hT hε hu (κ := κ)
  have h_loc_21749 := principal_part_basis_and_membership T ω hT hε' hu' (κ := κ)
  have hA : scalar_subobject_transform T ω a (u κ) = T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) := by
    have h := valuation_of_prime_power T ω hT hε 𝔓 val com_102 hP congruent_one_pow hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, Closed_1.zero_stage_eq_self hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : scalar_subobject_transform T ω a (u' κ) = u' κ :=
    adic_sequence_matrix_condition T ω hT hε 𝔓 congruent_one_pow hε0 hu' (u' κ) h_loc_11548 h_loc_21749.2 0
      (le_of_eq (by rw [neg_zero, Closed_1.zero_stage_eq_self h_loc_11548])) a ha'
  obtain ⟨hsup, hinf⟩ := compatible_subobjects_complementary T ω hT hε hu hu' (κ := κ)
  have h_le_3549 : T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ≤ u κ := T.ackermann_iterate_bound 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))) = T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ := by
    rw [← hsup, int_102.Sub.subspace_correspondence_map_sup]
    exact congrArg₂ (· ⊔ ·) hA hB
  have h_loc_11894 : u κ ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ) = T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h_le_3549, inf_comm, hinf, sup_bot_eq]
  have h_prime : T.rel (u κ) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ) :=
    MatrixSubspaces_1.rel_eq_of_inf_eq _ ((hpu.1.2.2 1 zero_le_one).trans h_loc_11894.symm)
  have h_loc_20518 : T.rel (T.o.pow (κ × D)) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 h_le_3549, hsup]
    rw [e, MatrixSubspaces_1.rel_sup_right_1]
  have wed_100 := DedekindMatrices.prime_ideal_uniformizer_condition ω P 𝔓 f hcard a harnack_imaginary_part polynomial_differentiation ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at wed_100; omega
  have hd := DedekindMatrices.det_scalar_base_change ω (κ := κ) a
  have has_matrix_derivative_at_ratio : (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have h_loc_15804 : padicValInt P (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at wed_100
    rw [wed_100]
  have key := dif_105 (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))) has_matrix_derivative_at_ratio
  rw [hao, h_loc_20518, h_loc_15804] at key
  unfold Closed_1.exi_111
  rw [h_prime, key, ENNReal.toReal_natCast]
  push_cast
  ring

end com_125.Field
