import P.PowDvdOfMemSupSpan_M29478

noncomputable section
namespace w_arith.UniformTestBounds.PolynomialValuations_2
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem exists_common_denominator_of_transcendental {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := has_bounded_polynomial_representation.V.exists_rational_function_tower (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem residue_sum_smul_2 (V : ValuationExtensionWithFrame L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.dist_le_of_rare_residue_error (∑ i ∈ s, f i) = ∑ i ∈ s, V.dist_le_of_rare_residue_error (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.ad_mul_vec_eq_zero_map⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.residue_reduction_add h0 h1, h2]⟩

theorem eq_of_pow_eq_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem valuation_pow_factorization [IsAlgClosed K] (V : ValuationExtensionWithFrame L W) {x : L} (x0 : x ≠ 0) {ci exists_alg_equiv_of_fixed_values : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L exists_alg_equiv_of_fixed_values) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have h_loc_18304 : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L exists_alg_equiv_of_fixed_values) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L exists_alg_equiv_of_fixed_values) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq h_loc_18304 (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (exists_alg_equiv_of_fixed_values / ci) (Nat.succ_pos m)
  refine ⟨b, eq_of_pow_eq_pow (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem value_1 [IsAlgClosed K] [has_bounded_polynomial_representation.V.Mie_100 K L] [IsAlgClosed (ResidueField W)] (V : ValuationExtensionWithFrame L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.exi_138
  have trace_bound_of_entry_bounds := transcendental_of_translated_frame V ht
  have := has_bounded_polynomial_representation.V.finite_dimensional_adjoin_transcendental trace_bound_of_entry_bounds
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := exists_common_denominator_of_transcendental trace_bound_of_entry_bounds (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have eva_108 : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => trace_bound_of_entry_bounds ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have com_102 : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have tan_101 : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := valuation_of_unit_differences V ht (q i) tan_101
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨ist_101, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := eva_108 _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q ist_101) * x ^ ist_101 ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, h_ne_41⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ ist_101 ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q ist_101) * x ^ ist_101) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase ist_101,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q ist_101) * x ^ ist_101) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at h_ne_41; exact h1 h_ne_41
  obtain ⟨ci, h_loc_12627, hci⟩ := com_102 ist_101 h1
  obtain ⟨exists_alg_equiv_of_fixed_values, h_arg_8521, hcj⟩ := com_102 j hj0
  rw [hci, hcj] at h_ne_41
  rcases lt_or_gt_of_ne hji with h | h
  · exact valuation_pow_factorization V x0 h_loc_12627 h h_ne_41.symm
  · exact valuation_pow_factorization V x0 h_arg_8521 h h_ne_41

theorem embedding_of_transcendence_basis [IsAlgClosed K] [has_bounded_polynomial_representation.V.Mie_100 K L] [IsAlgClosed (ResidueField W)] (V : ValuationExtensionWithFrame L W) {t : L}
    (ht : TranslatedFrame K V.V t) (s : Finset V.extended_coordinate_values)
    (hs : LinearIndependent (ResidueField W)⟮V.dist_le_of_rare_residue_error t⟯ fun i : s => (i : V.extended_coordinate_values))
    (l : V.extended_coordinate_values → L) (hl : ∀ y, l y ∈ V.V ∧ V.dist_le_of_rare_residue_error (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have trace_bound_of_entry_bounds := transcendental_of_translated_frame V ht
  have hτ := (translated_frame_iff_transcendental V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 mul_vec_mem_kernel
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := exists_common_denominator_of_transcendental trace_bound_of_entry_bounds s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have tan_101 : q i0 ≠ 0 := fun e => by
    have := hq i0 mul_vec_mem_kernel
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => trace_bound_of_entry_bounds ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, ist_101, hi1, n, hn⟩ := exists_normalized_polynomial_family (W := W) s' q ⟨i0, mul_vec_mem_kernel, tan_101⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (residue_aeval_eq_aeval_map V ht.1 (p i)).1 (hl i).1
  have h_loc_22248 : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have h_loc_10644 := (residue_sum_smul_2 V s' _ hmem).2
  rw [h_loc_22248, V.ad_mul_vec_eq_zero_map] at h_loc_10644
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.dist_le_of_rare_residue_error t)) ((p i).map (residue W)) •
      (i : V.extended_coordinate_values) = 0 := by
    rw [h_loc_10644]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.reduce_prime_pow_mul (residue_aeval_eq_aeval_map V ht.1 (p i)).1 (hl i).1, (residue_aeval_eq_aeval_map V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.extended_coordinate_values) (hs s' _ h0 ist_101 hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p ist_101).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem fif_100 [IsAlgClosed K] [has_bounded_polynomial_representation.V.Mie_100 K L] [IsAlgClosed (ResidueField W)] (V : ValuationExtensionWithFrame L W) :
    has_bounded_polynomial_representation.V.Mie_100 (ResidueField W) V.extended_coordinate_values := by
  obtain ⟨t, ht⟩ := V.exi_138
  have := has_bounded_polynomial_representation.V.finite_dimensional_adjoin_transcendental (transcendental_of_translated_frame V ht)
  choose l level_ne_one exc_100 using V.exists_preimage_of_integral
  refine ⟨⟨V.dist_le_of_rare_residue_error t, (translated_frame_iff_transcendental V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (embedding_of_transcendence_basis V ht s hs l fun y => ⟨level_ne_one y, exc_100 y⟩).fintype_card_le_finrank
  simpa using this

end w_arith.UniformTestBounds.PolynomialValuations_2
