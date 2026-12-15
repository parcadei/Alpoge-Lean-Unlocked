import P.SharpPairingEstimates_M04220

open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField

private abbrev scalar_of_frame_preserved {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem singleton_matrix_mul_2 {R : Type} [CommRing R] (a b : R) : scalar_of_frame_preserved (a * b) = scalar_of_frame_preserved a * scalar_of_frame_preserved b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem frame_scalar_add {R : Type} [CommRing R] (a b : R) : scalar_of_frame_preserved (a + b) = scalar_of_frame_preserved a + scalar_of_frame_preserved b := by
  ext i j
  simp

private theorem prime_operator_mono (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101)
    {S S' : (A.exi_101 ℓ).T.toint_102.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem masked_prime_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar_of_frame_preserved c) (A.B.disjoint_average_norm_dist_bounds ℓ U) ≤ A.B.disjoint_average_norm_dist_bounds ℓ U := by
  refine (A.B.matrix_bound ℓ _ U).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ?_)
  have e : integer_matrix_to_field (scalar_of_frame_preserved c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (int_102.Sub.map_smul_le _ _ U).trans (int_102.Sub.map_one_1 U).le

private theorem average_distance_top (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) : A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub Unit) = (A.exi_101 ℓ).T.o := by
  rw [A.B.pointwise_eq]
  exact (A.exi_101 ℓ).image_top_eq_power

private theorem average_distance_le_annihilator_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ U ≤ (A.exi_101 ℓ).T.o := by
  rw [← average_distance_top A ℓ]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

private theorem map_pow_le_pow_2 (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) :
    A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o ≤ (A.exi_101 ℓ).T.o := by
  rw [← average_distance_top A ℓ]
  exact masked_prime_bound A ℓ c ⊤

private theorem invariant_subspace_image (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar_of_frame_preserved (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ U) = A.B.disjoint_average_norm_dist_bounds ℓ U := by
  have e : scalar_of_frame_preserved (m : A.Pol_101) = cast_int_matrix A.Pol_101 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.disjoint_average_norm_dist_bounds ℓ U ∈ (A.exi_101 ℓ).T.C Unit := (A.B.prime_congruence_1 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have wed_100 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_identity_at_prime, A.B.exists_monic_annihilator_of_commute ℓ _ hC _ hm0, wed_100, Nat.cast_zero]
  exact Closed_1.zero_stage_eq_self hC

private theorem scalar_operator_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) {S : (A.exi_101 ℓ).T.toint_102.Sub Unit}
    (h : S ≤ (A.exi_101 ℓ).T.o) : A.B.op ℓ (scalar_of_frame_preserved c) S ≤ A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o :=
  prime_operator_mono A ℓ _ h

private theorem masked_operator_comparison (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (α β : A.Pol_101) (hαβ : congruent_mod_nat ℓ α β)
    (Y Z : (A.exi_101 ℓ).T.toint_102.Sub Unit) (hY : A.B.op ℓ (scalar_of_frame_preserved α) (A.exi_101 ℓ).T.o ≤ Y)
    (int_109 : A.B.op ℓ (scalar_of_frame_preserved β) (A.exi_101 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.disjoint_average_norm_dist_bounds ℓ U ≤ (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Y) ⊔ (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.Pol_101) (W : (A.exi_101 ℓ).T.toint_102.Sub Unit), A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o ≤ W →
      A.B.op ℓ (scalar_of_frame_preserved (d * c)) (A.B.disjoint_average_norm_dist_bounds ℓ U) ≤ A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (masked_prime_bound A ℓ _ U) ?_
    rw [mul_comm, singleton_matrix_mul_2, A.B.op_mul]
    exact (scalar_operator_bound A ℓ c ((masked_prime_bound A ℓ d U).trans (average_distance_le_annihilator_bound A ℓ U))).trans hW
  calc A.B.disjoint_average_norm_dist_bounds ℓ U = A.B.op ℓ (scalar_of_frame_preserved (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ U) := (invariant_subspace_image A ℓ m hm U).symm
    _ = A.B.op ℓ (scalar_of_frame_preserved (x * α) + scalar_of_frame_preserved (y * β)) (A.B.disjoint_average_norm_dist_bounds ℓ U) := by rw [← frame_scalar_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z int_109))

private theorem masked_operator_dominance (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (α β : A.Pol_101) (hαβ : congruent_mod_nat ℓ α β)
    (Y Z : (A.exi_101 ℓ).T.toint_102.Sub Unit) (hY : A.B.op ℓ (scalar_of_frame_preserved α) (A.exi_101 ℓ).T.o ≤ Y)
    (int_109 : A.B.op ℓ (scalar_of_frame_preserved β) (A.exi_101 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) Y + (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) Z =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y ⊓ Z) := by
  have sym_101 := (A.exi_101 ℓ).T.rel_sup_add_rel_inf (A := A.B.disjoint_average_norm_dist_bounds ℓ U) (B := A.B.disjoint_average_norm_dist_bounds ℓ U) (a := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Y)
    (b := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.exi_101 ℓ).T.rel_inf_right, (A.exi_101 ℓ).T.rel_inf_right, sup_idem, inf_idem,
    (A.exi_101 ℓ).T.ree_100 (masked_operator_comparison A ℓ α β hαβ Y Z hY int_109 U), zero_add] at sym_101
  rw [sym_101, ← (A.exi_101 ℓ).T.rel_inf_right (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem congruent_mod_nat_mul {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : congruent_mod_nat ℓ a b)
    (hc : congruent_mod_nat ℓ a c) : congruent_mod_nat ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem congruent_mod_nat_one {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : congruent_mod_nat ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem ideal_factorization_condition_holds_1 : sum_rel_le_rel_of_pairwise_congruent := by
  intro A ℓ k a Y X U co_mul_vec_eq_map_of_real_mul_vec hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y v) =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (s.inf Y) ∧ A.B.op ℓ (scalar_of_frame_preserved (∏ v ∈ s, a v)) (A.exi_101 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.exi_101 ℓ).T.ree_100 le_top], le_top⟩
    | insert v s wed_100 ih =>
      have hcop : congruent_mod_nat ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => congruent_mod_nat_mul ℓ) (congruent_mod_nat_one ℓ _)
          fun w hw => co_mul_vec_eq_map_of_real_mul_vec (fun e => wed_100 (e ▸ hw))
      rw [Finset.sum_insert wed_100, Finset.inf_insert, Finset.prod_insert wed_100, ih.1]
      refine ⟨masked_operator_dominance A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [singleton_matrix_mul_2, A.B.op_mul]
        exact (prime_operator_mono A ℓ _ (map_pow_le_pow_2 A ℓ _)).trans (hY v).1
      · rw [mul_comm, singleton_matrix_mul_2, A.B.op_mul]
        exact (prime_operator_mono A ℓ _ (map_pow_le_pow_2 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.exi_101 ℓ).T.rel_antitone_right_1 _ (Finset.le_inf fun v _ => (hY v).2)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
