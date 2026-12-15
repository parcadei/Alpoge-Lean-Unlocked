module
public import P.RationalBoundsOfDegreeHeight_M47507
import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def transcendence_basis_height_bound (e H : ℕ) : ℕ := (2 * H * H + 1) ^ (e * e)

theorem degree_height_bound_mono_1 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : transcendence_basis_height_bound e H ≤ transcendence_basis_height_bound e' H' := by
  unfold transcendence_basis_height_bound
  calc (2 * H * H + 1) ^ (e * e) ≤ (2 * H' * H' + 1) ^ (e * e) := by gcongr
    _ ≤ (2 * H' * H' + 1) ^ (e' * e') := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul he he)

theorem primrec_interpolation_bound : Primrec₂ transcendence_basis_height_bound := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hb : Primrec fun H : ℕ => 2 * H * H + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) Primrec.id)
  exact ten_101.comp (hb.comp Primrec.snd) (Primrec.nat_mul.comp Primrec.fst Primrec.fst)

private theorem lagrange_height_factor_le {n e H : ℕ} (h1 : 1 ≤ n) (hn : n ≤ e) :
    (H * H) ^ (n - 1) * ((2 * H * H) ^ (n - 1)) ^ (n - 1) ≤ transcendence_basis_height_bound e H := by
  have hH : H * H ≤ 2 * H * H + 1 := by nlinarith
  have h_le_7456 : 2 * H * H ≤ 2 * H * H + 1 := Nat.le_succ _
  calc (H * H) ^ (n - 1) * ((2 * H * H) ^ (n - 1)) ^ (n - 1)
      ≤ (2 * H * H + 1) ^ (n - 1) * ((2 * H * H + 1) ^ (n - 1)) ^ (n - 1) := by gcongr
    _ = (2 * H * H + 1) ^ ((n - 1) * (n - 1 + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ transcendence_basis_height_bound e H := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul (by omega) (by omega))

private theorem coeff_derivative_mul_top (P Q : ℚ[X]) :
    (derivative P * Q).coeff (P.natDegree + Q.natDegree - 1) =
      P.natDegree * P.leadingCoeff * Q.leadingCoeff := by
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · rw [derivative_of_natDegree_zero h, zero_mul, coeff_zero, h]
    simp
  · obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have h1 : (derivative P).natDegree ≤ m := by
      have := natDegree_derivative_le P
      omega
    have hidx : P.natDegree + Q.natDegree - 1 = m + Q.natDegree := by omega
    rw [hidx, coeff_mul_add_eq_of_natDegree_le h1 le_rfl, coeff_derivative, leadingCoeff,
      leadingCoeff, hm]
    push_cast
    ring

private theorem nat_degree_wronskian (P Q : ℚ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : P.natDegree ≠ Q.natDegree) :
    (derivative P * Q - P * derivative Q).natDegree = P.natDegree + Q.natDegree - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le P; omega)
    · rcases Nat.eq_zero_or_pos Q.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le Q; omega)
  · rw [coeff_sub, coeff_derivative_mul_top, mul_comm P, add_comm P.natDegree,
      coeff_derivative_mul_top]
    have eva_108 : (P.natDegree : ℚ) ≠ Q.natDegree := by exact_mod_cast h
    rw [show (P.natDegree : ℚ) * P.leadingCoeff * Q.leadingCoeff -
        Q.natDegree * Q.leadingCoeff * P.leadingCoeff =
        (P.natDegree - Q.natDegree) * (P.leadingCoeff * Q.leadingCoeff) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr eva_108)
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ))

private theorem derivative_prod_linear_powers (l : Finset ℚ) (e : ℚ → ℕ) :
    (∏ j ∈ l, (X - C j)) * derivative (∏ i ∈ l, (X - C i) ^ e i) =
      (∏ i ∈ l, (X - C i) ^ e i) * ∑ i ∈ l, C (e i : ℚ) * ∏ j ∈ l.erase i, (X - C j) := by
  rw [derivative_prod_finset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [derivative_X_sub_C_pow, ← Finset.mul_prod_erase l (fun j => X - C j) hi,
    ← Finset.mul_prod_erase l (fun j => (X - C j) ^ e j) hi]
  rcases Nat.eq_zero_or_pos (e i) with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, e i = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

private def rational_size_condition (q : ℚ) (A B : ℕ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ a.natAbs ≤ A ∧ b ≤ B ∧ q = a / b

private theorem rational_size_condition.fg_adjoin_and_is_transcendence_basis {x y : ℚ} {A B : ℕ} (hx : rational_size_condition x A B) (hy : rational_size_condition y A B) :
    rational_size_condition (x - y) (2 * A * B) (B * B) := by
  obtain ⟨a, b, hb, ha, h_le_1937, rfl⟩ := hx
  obtain ⟨a', b', hb', ha', h_arg_10502, rfl⟩ := hy
  refine ⟨a * b' - a' * b, b * b', Nat.mul_pos hb hb', ?_, Nat.mul_le_mul h_le_1937 h_arg_10502, ?_⟩
  · calc (a * b' - a' * b).natAbs ≤ (a * b').natAbs + (a' * b).natAbs := Int.natAbs_sub_le _ _
      _ = a.natAbs * b' + a'.natAbs * b := by simp [Int.natAbs_mul]
      _ ≤ A * B + A * B := Nat.add_le_add (Nat.mul_le_mul ha h_arg_10502) (Nat.mul_le_mul ha' h_le_1937)
      _ = 2 * A * B := by ring
  · rw [div_sub_div _ _ (by positivity) (by positivity)]
    push_cast
    ring

private theorem rational_size_condition.mul {x y : ℚ} {A B A' B' : ℕ} (hx : rational_size_condition x A B) (hy : rational_size_condition y A' B') :
    rational_size_condition (x * y) (A * A') (B * B') := by
  obtain ⟨a, b, hb, ha, h_le_1937, rfl⟩ := hx
  obtain ⟨a', b', hb', ha', h_arg_10502, rfl⟩ := hy
  refine ⟨a * a', b * b', Nat.mul_pos hb hb', ?_, Nat.mul_le_mul h_le_1937 h_arg_10502, ?_⟩
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha ha'
  · push_cast; rw [div_mul_div_comm]

private theorem rational_size_condition.witt_filtration_finset_prod {s : Finset ℚ} {f : ℚ → ℚ} {A B : ℕ} (h : ∀ j ∈ s, rational_size_condition (f j) A B) :
    rational_size_condition (∏ j ∈ s, f j) (A ^ s.card) (B ^ s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 1, one_pos, by simp, by simp, by simp⟩
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ', pow_succ']
    exact (h j (Finset.mem_cons_self j s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private theorem rational_size_condition.exi_104 {x : ℚ} {A B : ℕ} (hx : rational_size_condition x A B) (h0 : x ≠ 0) : rational_size_condition x⁻¹ B A := by
  obtain ⟨a, b, hb, ha, h_le_1937, rfl⟩ := hx
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hn : n ≠ 0 := by rintro rfl; simp at h0
    exact ⟨b, n, Nat.pos_of_ne_zero hn, by simpa using h_le_1937, by simpa using ha, by push_cast; rw [inv_div]⟩
  · have hn : n ≠ 0 := by rintro rfl; simp at h0
    refine ⟨-b, n, Nat.pos_of_ne_zero hn, by simpa using h_le_1937, by simpa using ha, ?_⟩
    push_cast
    rw [inv_div, div_neg, neg_div]

private theorem rational_bound_of_linear_bound {i : ℚ} {H : ℕ} (h : rational_polynomial_bounds (X - C i) 1 H) : rational_size_condition i H H := by
  obtain ⟨m, hm0, h_loc_17746, -, hz⟩ := h
  obtain ⟨z, h_mem_2001, hz⟩ := hz 0
  refine ⟨-z, m, hm0, ?_, h_loc_17746, ?_⟩
  · rwa [Int.natAbs_neg, ← Int.ofNat_le, Int.natCast_natAbs]
  · have hm : (m : ℚ) ≠ 0 := by positivity
    simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero] at hz
    push_cast
    rw [eq_div_iff hm, hz]
    ring

theorem exists_disjoint_equal_degree_products {l : Finset ℚ} {e H : ℕ} (hl : 2 ≤ l.card) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, rational_polynomial_bounds (X - Polynomial.C i) 1 H) :
    ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
      ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
        (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1 ∧
      ∀ i ∈ l, a i + c i ≤ transcendence_basis_height_bound e H := by
  obtain ⟨r, hr⟩ : ∃ r : ℚ → ℚ, r = fun i => (∏ j ∈ l.erase i, (i - j))⁻¹ := ⟨_, rfl⟩
  have h_loc_4064 : ∑ i ∈ l, C (r i) * ∏ j ∈ l.erase i, (X - C j) = 1 := by
    rw [← Lagrange.sum_basis (s := l) (v := id) (Set.injOn_id _) (Finset.card_pos.mp (by omega))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, id]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hr]
  have computability_principle_3 : ∀ i ∈ l, rational_size_condition (r i) ((H * H) ^ (l.card - 1)) ((2 * H * H) ^ (l.card - 1)) := by
    intro i hi
    rw [hr, ← Finset.card_erase_of_mem hi]
    refine (rational_size_condition.witt_filtration_finset_prod fun j hj => (rational_bound_of_linear_bound (hs i hi)).fg_adjoin_and_is_transcendence_basis
      (rational_bound_of_linear_bound (hs j (Finset.mem_of_mem_erase hj)))).exi_104 ?_
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
  choose! u v height_cons_one_le_sum hu h_loc_21411 huv using computability_principle_3
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ i ∈ l, v i := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd ▸ Finset.prod_ne_zero_iff.mpr fun i hi => (height_cons_one_le_sum i hi).ne')
  have hk : ∀ i ∈ l, ∃ z : ℤ, (z : ℚ) = d * r i ∧ z.natAbs ≤ transcendence_basis_height_bound e H := by
    intro i hi
    refine ⟨u i * ((∏ j ∈ l.erase i, v j : ℕ) : ℤ), ?_, ?_⟩
    · have h0 : (v i : ℚ) ≠ 0 := by exact_mod_cast (height_cons_one_le_sum i hi).ne'
      rw [hd, ← Finset.mul_prod_erase l v hi, huv i hi]
      push_cast
      field_simp
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (Nat.mul_le_mul (hu i hi) (Finset.prod_le_pow_card _ _ _ fun j hj =>
        h_loc_21411 j (Finset.mem_of_mem_erase hj))).trans ?_
      rw [Finset.card_erase_of_mem hi]
      exact lagrange_height_factor_le (by omega) hle
  choose! k hk residue_matrix_finset_property using hk
  obtain ⟨a, ha⟩ : ∃ a : ℚ → ℕ, a = fun i => (k i).toNat := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ → ℕ, c = fun i => (-k i).toNat := ⟨_, rfl⟩
  have hac : ∀ i, (a i : ℚ) - c i = k i := fun i => by
    rw [ha, hc]; exact_mod_cast Int.toNat_sub_toNat_neg (k i)
  have noe_100 : ∀ i ∈ l, a i + c i ≤ transcendence_basis_height_bound e H := fun i hi => by
    simpa only [ha, hc, Int.toNat_add_toNat_neg_eq_natAbs] using residue_matrix_finset_property i hi
  refine ⟨a, c, fun i _ => by rw [ha, hc]; dsimp only; omega, ?_⟩
  have h1 := derivative_prod_linear_powers l a
  have h2 := derivative_prod_linear_powers l c
  have h_measurable_7 : (∏ i ∈ l, (X - C i) ^ a i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C i).pow _
  have h_loc_21879 : (∏ i ∈ l, (X - C i) ^ c i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C i).pow _
  have hfm : (∏ j ∈ l, (X - C j)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C i
  have h_loc_13924 : (∏ j ∈ l, (X - C j)).natDegree = l.card := by
    rw [natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C i)]; simp
  generalize ∏ i ∈ l, (X - C i) ^ a i = A at h1 h_measurable_7 ⊢
  generalize ∏ i ∈ l, (X - C i) ^ c i = D at h2 h_loc_21879 ⊢
  generalize ∏ j ∈ l, (X - C j) = f at h1 h2 hfm h_loc_13924
  have hW : f * (derivative A * D - A * derivative D) = C (d : ℚ) * (A * D) := by
    calc f * (derivative A * D - A * derivative D)
        = (f * derivative A) * D - A * (f * derivative D) := by ring
      _ = A * D * (∑ i ∈ l, C (a i : ℚ) * ∏ j ∈ l.erase i, (X - C j) -
            ∑ i ∈ l, C (c i : ℚ) * ∏ j ∈ l.erase i, (X - C j)) := by rw [h1, h2]; ring
      _ = A * D * (C (d : ℚ) * ∑ i ∈ l, C (r i) * ∏ j ∈ l.erase i, (X - C j)) := by
          congr 1
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← sub_mul, ← C_sub, hac, hk i hi, C_mul, mul_assoc]
      _ = C (d : ℚ) * (A * D) := by rw [h_loc_4064]; ring
  have h_loc_18780 : C (d : ℚ) ≠ 0 := C_ne_zero.mpr has_matrix_derivative_at_ratio
  have h_ne_zero_469 : A * D ≠ 0 := (h_measurable_7.mul h_loc_21879).ne_zero
  have h_loc_8593 : derivative A * D - A * derivative D ≠ 0 := fun h0 =>
    mul_ne_zero h_loc_18780 h_ne_zero_469 (by rw [h0, mul_zero] at hW; exact hW.symm)
  have h_loc_21782 : f.natDegree + (derivative A * D - A * derivative D).natDegree =
      A.natDegree + D.natDegree := by
    have := congrArg natDegree hW
    rwa [natDegree_mul hfm.ne_zero h_loc_8593, natDegree_mul h_loc_18780 h_ne_zero_469, natDegree_C, zero_add,
      natDegree_mul h_measurable_7.ne_zero h_loc_21879.ne_zero] at this
  have h_loc_23339 : A.natDegree = D.natDegree := by
    by_contra eva_108
    have := nat_degree_wronskian A D h_measurable_7.ne_zero h_loc_21879.ne_zero eva_108
    omega
  have hAD : A ≠ D := fun h => h_loc_8593 (by rw [h]; ring)
  have hB : A - D ≠ 0 := sub_ne_zero.mpr hAD
  have h_lt_39 : (A - D).natDegree < A.natDegree :=
    natDegree_lt_natDegree hB (degree_sub_lt_left
      (by rw [degree_eq_natDegree h_measurable_7.ne_zero, degree_eq_natDegree h_loc_21879.ne_zero, h_loc_23339])
      h_measurable_7.ne_zero (by rw [h_measurable_7.leadingCoeff, h_loc_21879.leadingCoeff]))
  have h_loc_4403 : derivative A * D - A * derivative D =
      derivative (A - D) * D - (A - D) * derivative D := by rw [derivative_sub]; ring
  rw [h_loc_4403, nat_degree_wronskian (A - D) D hB h_loc_21879.ne_zero (by omega)] at h_loc_21782
  exact ⟨h_loc_23339, hAD, by omega, noe_100⟩

end Corollaries_1
