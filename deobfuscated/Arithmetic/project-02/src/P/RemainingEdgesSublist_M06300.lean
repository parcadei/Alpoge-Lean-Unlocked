import P.ModelLiftingPrinciples_M72197
import P.ListProductAppend_M39133

open Function

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderBasis
open w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem remaining_edges_sublist (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (translation_bound_of_steps ε v l).2.Sublist l
  | _, [] => by simp [translation_bound_of_steps]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [translation_bound_of_steps, h, ↓reduceIte]
      exact (remaining_edges_sublist ε _ l).cons_cons i
    · simp only [translation_bound_of_steps, h, ↓reduceIte]
      exact (remaining_edges_sublist ε v l).cons i

private theorem extension_matrix_retraction (hN : BoundedIntegralPolynomialData) (k : List (Fin d)) (hk : CompatibleValuationFamily k) : exists_extension_matrix_data (exists_eventual_affine_exponent k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (exists_eventual_affine_exponent k)
  have hs : CompatibleValuationFamily (exists_extension_matrix_data (exists_eventual_affine_exponent k)) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data (exists_eventual_affine_exponent k)) = exists_eventual_affine_exponent k :=
    Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = exists_eventual_affine_exponent k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem exists_ordered_edge_list : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → mul_eq_map_inv_of_inv_eq k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [mul_eq_map_inv_of_inv_eq]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := exists_ordered_edge_list (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [mul_eq_map_inv_of_inv_eq, ih]
    simp only [con_101, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_eventual_affine_exponent k ∧
      exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S)) = k ∧ (k ≠ [] → set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S)) = k.length - 1) := by
  set h_loc_19327 := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : card_le_of_derivative_lower_bound S = exists_eventual_affine_exponent h_loc_19327 := rfl
  refine ⟨(translation_bound_of_steps ε w h_loc_19327).2, ?_⟩
  have h_loc_11417 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_eventual_affine_exponent (translation_bound_of_steps ε w h_loc_19327).2 := by rw [hc]; exact ((hW d V ε w).1 h_loc_19327).2
  have hlo_148 : ((translation_bound_of_steps ε w h_loc_19327).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (remaining_edges_sublist ε w h_loc_19327)
  have h_loc_10644 : CompatibleValuationFamily (translation_bound_of_steps ε w h_loc_19327).2 := hlo_148.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨h_loc_11417, by rw [h_loc_11417, extension_matrix_retraction hN _ h_loc_10644], fun eva_108 => ?_⟩
  rw [h_loc_11417, (hB (d + 2)).1 _ h_loc_10644, exists_ordered_edge_list _ hlo_148 eva_108]

theorem sum_orbit_lengths_eq (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hC : finite_norm_condition_3)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (wed_100 : Closed_1 ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)) v),
        ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε ((fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S))^[j] v) (card_le_of_derivative_lower_bound S))).length : ℤ) =
      2 * (minimalPeriod (fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)) v : ℤ) - 2 := by
  classical
  set c := card_le_of_derivative_lower_bound S with hc
  set f : V → V := fun w => paired_branch_step ε w c with hf
  have W := hW d V ε
  have ten_101 : ∀ j v, paired_branch_step ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec wed_100
  set m := Nat.find wed_100 with h_arg_5314
  have stable_subspace_of_commuting_span : ∀ j, 0 < j → j < m → exists_real_invertible_intertwiner ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min wed_100 hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : exists_real_invertible_intertwiner ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, exists_bounded_lattice_generators_1, -⟩ := pass hN hB hW ε S v
      have matrix_comparison_of_local_data : k = [] := by
        rw [← exists_bounded_lattice_generators_1, h1, show (1 : Order.DirectionalValuationData (d + 2)) = exists_eventual_affine_exponent [] from rfl, extension_matrix_retraction hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length : ℤ) = 2 * 1 - 2
      rw [exists_bounded_lattice_generators_1, matrix_comparison_of_local_data]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => stable_subspace_of_commuting_span j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : exists_real_invertible_intertwiner ε v (c ^ (n + 1)) * exists_real_invertible_intertwiner ε u c = 1 := by
        rw [hu, ← ten_101, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : exists_real_invertible_intertwiner ε v (c ^ (n + 1)) = (exists_real_invertible_intertwiner ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, exists_bounded_lattice_generators_1, hw⟩ := pass hN hB hW ε S u
      have h_ne_210 : k ≠ [] := by
        rintro rfl
        apply stable_subspace_of_commuting_span (n + 1) (by omega) (by omega)
        rw [hinv]
        show (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S))⁻¹ = 1
        rw [hk]
        simp [exists_eventual_affine_exponent]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw h_ne_210] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ j)) (card_le_of_derivative_lower_bound S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, ten_101]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S))).length : ℤ) = k.length
        rw [exists_bounded_lattice_generators_1]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← ten_101, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with h_loc_5588
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have tan_101 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have parabolic_lie_automorphism_iff_real : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with tangent_size_one_of_height_axioms | rat_norm_inv_two_le_one
  · have : q = 1 := by omega
    subst this
    rw [parabolic_lie_automorphism_iff_real] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have h_loc_20234 : (2 : ℤ) ≤ q := by exact_mod_cast rat_norm_inv_two_le_one
    have h_loc_3471 : (q : ℤ) * (2 * p - L) = 2 := by rw [parabolic_lie_automorphism_iff_real] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have h_loc_5649 : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst h_loc_5649
    set g := exists_real_invertible_intertwiner ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := stable_subspace_of_commuting_span p hp (by omega)
    have h_loc_13220 : paired_branch_step ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, ten_101]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, ten_101, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact FiniteTypeEnumeration.paired_branch_estimate hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) h_loc_13220 hg1 hgg

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderBasis
