import P.PolynomialSpecializationProperty_M84950

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.polynomial_elimination_step
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1

variable {ι : Type}

theorem coeff_iterate_pderiv_1 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem add_single_mem_support_of_iterate_pderiv {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, coeff_iterate_pderiv_1] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem total_degree_iterate_pderiv_le (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (add_single_mem_support_of_iterate_pderiv hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem vars_iterate_pderiv_subset (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, local_valuation_transfer_of_variable_family⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, add_single_mem_support_of_iterate_pderiv hd, ?_⟩
  rw [Finsupp.mem_support_iff] at local_valuation_transfer_of_variable_family ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_nat_abs_coeff_add_le (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ coefficient_height P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, coefficient_height]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem height_iterated_pderiv (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    coefficient_height ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * coefficient_height P := by
  calc coefficient_height ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coeff_iterate_pderiv_1, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (add_single_mem_support_of_iterate_pderiv hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * coefficient_height P :=
        Nat.mul_le_mul_left _ (sum_nat_abs_coeff_add_le P _ _ fun _ hm => add_single_mem_support_of_iterate_pderiv hm)

theorem exists_elimination_polynomial [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      coefficient_height Q ≤ coefficient_height P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have h_loc_15195 : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => add_single_mem_support_of_iterate_pderiv hm
  have house_zero_2 : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (h_loc_15195 m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have h_le_313 : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have h_loc_16574 : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, coeff_iterate_pderiv_1, house_zero_2 m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, parabolic_automorphism_of_scale⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have h_le_3673 : m ∈ D.support := by
      rw [mem_support_iff, hD, coeff_iterate_pderiv_1, parabolic_automorphism_of_scale]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [h_le_3673, ↓reduceIte, parabolic_automorphism_of_scale, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, local_valuation_transfer_of_variable_family⟩ := (mem_vars_iff_mem_support i).1 hi
    have h_loc_20489 := h_le_313 hd
    refine Finset.mem_erase.2 ⟨?_, vars_iterate_pderiv_subset j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, h_loc_20489, local_valuation_transfer_of_variable_family⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 local_valuation_transfer_of_variable_family (house_zero_2 d h_loc_20489)
  · refine le_trans ?_ (total_degree_iterate_pderiv_le j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (h_le_313 hd)
  · calc coefficient_height Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, h_le_313 hm]
      _ ≤ coefficient_height P := sum_nat_abs_coeff_add_le P _ _ fun m hm => h_loc_15195 m (h_le_313 hm)
  · have h := hy
    rw [h_loc_16574, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem bounded_coordinates_comp_of_vars_subset (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : coefficient_height P ≤ X ^ b) (hy : aeval y P = 0)
    (wed_100 : ∀ i ∈ P.vars, i ∈ Set.range t) :
    IntegralPolynomialModel.bounded_field_coordinates X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => wed_100 i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold coefficient_height
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem bounded_coordinates_of_relation (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      coefficient_height P ≤ X ^ b → aeval y P = 0 → IntegralPolynomialModel.bounded_field_coordinates X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, IntegralPolynomialModel.projective_point_field_condition X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (bounded_coordinates_comp_of_vars_subset X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra exists_strip_exp_power
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, exists_strip_exp_power⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases szp_100 : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (bounded_coordinates_comp_of_vars_subset X b k y t P hP hd hl hy szp_100)
    push Not at szp_100
    obtain ⟨j, h_ne_41, h_loc_6798⟩ := szp_100
    have h_loc_6184 : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases wed_100 : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, h_ne_41, h_loc_6798, ?_⟩
      have mul_vec_mem_kernel := Nat.find_spec wed_100
      have stable_subspace_of_commuting_span := fun i (hi : i < Nat.find wed_100) => Nat.find_min wed_100 hi
      have hpos : Nat.find wed_100 ≠ 0 := by
        intro h0
        rw [h0] at mul_vec_mem_kernel
        exact mul_vec_mem_kernel.2 (by simpa using hy)
      have hi : Nat.find wed_100 - 1 ≤ b := by omega
      have h_le_7290 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find wed_100 - 1] P, ⟨?_, ?_⟩, vars_iterate_pderiv_subset j P _, ?_, ?_⟩
      · exact (total_degree_iterate_pderiv_le j P _).trans (hd.trans (by nlinarith))
      · calc coefficient_height ((⇑(pderiv j))^[Nat.find wed_100 - 1] P)
            ≤ P.totalDegree ^ (Nat.find wed_100 - 1) * coefficient_height P := height_iterated_pderiv j P _
          _ ≤ (X ^ b) ^ (Nat.find wed_100 - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans h_le_7290) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := stable_subspace_of_commuting_span (Nat.find wed_100 - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact mul_vec_mem_kernel.2
    · push Not at wed_100
      obtain ⟨Q, h_ne_zero_368, h_loc_18077, h_loc_7783, hQl, h_ne_zero_775⟩ := exists_elimination_polynomial j P hP y (wed_100 _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := h_loc_18077 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have differentiable_matrix_germ : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨h_ne_41, h_loc_6798⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem differentiable_matrix_germ] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (h_loc_18077 hi)
      rcases ih Q hc' h_ne_zero_368 (h_loc_7783.trans hd)
          (hQl.trans hl) h_ne_zero_775 with h | ⟨j', hj', h_arg_7147, R, hR, h_loc_16840, hlo_118, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', h_arg_7147, R, hR, h_loc_16840.trans hQP, hlo_118, hR1⟩

theorem simple_relation_of_pderiv_ne_zero [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : polynomial_coordinate_family_condition T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : polynomial_coordinate_family_condition (T.erase j) (Function.update ρ j R) y := by
  have eva_108 : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v wed_100 ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_mem_2404 => hi (Finset.mem_erase.2 ⟨hij, h_mem_2404⟩)
  · have h_loc_9170 : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [wed_100 l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact h_loc_9170
      · exact wed_100 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (eva_108 i hi)] at h'

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.polynomial_elimination_step

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V

theorem polynomial_elimination_step_holds : polynomial_elimination_step := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases CountingFieldsBounds_1.Tow_100.polynomial_elimination_step.bounded_coordinates_of_relation X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, h_loc_6798, R, hR, h_loc_16840, hlo_118, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, h_loc_6798, R, hR,
      CountingFieldsBounds_1.Tow_100.polynomial_elimination_step.simple_relation_of_pderiv_ne_zero hE (hHT hj) (h_loc_16840.trans hHT) hlo_118 hR1⟩

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
