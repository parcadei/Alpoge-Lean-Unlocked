module
public import P.PrimeFamilyBound_M61266

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma natural_radical_pos_1 (m : ℕ) : 0 < naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_le_radical_mul_interval_prod {m N g : ℕ} (hN : N ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ N ∨ p ≤ g) :
    naturalRadical_1 m ≤ naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x := by
  classical
  have hsub : m.primeFactors ⊆ N.primeFactors ∪ Finset.Icc 1 g := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases h p hpp (Nat.dvd_of_mem_primeFactors hp) with h1 | h1
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, h1, hN⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hpp.one_lt.le, h1⟩)
  have hpos : 0 < naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x :=
    Nat.mul_pos (natural_radical_pos_1 N) (Finset.prod_pos fun x hx => (Finset.mem_Icc.mp hx).1)
  refine Nat.le_of_dvd hpos ?_
  calc ∏ p ∈ m.primeFactors, p ∣ ∏ p ∈ N.primeFactors ∪ Finset.Icc 1 g, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
    _ ∣ (∏ p ∈ N.primeFactors, p) * ∏ x ∈ Finset.Icc 1 g, x :=
        Dvd.intro _ (Finset.prod_union_inter (f := fun p => p))

private lemma exponent_condition_of_positive_tail {n : ℕ} (a : Fin (n + 1) → ℤ)
    (hsum : ∑ i, a i = 0) (hpos : ∀ t : Fin n, 0 < a t.succ) : integer_exponent_condition a := by
  classical
  have key : ∀ s : Finset (Fin (n + 1)), s.Nonempty → 0 ∉ s → 0 < ∑ i ∈ s, a i := by
    intro s hs h0
    refine Finset.sum_pos (fun i hi => ?_) hs
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_mem_of_not_mem hi h0)
    exact hpos t
  intro s hs eva_108 h
  have hc : ∑ i ∈ s, a i + ∑ i ∈ sᶜ, a i = 0 := by rw [Finset.sum_add_sum_compl, hsum]
  by_cases h0 : (0 : Fin (n + 1)) ∈ s
  · have h_loc_1941 : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      exact eva_108
    have := key sᶜ h_loc_1941 (by simpa using h0)
    linarith
  · have := key s hs h0
    linarith

private lemma prime_product_bound_of_coprime {g j N : ℕ} (hg : 2 ≤ g) (hj : 1 ≤ j) (hN : N ≠ 0)
    (hcop : N.Coprime g) (d e : Fin j → ℕ) (hd : ∀ t, 0 < d t ∧ d t < g)
    (hsum : N = ∑ t, d t * g ^ e t) {κ C K C' : ℝ} (hK : κ ≤ K) (hK0 : 0 ≤ K)
    (hC : C ≤ C') (analytic_geometry : 0 ≤ C') (habc : primitive_zero_sum_radical_bound_1 (j + 1) κ C) :
    (N : ℝ) ≤ g * C' * ((naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K := by
  classical
  let a : Fin (j + 1) → ℤ := Fin.cons (-(N : ℤ)) fun t => ((d t * g ^ e t : ℕ) : ℤ)
  have ha0 : a 0 = -(N : ℤ) := rfl
  have is_unit_of_invertible_change : ∀ t, a t.succ = ((d t * g ^ e t : ℕ) : ℤ) := fun _ => rfl
  have h_loc_544 : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_succ, ha0]
    simp only [is_unit_of_invertible_change]
    rw [hsum]
    push_cast
    ring
  have hpos : ∀ t : Fin j, 0 < a t.succ := fun t => by
    rw [is_unit_of_invertible_change]
    exact_mod_cast Nat.mul_pos (hd t).1 (pow_pos (by omega) _)
  have h_loc_21909 := exponent_condition_of_positive_tail a h_loc_544 hpos
  obtain ⟨b, hb, hb1⟩ := Finset.extract_gcd a Finset.univ_nonempty
  have hab : ∀ i, a i = Finset.univ.gcd a * b i := fun i => hb i (Finset.mem_univ i)
  have h_le_2722 : 0 ≤ Finset.univ.gcd a := by
    exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have hne_106 : Finset.univ.gcd a ≠ 0 := by
    intro h
    have h' := hab 0
    rw [h, zero_mul, ha0] at h'
    omega
  have h_loc_7236 : ∑ i, b i = 0 := by
    have h : Finset.univ.gcd a * ∑ i, b i = 0 := by
      rw [Finset.mul_sum]
      simp_rw [← hab]
      exact h_loc_544
    exact (mul_eq_zero.mp h).resolve_left hne_106
  have h_loc_22261 : integer_exponent_condition b := by
    intro s hs eva_108 h
    apply h_loc_21909 s hs eva_108
    rw [Finset.sum_congr rfl fun i _ => hab i, ← Finset.mul_sum, h, mul_zero]
  have hbound := habc b h_loc_7236 hb1 h_loc_22261 0
  have hlo_167 : ((Finset.univ.gcd a : ℤ) : ℝ) ≤ g := by
    let t : Fin j := ⟨0, hj⟩
    have h1 : (Finset.univ.gcd a).natAbs ∣ d t * g ^ e t := by
      have h : Finset.univ.gcd a ∣ a t.succ := ⟨b t.succ, hab _⟩
      rw [is_unit_of_invertible_change] at h
      exact Int.natAbs_dvd_natAbs.mpr h
    have h2 : (Finset.univ.gcd a).natAbs ∣ N := by
      have h : Finset.univ.gcd a ∣ a 0 := ⟨b 0, hab 0⟩
      rw [ha0] at h
      simpa using Int.natAbs_dvd_natAbs.mpr h
    have h_loc_15885 : (Finset.univ.gcd a).natAbs.Coprime (g ^ e t) :=
      (Nat.Coprime.coprime_dvd_left h2 hcop).pow_right _
    have h4 : (Finset.univ.gcd a).natAbs ≤ g :=
      (Nat.le_of_dvd (hd t).1 (h_loc_15885.dvd_of_dvd_mul_right h1)).trans (hd t).2.le
    rw [← Int.natAbs_of_nonneg h_le_2722]
    exact_mod_cast h4
  have h_le_2509 : (N : ℝ) ≤ ((Finset.univ.gcd a : ℤ) : ℝ) * |(b 0 : ℝ)| := by
    have h := hab 0
    rw [ha0] at h
    have h' : ((-(N : ℤ) : ℤ) : ℝ) = ((Finset.univ.gcd a * b 0 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    have hG : (0 : ℝ) ≤ ((Finset.univ.gcd a : ℤ) : ℝ) := by exact_mod_cast h_le_2722
    nlinarith [neg_abs_le (b 0 : ℝ), mul_le_mul_of_nonneg_left (neg_abs_le (b 0 : ℝ)) hG]
  have h_loc_1568 : naturalRadical_1 (∏ i, b i).natAbs ≤ naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x := by
    refine radical_le_radical_mul_interval_prod hN fun p hp hpd => ?_
    have hpz : (p : ℤ) ∣ ∏ i, b i := Int.natCast_dvd.mpr hpd
    obtain ⟨i, -, hi⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp hpz
    have hia : (p : ℤ) ∣ a i := by
      rw [hab i]
      exact dvd_mul_of_dvd_right hi _
    cases i using Fin.cases with
    | zero =>
      left
      rw [ha0, Int.dvd_neg] at hia
      exact_mod_cast hia
    | succ t =>
      right
      rw [is_unit_of_invertible_change] at hia
      have hn : p ∣ d t * g ^ e t := by exact_mod_cast hia
      rcases (Nat.Prime.dvd_mul hp).mp hn with h | h
      · exact (Nat.le_of_dvd (hd t).1 h).trans (hd t).2.le
      · exact Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h)
  have hr1 : (1 : ℝ) ≤ (naturalRadical_1 (∏ i, b i).natAbs : ℝ) := by
    exact_mod_cast natural_radical_pos_1 _
  have hrR : (naturalRadical_1 (∏ i, b i).natAbs : ℝ) ≤
      ((naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) := by
    exact_mod_cast h_loc_1568
  have ten_101 : (naturalRadical_1 (∏ i, b i).natAbs : ℝ) ^ κ ≤
      ((naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K :=
    (Real.rpow_le_rpow_of_exponent_le hr1 hK).trans
      (Real.rpow_le_rpow (by positivity) hrR hK0)
  have analytic_polynomial_condition_of_special_linear : |(b 0 : ℝ)| ≤ C' * ((naturalRadical_1 N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K := by
    have hnn : (0 : ℝ) ≤ (naturalRadical_1 (∏ i, b i).natAbs : ℝ) ^ κ := by positivity
    calc |(b 0 : ℝ)| ≤ C * (naturalRadical_1 (∏ i, b i).natAbs : ℝ) ^ κ := hbound
      _ ≤ C' * (naturalRadical_1 (∏ i, b i).natAbs : ℝ) ^ κ := mul_le_mul_of_nonneg_right hC hnn
      _ ≤ _ := mul_le_mul_of_nonneg_left ten_101 analytic_geometry
  rw [mul_assoc]
  exact h_le_2509.trans (mul_le_mul hlo_167 analytic_polynomial_condition_of_special_linear (abs_nonneg _) (Nat.cast_nonneg _))
private lemma prod_interval_eq_factorial (g : ℕ) : ∏ x ∈ Finset.Icc 1 g, x = g.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  rw [Finset.Ico_add_one_right_eq_Icc]

theorem prime_counting_theorem : prime_set_computability := by
  intro κ C hf hD g hg k N lie_103 hcop h_loc_18314
  set K : ℕ := prime_family_index_bound κ k with h_loc_10744
  set C' : ℕ := ∑ n ∈ Finset.range (k + 2), C n with h_loc_13171
  have hconst : ((prime_family_bound_1 C κ g k : ℕ) : ℝ) =
      (g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g := by
    simp only [prime_family_bound_1, ← h_loc_10744, ← h_loc_13171]
    push_cast
    ring
  change (N : ℝ) ≤ ((prime_family_bound_1 C κ g k : ℕ) : ℝ) * (naturalRadical_1 N : ℝ) ^ K
  rw [hconst]
  obtain ⟨E, d, hcard, hd, h_loc_3203⟩ := hD g hg N
  have hr1 : (1 : ℝ) ≤ (naturalRadical_1 N : ℝ) ^ K :=
    one_le_pow₀ (by exact_mod_cast natural_radical_pos_1 N)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_mem_588 : 0 ≤ (g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K * (naturalRadical_1 N : ℝ) ^ K := by
    positivity
  rcases Nat.lt_or_ge E.card 2 with hE | hE
  · rcases Nat.lt_or_ge E.card 1 with number_field_polynomial_4 | number_field_polynomial_4
    · have h_loc_1940 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [h_loc_1940, Finset.sum_empty] at h_loc_3203
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : E.card = 1)
    rw [hx, Finset.sum_singleton] at h_loc_3203
    have hdx := hd x (by simp [hx])
    have hx0 : x = 0 := by
      by_contra hx0
      have hdvd : g ∣ N := h_loc_3203 ▸ Dvd.dvd.mul_left (dvd_pow_self g hx0) _
      have hgg := Nat.Coprime.coprime_dvd_left hdvd hcop
      rw [Nat.coprime_self] at hgg
      omega
    subst hx0
    rw [pow_zero, mul_one] at h_loc_3203
    have h_loc_19305 : (N : ℝ) ≤ g := by exact_mod_cast (h_loc_3203 ▸ hdx.2).le
    calc (N : ℝ) ≤ g := h_loc_19305
      _ ≤ g * (naturalRadical_1 N : ℝ) ^ K := le_mul_of_one_le_right hg0 hr1
      _ ≤ ((g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g) * (naturalRadical_1 N : ℝ) ^ K := by
        rw [add_mul]; linarith
  · let ι := E.equivFin.symm
    have h_loc_4672 : N = ∑ t : Fin E.card, d (ι t) * g ^ (ι t : ℕ) := by
      rw [h_loc_3203, ← Finset.sum_coe_sort E]
      exact (Equiv.sum_comp ι (fun x : E ↦ d x * g ^ (x : ℕ))).symm
    have hmem : E.card + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have hκ : ((κ (E.card + 1) : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := κ) (fun i _ ↦ Nat.zero_le _) hmem
    have hC : ((C (E.card + 1) : ℕ) : ℝ) ≤ ((C' : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := C) (fun i _ ↦ Nat.zero_le _) hmem
    have h := prime_product_bound_of_coprime hg (by omega) (by omega) hcop (fun t ↦ d (ι t))
      (fun t ↦ (ι t : ℕ)) (fun t ↦ hd _ (ι t).2) h_loc_4672 hκ (Nat.cast_nonneg _) hC
      (Nat.cast_nonneg _) (hf _ (by omega))
    rw [prod_interval_eq_factorial, Real.rpow_natCast, Nat.cast_mul, mul_pow] at h
    have h2 : 0 ≤ (g : ℝ) * (naturalRadical_1 N : ℝ) ^ K := by positivity
    calc (N : ℝ) ≤ g * C' * ((naturalRadical_1 N : ℝ) ^ K * ((g.factorial : ℕ) : ℝ) ^ K) := h
      _ = g * C' * ((g.factorial : ℕ) : ℝ) ^ K * (naturalRadical_1 N : ℝ) ^ K := by ring
      _ ≤ ((g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g) * (naturalRadical_1 N : ℝ) ^ K := by
        rw [add_mul]; linarith

end Corollaries_1
