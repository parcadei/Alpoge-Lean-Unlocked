import Mathlib
import R.IterateIdealSucc_M70167

namespace SchemeGeometry_7

def ideal_degree_bound (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem ideal_degree_bound_eq_sum (m : ℕ) (c : ℕ → ℕ) :
    ideal_degree_bound m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem ideal_degree_bound_add (m : ℕ) (c d : ℕ → ℕ) :
    ideal_degree_bound m (fun j => c j + d j) = ideal_degree_bound m c + ideal_degree_bound m d := by
  simp [ideal_degree_bound, Nat.mul_add, Finset.sum_add_distrib]

theorem ideal_degree_bound_add_1 (m : ℕ) (c d : ℕ → ℕ) :
    ideal_degree_bound m (c + d) = ideal_degree_bound m c + ideal_degree_bound m d :=
  ideal_degree_bound_add m c d

theorem ideal_degree_bound_mul (m n : ℕ) (c : ℕ → ℕ) :
    ideal_degree_bound m (fun j => n * c j) = n * ideal_degree_bound m c := by
  simp [ideal_degree_bound, Finset.mul_sum, Nat.mul_left_comm]

theorem ideal_degree_bound_nsmul (m n : ℕ) (c : ℕ → ℕ) :
    ideal_degree_bound m (n • c) = n * ideal_degree_bound m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, ideal_degree_bound_mul]

theorem ideal_degree_single (m i : ℕ) (hi : i ∈ Finset.range m) :
    ideal_degree_bound m (Pi.single i 1) = m - i := by
  rw [ideal_degree_bound_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem list_range_prod_eq_finset_prod_1 {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section h_arg_14639

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def weighted_ideal (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, iterate_ideal_operation k j J ^ c j

theorem weighted_ideal_eq_prod (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    weighted_ideal k J m c = ∏ j ∈ Finset.range m, iterate_ideal_operation k j J ^ c j := rfl

theorem weighted_ideal_zero (J : Ideal S) (m : ℕ) :
    weighted_ideal k J m (fun _ => 0) = ⊤ := by
  simp [weighted_ideal_eq_prod, Ideal.one_eq_top]

theorem weighted_ideal_mul (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    weighted_ideal k J m c * weighted_ideal k J m d = weighted_ideal k J m (fun j => c j + d j) := by
  rw [weighted_ideal_eq_prod, weighted_ideal_eq_prod, weighted_ideal_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem weighted_ideal_mul_1 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    weighted_ideal k J m c * weighted_ideal k J m d = weighted_ideal k J m (c + d) :=
  weighted_ideal_mul k J m c d

private theorem prod_iterated_ideal_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, iterate_ideal_operation k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, iterate_ideal_operation k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem weighted_ideal_pow_mul (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    weighted_ideal k J m c ^ n = weighted_ideal k J m (fun j => n * c j) := by
  rw [weighted_ideal_eq_prod, weighted_ideal_eq_prod]
  exact prod_iterated_ideal_pow k J m n c

theorem weighted_ideal_pow_smul (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    weighted_ideal k J m c ^ n = weighted_ideal k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, weighted_ideal_pow_mul]

theorem weighted_ideal_single (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    weighted_ideal k J m (Pi.single i 1) = iterate_ideal_operation k i J := by
  rw [weighted_ideal_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def gap_basis_ideal (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ ideal_degree_bound m c, weighted_ideal k J m c

theorem gap_basis_ideal_eq_sup (J : Ideal S) (m s : ℕ) :
    gap_basis_ideal k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ ideal_degree_bound m c, weighted_ideal k J m c := rfl

theorem weighted_ideal_below_gap_ideal (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ideal_degree_bound m c) : weighted_ideal k J m c ≤ gap_basis_ideal k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem gap_ideal_le_iff (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    gap_basis_ideal k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ ideal_degree_bound m c → weighted_ideal k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (weighted_ideal_below_gap_ideal k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem gap_basis_ideal_zero (J : Ideal S) (m : ℕ) : gap_basis_ideal k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← weighted_ideal_zero k J m]
  exact weighted_ideal_below_gap_ideal k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem gap_basis_ideal_antitone (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    gap_basis_ideal k J m t ≤ gap_basis_ideal k J m s := by
  rw [gap_ideal_le_iff]
  intro c hc
  exact weighted_ideal_below_gap_ideal k J m s c (le_trans h hc)

theorem gap_basis_mul_le (J : Ideal S) (m s t : ℕ) :
    gap_basis_ideal k J m s * gap_basis_ideal k J m t ≤ gap_basis_ideal k J m (s + t) := by
  rw [gap_basis_ideal_eq_sup, gap_basis_ideal_eq_sup, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [weighted_ideal_mul]
  refine weighted_ideal_below_gap_ideal k J m _ _ ?_
  rw [ideal_degree_bound_add]
  exact Nat.add_le_add hc hd

private theorem mul_sup_le_of_mul_le {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem relative_ideal_transform_one {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : relative_ideal_transform_1 A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact relative_ideal_transform_top A

private theorem ideal_degree_bound_increment (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (eva_108 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    ideal_degree_bound m c = ideal_degree_bound m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_loc_22307 : ideal_degree_bound m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [ideal_degree_bound_eq_sum]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have h_loc_20625 : ideal_degree_bound m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [ideal_degree_bound_eq_sum]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [eva_108 j (Finset.ne_of_mem_erase hj)]
  rw [h_loc_22307, h_loc_20625, h3, ← hdi]
  ring

private theorem weighted_ideal_increment {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (eva_108 : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    weighted_ideal A J m d = iterate_ideal_operation A i J * weighted_ideal A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_loc_20625 : weighted_ideal A J m d
      = iterate_ideal_operation A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, iterate_ideal_operation A j J ^ d j := by
    rw [weighted_ideal_eq_prod]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => iterate_ideal_operation A j J ^ d j) hmem).symm
  have h_loc_22307 : weighted_ideal A J m c
      = iterate_ideal_operation A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, iterate_ideal_operation A j J ^ c j := by
    rw [weighted_ideal_eq_prod]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => iterate_ideal_operation A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, iterate_ideal_operation A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, iterate_ideal_operation A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [eva_108 j (Finset.ne_of_mem_erase hj)]
  rw [h_loc_20625, h_loc_22307, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem next_iterate_mul_weighted_le_gap {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (eva_108 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ ideal_degree_bound m c) :
    iterate_ideal_operation A (i + 1) J * weighted_ideal A J m d ≤ gap_basis_ideal A J m s := by
  have hw : ideal_degree_bound m c = ideal_degree_bound m d + (m - i) :=
    ideal_degree_bound_increment m i hi c d eva_108 hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | has_independent_restrictions
  · have hmono : weighted_ideal A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = iterate_ideal_operation A (i + 1) J * weighted_ideal A J m d :=
      weighted_ideal_increment J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : ideal_degree_bound m (fun j => if j = i + 1 then d j + 1 else d j)
        = ideal_degree_bound m d + (m - (i + 1)) :=
      ideal_degree_bound_increment m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (weighted_ideal_below_gap_ideal A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : iterate_ideal_operation A (i + 1) J * weighted_ideal A J m d ≤ weighted_ideal A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (weighted_ideal_below_gap_ideal A J m s d ?_)
    omega

private theorem transform_prod_le_of_factor_bounds {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (iterate_ideal_operation A (i + 1) J *
          ∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ d j) ≤ T) →
      B * relative_ideal_transform_1 A (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, relative_ideal_transform_one, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (relative_transform_mul_le A _ _)) ?_
      refine mul_sup_le_of_mul_le B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, relative_ideal_transform_one, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have tangent_size_one_of_height_axioms : (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have rat_norm_inv_two_le_one : iterate_ideal_operation A n J ^ (if n = n then e else c n)
              = iterate_ideal_operation A n J ^ e := by simp
          have height_bound_prod : (∏ j ∈ Finset.range (n + 1),
                iterate_ideal_operation A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j) *
                iterate_ideal_operation A n J ^ e := by
            rw [Finset.prod_range_succ, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one]
          have hd : B * (iterate_ideal_operation A (n + 1) J *
              ((∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j) *
                iterate_ideal_operation A n J ^ e)) ≤ T := by
            rw [← height_bound_prod]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have exists_square_parameter_configuration : relative_ideal_transform_1 A (iterate_ideal_operation A n J ^ c n)
              ≤ iterate_ideal_operation A n J ^ e * iterate_ideal_operation A (n + 1) J := by
            rw [he, iterate_ideal_succ]
            exact relative_transform_pow_succ_le_1 A (iterate_ideal_operation A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl exists_square_parameter_configuration)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (iterate_ideal_operation A n J ^ c n *
            relative_ideal_transform_1 A (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j))
            = (B * iterate_ideal_operation A n J ^ c n) *
              relative_ideal_transform_1 A (∏ j ∈ Finset.range n, iterate_ideal_operation A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * iterate_ideal_operation A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d eva_108 hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d eva_108 hdi
          rw [Finset.prod_range_succ, eva_108 n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem transform_gap_succ_le (J : Ideal S) (m s : ℕ) :
    relative_ideal_transform_1 k (gap_basis_ideal k J m (s + 1)) ≤ gap_basis_ideal k J m s := by
  rw [gap_basis_ideal_eq_sup k J m (s + 1)]
  refine (relative_transform_sup_le k _).trans (iSup_le ?_)
  intro c
  refine (relative_transform_sup_le k _).trans (iSup_le ?_)
  intro hc
  rw [weighted_ideal_eq_prod]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine transform_prod_le_of_factor_bounds J (gap_basis_ideal k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact weighted_ideal_below_gap_ideal k J m s c (by omega)
  · intro i hi d eva_108 hdi
    rw [one_mul]
    exact next_iterate_mul_weighted_le_gap J m s i hi c d eva_108 hdi hc

theorem iterate_gap_basis_le (J : Ideal S) (m s j : ℕ) :
    iterate_ideal_operation k j (gap_basis_ideal k J m s) ≤ gap_basis_ideal k J m (s - j) := by
  induction j with
  | zero =>
      simp only [iterate_ideal_zero, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [iterate_ideal_succ]
      refine le_trans (relative_ideal_transform_monotone k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, gap_basis_ideal_zero]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact transform_gap_succ_le k J m t

theorem gap_mul_transform_le_gap (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    iterate_ideal_operation k (s - 1) (gap_basis_ideal k J m s) * relative_ideal_transform_1 k (gap_basis_ideal k J m s) ≤
      gap_basis_ideal k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : iterate_ideal_operation k (s - 1) (gap_basis_ideal k J m s) ≤ gap_basis_ideal k J m 1 := by
    have h := iterate_gap_basis_le k J m s (s - 1)
    rwa [hss] at h
  have h2 : relative_ideal_transform_1 k (gap_basis_ideal k J m s) ≤ gap_basis_ideal k J m (s - 1) := by
    have h := iterate_gap_basis_le k J m s 1
    rwa [iterate_ideal_one] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := gap_basis_mul_le k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem exists_nonzero_weight_of_positive_degree {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ ideal_degree_bound m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : ideal_degree_bound m c = 0 := by
    rw [ideal_degree_bound_eq_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem gap_one_le_iterate (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    gap_basis_ideal k J m 1 ≤ iterate_ideal_operation k (m - 1) J := by
  rw [gap_ideal_le_iff]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := exists_nonzero_weight_of_positive_degree hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (iterate_ideal_mono k hjm J)
  have hsplit : iterate_ideal_operation k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, iterate_ideal_operation k x J ^ c x =
      ∏ x ∈ Finset.range m, iterate_ideal_operation k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => iterate_ideal_operation k x J ^ c x) hj
  rw [weighted_ideal_eq_prod, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem mul_gap_le_iff_weighted (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * gap_basis_ideal k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ ideal_degree_bound m c → I * weighted_ideal k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (weighted_ideal_below_gap_ideal k J m s c hc)) h
  · intro h
    rw [gap_basis_ideal_eq_sup, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem span_pow_mul_weighted_le_gap (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iterate_ideal_operation k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * weighted_ideal k J m c ≤ gap_basis_ideal k J m (ideal_degree_bound m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hlo_136 : Ideal.span {x ^ n} ≤ weighted_ideal k J m (n • Pi.single (m - 1) 1) := by
    rw [← weighted_ideal_pow_smul, weighted_ideal_single k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono hlo_136 le_rfl) ?_
  rw [weighted_ideal_mul_1]
  refine weighted_ideal_below_gap_ideal k J m _ _ ?_
  rw [ideal_degree_bound_add_1, ideal_degree_bound_nsmul, ideal_degree_single m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem span_pow_mul_gap_le_gap (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iterate_ideal_operation k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * gap_basis_ideal k J m t ≤ gap_basis_ideal k J m (t + n) := by
  rw [mul_gap_le_iff_weighted]
  intro c hc
  refine le_trans (span_pow_mul_weighted_le_gap k J m hm hx n c) ?_
  exact gap_basis_ideal_antitone k J m (Nat.add_le_add_right hc n)

private theorem iterate_le_gap (J : Ideal S) (m i : ℕ) :
    iterate_ideal_operation k i J ≤ gap_basis_ideal k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := weighted_ideal_below_gap_ideal k J m (m - i) (Pi.single i 1)
      (ideal_degree_single m i hi).ge
    rwa [weighted_ideal_single k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, gap_basis_ideal_zero]
    exact le_top

private theorem transform_weighted_ideal_le_gap (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (house_zero_2 : ∀ j ∈ Finset.range m, c j = 0) :
    relative_ideal_transform_1 k (weighted_ideal k J m c) ≤ gap_basis_ideal k J m (ideal_degree_bound m c - 1) := by
  have hw : ideal_degree_bound m c = 0 := by
    rw [ideal_degree_bound_eq_sum]
    exact Finset.sum_eq_zero fun j hj => by simp [house_zero_2 j hj]
  have hei_103 : ideal_degree_bound m c - 1 = 0 := by omega
  rw [hei_103, gap_basis_ideal_zero]
  exact le_top

private theorem weighted_ideal_factor_succ (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    weighted_ideal k J m c
      = iterate_ideal_operation k i J * weighted_ideal k J m (fun j => if j = i then n else c j) := by
  have h_loc_11502 : iterate_ideal_operation k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, iterate_ideal_operation k x J ^ c x
      = ∏ x ∈ Finset.range m, iterate_ideal_operation k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => iterate_ideal_operation k x J ^ c x) hi
  have h_loc_1516 : iterate_ideal_operation k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, iterate_ideal_operation k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, iterate_ideal_operation k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => iterate_ideal_operation k x J ^ (if x = i then n else c x)) hi
  have h_loc_24305 : ∏ x ∈ (Finset.range m).erase i,
        iterate_ideal_operation k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, iterate_ideal_operation k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [weighted_ideal_eq_prod, weighted_ideal_eq_prod, ← h_loc_11502, ← h_loc_1516, h_loc_24305, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem ideal_degree_bound_split_succ (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ideal_degree_bound m c = (m - i) + ideal_degree_bound m (fun j => if j = i then n else c j) := by
  have h_loc_11502 : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have h_loc_1516 : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have h_loc_24305 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [ideal_degree_bound_eq_sum, ideal_degree_bound_eq_sum, ← h_loc_11502, ← h_loc_1516, h_loc_24305, hif, hn]
  generalize m - i = a
  ring

private theorem sum_weights_split_succ (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have h_loc_11502 : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have h_loc_1516 : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have h_loc_24305 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← h_loc_11502, ← h_loc_1516, h_loc_24305, hif, hn]
  exact add_right_comm n 1 _

private theorem transform_weighted_le_gap_step (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : weighted_ideal k J m c = iterate_ideal_operation k i J * weighted_ideal k J m d)
    (hW : ideal_degree_bound m c = (m - i) + ideal_degree_bound m d)
    (hd : relative_ideal_transform_1 k (weighted_ideal k J m d) ≤ gap_basis_ideal k J m (ideal_degree_bound m d - 1)) :
    relative_ideal_transform_1 k (weighted_ideal k J m c) ≤ gap_basis_ideal k J m (ideal_degree_bound m c - 1) := by
  have has_fderiv_at_im_of_has_deriv_at : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (relative_transform_mul_le k (iterate_ideal_operation k i J) (weighted_ideal k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (iterate_le_gap k J m i) hd) ?_
    refine le_trans (gap_basis_mul_le k J m (m - i) (ideal_degree_bound m d - 1)) ?_
    exact gap_basis_ideal_antitone k J m (by omega)
  · rw [← iterate_ideal_succ k i J]
    refine le_trans (Ideal.mul_mono
      (weighted_ideal_below_gap_ideal k J m (ideal_degree_bound m d) d le_rfl)
      (iterate_le_gap k J m (i + 1))) ?_
    refine le_trans (gap_basis_mul_le k J m (ideal_degree_bound m d) (m - (i + 1))) ?_
    exact gap_basis_ideal_antitone k J m (by omega)

private theorem transform_weighted_le_gap_pred (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      relative_ideal_transform_1 k (weighted_ideal k J m c) ≤ gap_basis_ideal k J m (ideal_degree_bound m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine transform_weighted_ideal_le_gap k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases house_zero_2 : ∀ j ∈ Finset.range m, c j = 0
      · exact transform_weighted_ideal_le_gap k J m c house_zero_2
      · push Not at house_zero_2
        obtain ⟨i, hi, hci⟩ := house_zero_2
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := sum_weights_split_succ m i n c hi hn
          omega
        exact transform_weighted_le_gap_step k J m i c (fun j => if j = i then n else c j) hi
          (weighted_ideal_factor_succ k J m i n c hi hn)
          (ideal_degree_bound_split_succ m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem weighted_transform_le_gap_basis (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    relative_ideal_transform_1 k (weighted_ideal k J m c) ≤ gap_basis_ideal k J m (ideal_degree_bound m c - 1) := by
  exact transform_weighted_le_gap_pred k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem mem_ideal_of_succ_mul_mem {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have is_unit_of_matrix_base_change : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← is_unit_of_matrix_base_change, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem pow_mul_iterate_mem_gap (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ iterate_ideal_operation R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ iterate_ideal_operation R n (gap_basis_ideal R J m s)) :
    x ^ p * g ∈ gap_basis_ideal R J m ((s - n) + p) := by
  have hg' : g ∈ gap_basis_ideal R J m (s - n) := iterate_gap_basis_le R J m s n hg
  exact span_pow_mul_gap_le_gap R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem derivation_gap_bound_induction (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ iterate_ideal_operation R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ iterate_ideal_operation R n (gap_basis_ideal R J m s) →
      x ^ n * g ∈ relative_ideal_transform_1 R (gap_basis_ideal R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ gap_basis_ideal R J m ((s - n) + n) :=
        pow_mul_iterate_mem_gap R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact ideal_le_enlargement R _ (gap_basis_ideal_antitone R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ gap_basis_ideal R J m ((s - n) + (n + 1)) :=
        pow_mul_iterate_mem_gap R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ gap_basis_ideal R J m (s + 1) :=
        gap_basis_ideal_antitone R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ relative_ideal_transform_1 R (gap_basis_ideal R J m (s + 1)) :=
        derivation_mem_differential_ideal_1 R (gap_basis_ideal R J m (s + 1)) δ h3
      have h5 : δ g ∈ iterate_ideal_operation R (n + 1) (gap_basis_ideal R J m s) := by
        rw [iterate_ideal_succ]
        exact derivation_mem_differential_ideal_1 R (iterate_ideal_operation R n (gap_basis_ideal R J m s)) δ hg
      have abv_100 : x ^ (n + 1) * δ g ∈ relative_ideal_transform_1 R (gap_basis_ideal R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have exists_normalized_moment_derivative : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have ten_101 := δ.leibniz_pow x (n + 1)
        rw [hδ] at ten_101
        simpa using ten_101
      have hlo_102 : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, exists_normalized_moment_derivative]
        simp only [smul_eq_mul]
        ring
      refine mem_ideal_of_succ_mul_mem n (relative_ideal_transform_1 R (gap_basis_ideal R J m (s + 1)))
        (x ^ n * g) ?_
      rw [hlo_102]
      exact Submodule.sub_mem _ h4 abv_100

theorem gap_le_transform_succ (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iterate_ideal_operation k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    gap_basis_ideal k J m s ≤ relative_ideal_transform_1 k (gap_basis_ideal k J m (s + 1)) := by
  intro g hg
  have h := derivation_gap_bound_induction k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [iterate_ideal_zero]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem gap_le_iterate_shifted_gap (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iterate_ideal_operation k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    gap_basis_ideal k J m t ≤ iterate_ideal_operation k j (gap_basis_ideal k J m (t + j)) := by
  induction j with
  | zero =>
      have h : iterate_ideal_operation k 0 (gap_basis_ideal k J m (t + 0)) = gap_basis_ideal k J m t := by
        rw [Nat.add_zero, iterate_ideal_zero]
      exact h.ge
  | succ j ih =>
      have h1 : gap_basis_ideal k J m (t + j) ≤ relative_ideal_transform_1 k (gap_basis_ideal k J m (t + j + 1)) :=
        gap_le_transform_succ k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, iterate_ideal_add, iterate_ideal_one]
      exact le_trans ih (iterate_ideal_operation_monotone k j h1)

theorem iterate_gap_basis_eq (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iterate_ideal_operation k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    iterate_ideal_operation k (s - 1) (gap_basis_ideal k J m s) = iterate_ideal_operation k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := iterate_gap_basis_le k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (gap_one_le_iterate k J m hm)
  · have hw : (1 : ℕ) ≤ ideal_degree_bound m (Pi.single (m - 1) 1) := by
      rw [ideal_degree_single m (m - 1) hmem]
      omega
    have h1 := weighted_ideal_below_gap_ideal k J m 1 (Pi.single (m - 1) 1) hw
    rw [weighted_ideal_single k J m (m - 1) hmem] at h1
    have h2 := gap_le_iterate_shifted_gap k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end h_arg_14639

end SchemeGeometry_7
