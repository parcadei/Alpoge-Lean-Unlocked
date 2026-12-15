import Mathlib
import R.LeIdealOrderIff_M13793
import R.IteratedDerivationMemPow_M40679
import R.SumSmulDerivationApply_M01054

namespace SchemeGeometry_7

open IsLocalRing

def multiindices_of_sum (h r : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (r + 1)).filter fun β => ∑ i, β i = r

theorem mem_multi_indices_iff_sum_eq {h r : ℕ} (β : Fin h → ℕ) :
    β ∈ multiindices_of_sum h r ↔ ∑ i, β i = r := by
  simp only [multiindices_of_sum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hβ => hβ.2
  · intro hs
    refine ⟨fun i => ?_, hs⟩
    have h1 : β i ≤ r := by
      rw [← hs]
      exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem factorial_ne_zero_residue_field {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (n : ℕ) :
    ((Nat.factorial n : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
  have hu : IsUnit ((Nat.factorial n : ℕ) : R) :=
    hunit _ (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h2 := hu.map (IsLocalRing.residue R)
  rw [map_natCast] at h2
  exact h2.ne_zero

theorem prod_factorial_ne_zero {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) {h : ℕ} (β : Fin h → ℕ) :
    (∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact factorial_ne_zero_residue_field hunit (β i)

private theorem coordinate_derivation_order_bound {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (r : ℕ) :
    ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ^ r →
      (∀ β : Fin h → ℕ, (∑ i, β i = r) → foldr_iterated_derivations D β f ∈ IsLocalRing.maximalIdeal R) →
      f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
  induction r with
  | zero =>
    intro f _ hβ
    have h0 := hβ (fun _ => 0) (by simp)
    rw [iterated_derivation_zero] at h0
    simpa using h0
  | succ r ih =>
    intro f hf hβ
    have key : ∀ i, D i f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
      intro i
      refine ih (D i f) ?_ ?_
      · have h1 := iterated_derivation_mem_pow D (IsLocalRing.maximalIdeal R) (r + 1) hf
          (index_exponent i)
        rw [iterated_derivation_single_1, sum_single_multiindex] at h1
        simpa using h1
      · intro β hβ'
        have hsum : ∑ j, (β + index_exponent i) j = r + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hβ', sum_single_multiindex]
        have h2 := hβ (β + index_exponent i) hsum
        rwa [iterated_derivation_add_unit D h_loc_1639 β i f] at h2
    have hfx : f ∈ Ideal.span (Set.range x) ^ (r + 1) := by rw [hx]; exact hf
    have hdx : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
      intro i; rw [hx]; exact key i
    have hres := coordinate_derivation_unit_bound k x D hD (hunit (r + 1) (by omega)) hfx hdx
    rw [hx] at hres
    exact hres

theorem maximal_ideal_coordinate_derivations {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    (r : ℕ) {f : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r) :
    f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) ↔
      ∀ β ∈ multiindices_of_sum h r, foldr_iterated_derivations D β f ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro pairing_sub_left β hβ
    have hβ' : ∑ i, β i = r := (mem_multi_indices_iff_sum_eq β).mp hβ
    have hm := iterated_derivation_mem_pow D (IsLocalRing.maximalIdeal R) (r + 1) pairing_sub_left β
    rw [hβ'] at hm
    have hr1 : r + 1 - r = 1 := by omega
    rw [hr1, pow_one] at hm
    exact hm
  · intro szp_100
    exact coordinate_derivation_order_bound x D hx hD h_loc_1639 hunit r f hf
      (fun β hb => szp_100 β ((mem_multi_indices_iff_sum_eq β).mpr hb))

noncomputable def symbol {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
    {h : ℕ} (D : Fin h → Derivation k R R) (r : ℕ) (f : R) :
    MvPolynomial (Fin h) (IsLocalRing.ResidueField R) :=
  ∑ β ∈ multiindices_of_sum h r,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
      ((∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R))⁻¹ *
        IsLocalRing.residue R (foldr_iterated_derivations D β f))

theorem element_order_eq_of_mem_not_mem {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} {f : R}
    (h1 : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (h2 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1)) :
    ideal_order f = (r : ℕ∞) := by
  have h3 : (r : ℕ∞) ≤ ideal_order f := (le_order_iff_mem_maximal_ideal_pow f r).mpr h1
  have h4 : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ ideal_order f) := fun hc =>
    h2 ((le_order_iff_mem_maximal_ideal_pow f (r + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : r ≤ m := by exact_mod_cast h3
  have hlt : m < r + 1 := by exact_mod_cast h4
  have h_loc_1208 : m = r := by omega
  exact_mod_cast h_loc_1208

private theorem ideal_order_eq_of_le_not_le {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {I : Ideal R} (h1 : I ≤ IsLocalRing.maximalIdeal R ^ n)
    (h2 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)) : ideal_order_1 I = (n : ℕ∞) := by
  have h3 : (n : ℕ∞) ≤ ideal_order_1 I := (le_ideal_order_iff I n).mpr h1
  have h4 : ¬ (((n + 1 : ℕ) : ℕ∞) ≤ ideal_order_1 I) := fun hc =>
    h2 ((le_ideal_order_iff I (n + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : n ≤ m := by exact_mod_cast h3
  have hlt : m < n + 1 := by exact_mod_cast h4
  have h_loc_1208 : m = n := by omega
  exact_mod_cast h_loc_1208

private theorem order_ne_top_of_ne_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) : ideal_order f ≠ ⊤ := by
  intro hfo
  refine hf ?_
  have h1 : ∀ n : ℕ, Ideal.span ({f} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n := by
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine (le_order_iff_mem_maximal_ideal_pow f n).mp ?_
    rw [hfo]
    exact le_top
  have h2 : Ideal.span ({f} : Set R) = ⊥ :=
    (ideal_order_top_iff _).mp ((ideal_order_eq_top_iff _).mpr h1)
  have h3 : f ∈ Ideal.span ({f} : Set R) := Ideal.subset_span rfl
  rw [h2, Ideal.mem_bot] at h3
  exact h3

private def multiindex_weight (N : ℕ) {h : ℕ} (β : Fin h → ℕ) : ℕ := ∑ i, β i * N ^ (i : ℕ)

private theorem multiindex_weight_add (N : ℕ) {h : ℕ} (β γ : Fin h → ℕ) :
    multiindex_weight N (fun i => β i + γ i) = multiindex_weight N β + multiindex_weight N γ := by
  simp only [multiindex_weight, add_mul]
  rw [Finset.sum_add_distrib]

private theorem multiindex_weight_succ (N : ℕ) {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    multiindex_weight N δ = δ 0 + (multiindex_weight N fun i : Fin n => δ i.succ) * N := by
  simp only [multiindex_weight]
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

private theorem multiindex_weight_injective_on_digits (N : ℕ) (hN : 0 < N) : ∀ (h : ℕ) (β γ : Fin h → ℕ),
    (∀ i, β i < N) → (∀ i, γ i < N) → multiindex_weight N β = multiindex_weight N γ → β = γ := by
  intro h
  induction h with
  | zero =>
    intro β γ _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro β γ hβ hγ hsum
    rw [multiindex_weight_succ N β, multiindex_weight_succ N γ] at hsum
    have h0 : β 0 = γ 0 := by
      have orbit_height : (β 0 + (multiindex_weight N fun i : Fin n => β i.succ) * N) % N
          = (γ 0 + (multiindex_weight N fun i : Fin n => γ i.succ) * N) % N := by rw [hsum]
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hγ 0)] at orbit_height
    rw [h0] at hsum
    have h1 : (multiindex_weight N fun i : Fin n => β i.succ) = multiindex_weight N fun i : Fin n => γ i.succ :=
      Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hsum)
    have h2 := ih _ _ (fun i => hβ i.succ) (fun i => hγ i.succ) h1
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      exact congrFun h2 j

private theorem exists_min_weight_multiindex {h : ℕ} (P : (Fin h → ℕ) → Prop) (r N : ℕ)
    (hex : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧ P β) :
    ∃ β₀ : Fin h → ℕ, (∑ i, β₀ i = r) ∧ P β₀ ∧
      ∀ β : Fin h → ℕ, (∑ i, β i = r) → P β → multiindex_weight N β₀ ≤ multiindex_weight N β := by
  classical
  obtain ⟨β₁, hβ₁, hP₁⟩ := hex
  obtain ⟨β₀, hmem, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image
    ((multiindices_of_sum h r).filter P) (multiindex_weight N)
    ⟨β₁, Finset.mem_filter.mpr ⟨(mem_multi_indices_iff_sum_eq β₁).mpr hβ₁, hP₁⟩⟩
  rw [Finset.mem_filter, mem_multi_indices_iff_sum_eq] at hmem
  exact ⟨β₀, hmem.1, hmem.2, fun β hβ h_le_4358 =>
    stable_subspace_of_commuting_span β (Finset.mem_filter.mpr ⟨(mem_multi_indices_iff_sum_eq β).mpr hβ, h_le_4358⟩)⟩

private theorem sum_not_mem_of_unique_exception {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) (F : ι → R) (a : ι) (ha : a ∈ t) (hFa : F a ∉ I)
    (h_mem_588 : ∀ b ∈ t, b ≠ a → F b ∈ I) : (∑ b ∈ t, F b) ∉ I := by
  intro hsum
  refine hFa ?_
  have h1 : (∑ b ∈ t.erase a, F b) ∈ I :=
    Ideal.sum_mem _ fun b hb => h_mem_588 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : F a + ∑ b ∈ t.erase a, F b = ∑ b ∈ t, F b := Finset.add_sum_erase t F ha
  have h3 := sub_mem hsum h1
  rw [← h2, add_sub_cancel_right] at h3
  exact h3

private theorem coordinate_derivations_on_parameters {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {r s : ℕ} {f g : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (exists_bounded_lattice_generators_1 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1))
    (hg : g ∈ IsLocalRing.maximalIdeal R ^ s)
    (hng : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) :
    f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) := by
  have h_exists_17 : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧
      foldr_iterated_derivations D β f ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine exists_bounded_lattice_generators_1 ((maximal_ideal_coordinate_derivations x D hx hD h_loc_1639 hunit r hf).mpr ?_)
    intro β hβ
    exact hcon β ((mem_multi_indices_iff_sum_eq β).mp hβ)
  have h_exists_147 : ∃ γ : Fin h → ℕ, (∑ i, γ i = s) ∧
      foldr_iterated_derivations D γ g ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine hng ((maximal_ideal_coordinate_derivations x D hx hD h_loc_1639 hunit s hg).mpr ?_)
    intro γ hγ
    exact hcon γ ((mem_multi_indices_iff_sum_eq γ).mp hγ)
  obtain ⟨β₀, h_arg_4765, h_arg_10813, h_arg_6398⟩ := exists_min_weight_multiindex
    (fun β => foldr_iterated_derivations D β f ∉ IsLocalRing.maximalIdeal R) r (r + s + 1) h_exists_17
  obtain ⟨γ₀, h_arg_7958, h_arg_14580, h_arg_9624⟩ := exists_min_weight_multiindex
    (fun γ => foldr_iterated_derivations D γ g ∉ IsLocalRing.maximalIdeal R) s (r + s + 1) h_exists_147
  obtain ⟨α, hα⟩ : ∃ α : Fin h → ℕ, ∀ i, α i = β₀ i + γ₀ i := ⟨_, fun _ => rfl⟩
  have h_loc_5427 : ∑ i, α i = r + s := by
    have hc : ∑ i, α i = ∑ i, (β₀ i + γ₀ i) := Finset.sum_congr rfl fun i _ => hα i
    rw [hc, Finset.sum_add_distrib, h_arg_4765, h_arg_7958]
  have hbase : multiindex_weight (r + s + 1) α
      = multiindex_weight (r + s + 1) β₀ + multiindex_weight (r + s + 1) γ₀ := by
    rw [← multiindex_weight_add]
    exact congrArg (multiindex_weight (r + s + 1)) (funext hα)
  intro hmem
  have hfg : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  have hlo_102 := (maximal_ideal_coordinate_derivations x D hx hD h_loc_1639 hunit (r + s) hfg).mp hmem
    α ((mem_multi_indices_iff_sum_eq α).mpr h_loc_5427)
  have hsub := iterated_leibniz_mod_ideal D (IsLocalRing.maximalIdeal R) r s α h_loc_5427 hf hg
  have hT := sub_mem hlo_102 hsub
  rw [sub_sub_cancel] at hT
  refine (sum_not_mem_of_unique_exception _ _ β₀ ?_ ?_ ?_) hT
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, h_arg_4765⟩
    have := hα i
    omega
  · have h_loc_11626 : (fun i => α i - β₀ i) = γ₀ := by
      funext i
      have := hα i
      omega
    rw [h_loc_11626]
    have h_loc_1941 : (∏ i, (α i).choose (β₀ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine (Nat.choose_pos ?_).ne'
      have := hα i
      omega
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (((hunit _ (Nat.one_le_iff_ne_zero.mpr h_loc_1941)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_arg_10813)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_arg_14580))
  · intro β h_loc_847 h_ne_zero_507
    rw [Finset.mem_filter, Fintype.mem_piFinset] at h_loc_847
    obtain ⟨h_arg_364, h_loc_8719⟩ := h_loc_847
    have h_loc_1360 : ∀ i, β i ≤ α i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (h_arg_364 i))
    by_cases h_mem_2233 : foldr_iterated_derivations D β f ∈ IsLocalRing.maximalIdeal R
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_mem_2233)
    · have h_loc_22601 : multiindex_weight (r + s + 1) β₀ ≤ multiindex_weight (r + s + 1) β := h_arg_6398 β h_loc_8719 h_mem_2233
      have h_lt_186 : ∀ i, β i < r + s + 1 := by
        intro i
        have h1 : β i ≤ r := by
          rw [← h_loc_8719]
          exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h_lt_982 : ∀ i, β₀ i < r + s + 1 := by
        intro i
        have h1 : β₀ i ≤ r := by
          rw [← h_arg_4765]
          exact Finset.single_le_sum (f := β₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have eva_108 : multiindex_weight (r + s + 1) β₀ ≠ multiindex_weight (r + s + 1) β := fun heq =>
        h_ne_zero_507 (multiindex_weight_injective_on_digits (r + s + 1) (by omega) h β β₀ h_lt_186 h_lt_982 heq.symm)
      have hstrict : multiindex_weight (r + s + 1) β₀ < multiindex_weight (r + s + 1) β :=
        lt_of_le_of_ne h_loc_22601 eva_108
      have h_loc_5801 : ∑ i, (α i - β i) = s := by
        have h1 : ∑ i, ((α i - β i) + β i) = ∑ i, α i :=
          Finset.sum_congr rfl fun i _ => by
            have := h_loc_1360 i
            omega
        rw [Finset.sum_add_distrib, h_loc_8719, h_loc_5427] at h1
        omega
      have hsplit : multiindex_weight (r + s + 1) β + multiindex_weight (r + s + 1) (fun i => α i - β i)
          = multiindex_weight (r + s + 1) α := by
        rw [← multiindex_weight_add]
        exact congrArg (multiindex_weight (r + s + 1)) (funext fun i => by
          show β i + (α i - β i) = α i
          have := h_loc_1360 i
          omega)
      have h_loc_6285 : multiindex_weight (r + s + 1) (fun i => α i - β i) < multiindex_weight (r + s + 1) γ₀ := by
        omega
      have hgmem : foldr_iterated_derivations D (fun i => α i - β i) g ∈ IsLocalRing.maximalIdeal R := by
        by_contra h_mem_1556
        exact absurd (h_arg_9624 _ h_loc_5801 h_mem_1556) (by omega)
      exact Ideal.mul_mem_left _ _ hgmem

theorem local_parameters_of_dual_derivations {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (f g : R) :
    ideal_order (f * g) = ideal_order f + ideal_order g := by
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · subst eq_zero_of_rat_mul_integral
    rw [zero_mul, order_zero_eq_top]
    exact le_antisymm le_self_add le_top
  · by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero, order_zero_eq_top]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (order_ne_top_of_ne_zero eq_zero_of_rat_mul_integral)
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (order_ne_top_of_ne_zero hg0)
      have hfr : f ∈ IsLocalRing.maximalIdeal R ^ r := (le_order_iff_mem_maximal_ideal_pow f r).mp (le_of_eq hr)
      have pairing_neg_left : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (le_order_iff_mem_maximal_ideal_pow f (r + 1)).mpr hc
        rw [← hr] at hle
        have log_height_nat_cast_le_finrank_mul : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have hgs : g ∈ IsLocalRing.maximalIdeal R ^ s := (le_order_iff_mem_maximal_ideal_pow g s).mp (le_of_eq hs)
      have hgn : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (le_order_iff_mem_maximal_ideal_pow g (s + 1)).mpr hc
        rw [← hs] at hle
        have log_height_nat_cast_le_finrank_mul : s + 1 ≤ s := by exact_mod_cast hle
        omega
      have h1 : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hfr hgs
      have h2 : f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        coordinate_derivations_on_parameters x D hx hD h_loc_1639 hunit hfr pairing_neg_left hgs hgn
      rw [element_order_eq_of_mem_not_mem h1 h2, ← hr, ← hs]
      exact Nat.cast_add r s

theorem local_order_of_coordinate_derivations {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I J : Ideal R) :
    ideal_order_1 (I * J) = ideal_order_1 I + ideal_order_1 J := by
  by_cases hI : I = ⊥
  · subst hI
    have dedekind_bound_of_eliminant : (⊥ : Ideal R) * J = ⊥ := by
      refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
      intro a ha b _
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, zero_mul]
    rw [dedekind_bound_of_eliminant, ideal_order_bot]
    exact le_antisymm le_self_add le_top
  · by_cases blo_104 : J = ⊥
    · subst blo_104
      have dedekind_bound_of_eliminant : I * (⊥ : Ideal R) = ⊥ := by
        refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
        intro a _ b hb
        rw [Ideal.mem_bot] at hb ⊢
        rw [hb, mul_zero]
      rw [dedekind_bound_of_eliminant, ideal_order_bot]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := exists_nat_ideal_order_of_ne_bot hI
      obtain ⟨s, hs⟩ := exists_nat_ideal_order_of_ne_bot blo_104
      have h_le_8767 : I ≤ IsLocalRing.maximalIdeal R ^ r :=
        (le_ideal_order_iff I r).mp (le_of_eq hr.symm)
      have hJs : J ≤ IsLocalRing.maximalIdeal R ^ s :=
        (le_ideal_order_iff J s).mp (le_of_eq hs.symm)
      have hIn : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (le_ideal_order_iff I (r + 1)).mpr hc
        rw [hr] at hle
        have log_height_nat_cast_le_finrank_mul : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have h_exists_25 : ¬ J ≤ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (le_ideal_order_iff J (s + 1)).mpr hc
        rw [hs] at hle
        have log_height_nat_cast_le_finrank_mul : s + 1 ≤ s := by exact_mod_cast hle
        omega
      obtain ⟨a, haI, han⟩ : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        by_contra hc
        push Not at hc
        exact hIn fun y hy => hc y hy
      obtain ⟨b, h_loc_21236, admissible_forms_criterion⟩ : ∃ b ∈ J, b ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        by_contra hc
        push Not at hc
        exact h_exists_25 fun y hy => hc y hy
      have hmul : a * b ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        coordinate_derivations_on_parameters x D hx hD h_loc_1639 hunit (h_le_8767 haI) han (hJs h_loc_21236) admissible_forms_criterion
      have h1 : ¬ I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s + 1) := fun hc =>
        hmul (hc (Ideal.mul_mem_mul haI h_loc_21236))
      have h2 : I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mono h_le_8767 hJs
      rw [ideal_order_eq_of_le_not_le h2 h1, hr, hs]
      exact Nat.cast_add r s

theorem coordinate_derivation_detects_order {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_loc_1639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I : Ideal R) (c : ℕ) :
    ideal_order_1 (I ^ c) = (c : ℕ∞) * ideal_order_1 I := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ideal_order_top]
    simp
  | succ c ih =>
    rw [pow_succ, local_order_of_coordinate_derivations x D hx hD h_loc_1639 hunit, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end SchemeGeometry_7
