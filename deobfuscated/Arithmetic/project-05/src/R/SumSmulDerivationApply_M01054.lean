import Mathlib
import R.IterateIdealSucc_M70167
import R.LeIdealOrderIff_M13793

namespace SchemeGeometry_7

open IsLocalRing

noncomputable def weighted_derivation_sum (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) : Derivation k R R :=
  ∑ i, x i • D i

private theorem sum_smul_derivation_apply_3 (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} (s : Finset ι) (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    (∑ i ∈ s, x i • D i) a = ∑ i ∈ s, x i * D i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul, ih]

theorem euler_derivation_apply (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    weighted_derivation_sum k x D a = ∑ i, x i * D i a := by
  show (∑ i, x i • D i) a = ∑ i, x i * D i a
  exact sum_smul_derivation_apply_3 k Finset.univ x D a

theorem euler_derivation_mem_span_1 (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] (x : ι → R) (D : ι → Derivation k R R) (a : R) :
    weighted_derivation_sum k x D a ∈ Ideal.span (Set.range x) := by
  rw [euler_derivation_apply]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem euler_derivation_coordinate (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (j : ι) :
    weighted_derivation_sum k x D (x j) = x j := by
  rw [euler_derivation_apply]
  simp [hD]

private theorem euler_derivation_mem_span (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {f : R}
    (hf : f ∈ Ideal.span (Set.range x)) :
    weighted_derivation_sum k x D f - f ∈ Ideal.span (Set.range x) ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      rw [euler_derivation_coordinate k x D hD j, sub_self]
      exact Submodule.zero_mem _
  | zero =>
      rw [map_zero, sub_zero]
      exact Submodule.zero_mem _
  | add a b _ _ iha ihb =>
      have key : weighted_derivation_sum k x D (a + b) - (a + b)
          = (weighted_derivation_sum k x D a - a) + (weighted_derivation_sum k x D b - b) := by
        rw [map_add]; ring
      rw [key]
      exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
      have key : weighted_derivation_sum k x D (c • a) - c • a
          = c * (weighted_derivation_sum k x D a - a) + a * weighted_derivation_sum k x D c := by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [key]
      refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ iha) ?_
      have h2 := Ideal.mul_mem_mul ha (euler_derivation_mem_span_1 k x D c)
      rwa [← pow_two] at h2

private theorem euler_derivation_pow (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) :
    ∀ f : R, f ∈ Ideal.span (Set.range x) ^ r →
      weighted_derivation_sum k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  induction r with
  | zero =>
      intro f _
      have h := euler_derivation_mem_span_1 k x D f
      simpa using h
  | succ r ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have h_loc_3752 := euler_derivation_mem_span k x D hD hb
        have h_loc_17364 := ih a ha
        have h1 : a * (weighted_derivation_sum k x D b - b) ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have h := Ideal.mul_mem_mul ha h_loc_3752
          rwa [← pow_add] at h
        have h2 : (weighted_derivation_sum k x D a - (r : R) * a) * b
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          have hb1 : b ∈ Ideal.span (Set.range x) ^ 1 := by rwa [pow_one]
          have h := Ideal.mul_mem_mul h_loc_17364 hb1
          have e : r + 1 + 1 = r + 2 := by omega
          rw [← pow_add, e] at h
          exact h
        have key : weighted_derivation_sum k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            = a * (weighted_derivation_sum k x D b - b) + (weighted_derivation_sum k x D a - (r : R) * a) * b := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        have hres : weighted_derivation_sum k x D (a * b) - ((r + 1 : ℕ) : R) * (a * b)
            ∈ Ideal.span (Set.range x) ^ (r + 2) := by
          rw [key]
          exact Submodule.add_mem _ h1 h2
        exact hres
      · intro y z hy hz
        have key : weighted_derivation_sum k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            = (weighted_derivation_sum k x D y - ((r + 1 : ℕ) : R) * y)
              + (weighted_derivation_sum k x D z - ((r + 1 : ℕ) : R) * z) := by
          rw [map_add]; ring
        have hres : weighted_derivation_sum k x D (y + z) - ((r + 1 : ℕ) : R) * (y + z)
            ∈ Ideal.span (Set.range x) ^ (r + 1 + 1) := by
          rw [key]
          exact Submodule.add_mem _ hy hz
        exact hres

theorem euler_derivation_pow_congr (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (r : ℕ) {f : R}
    (hf : f ∈ Ideal.span (Set.range x) ^ r) :
    weighted_derivation_sum k x D f - (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) :=
  euler_derivation_pow k x D hD r f hf

theorem coordinate_derivation_unit_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {f : R} (hf : f ∈ Ideal.span (Set.range x) ^ r)
    (transformed_vector_eigenvalue : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ r) :
    f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
  have hgen : ∀ i, x i * D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    intro i
    have hx1 : x i ∈ Ideal.span (Set.range x) ^ 1 := by
      rw [pow_one]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h := Ideal.mul_mem_mul hx1 (transformed_vector_eigenvalue i)
    rw [← pow_add, Nat.add_comm 1 r] at h
    exact h
  have h1 : weighted_derivation_sum k x D f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    rw [euler_derivation_apply]
    exact Ideal.sum_mem _ fun i _ => hgen i
  have h2 := euler_derivation_pow_congr k x D hD r hf
  have h3 : (r : R) * f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
    have h := Submodule.sub_mem _ h1 h2
    simpa using h
  obtain ⟨u, hu⟩ := hr
  have key : (↑u⁻¹ : R) * ((r : R) * f) = f := by
    rw [← hu, ← mul_assoc, u.inv_mul, one_mul]
  rw [← key]
  exact Ideal.mul_mem_left _ _ h3

theorem mem_pow_of_deriv_mem (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) {r : ℕ} (hr : IsUnit ((r : ℕ) : R))
    {I : Ideal R} (h1 : I ≤ Ideal.span (Set.range x) ^ r)
    (h2 : ¬ I ≤ Ideal.span (Set.range x) ^ (r + 1)) :
    ¬ relative_ideal_transform_1 k I ≤ Ideal.span (Set.range x) ^ r := by
  intro h
  apply h2
  intro f hf
  exact coordinate_derivation_unit_bound k x D hD hr (h1 hf)
    (fun i => h (derivation_mem_differential_ideal_1 k I (D i) hf))

theorem is_unit_nat_cast_of_pos (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have form_nonneg_of_mem : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((n : ℕ) : R) = algebraMap ℚ R ((n : ℕ) : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
  refine ⟨⟨((n : ℕ) : R), algebraMap ℚ R ((n : ℚ)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [h, ← map_mul, mul_inv_cancel₀ form_nonneg_of_mem, map_one]
  · rw [h, ← map_mul, inv_mul_cancel₀ form_nonneg_of_mem, map_one]

private theorem enat_eq_of_le_not_succ_le (n : ℕ) (a : ℕ∞) (h1 : (n : ℕ∞) ≤ a)
    (h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ a) : a = (n : ℕ∞) := by
  rcases eq_top_or_lt_top a with rfl | hlt
  · exact absurd le_top h2
  · lift a to ℕ using hlt.ne
    have hn : n ≤ a := by exact_mod_cast h1
    have hn2 : ¬ (n + 1 ≤ a) := by
      intro hc
      exact h2 (by exact_mod_cast hc)
    have ha : a = n := by omega
    exact_mod_cast ha

theorem coordinate_derivation_ideal_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : ideal_order_1 I = (r : ℕ∞)) :
    ideal_order_1 (relative_ideal_transform_1 k I) = ((r - 1 : ℕ) : ℕ∞) := by
  have h_le_8767 : I ≤ IsLocalRing.maximalIdeal R ^ r := (le_ideal_order_iff I r).mp hI.ge
  have h_le_3123 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
    intro hc
    have h := (le_ideal_order_iff I (r + 1)).mpr hc
    rw [hI] at h
    have h' : r + 1 ≤ r := by exact_mod_cast h
    omega
  have h_prime_15 : IsUnit ((r : ℕ) : R) := hunit r hr
  have hnot : ¬ relative_ideal_transform_1 k I ≤ Ideal.span (Set.range x) ^ r :=
    mem_pow_of_deriv_mem k x D hD h_prime_15 (by rw [hx]; exact h_le_8767) (by rw [hx]; exact h_le_3123)
  have hle : relative_ideal_transform_1 k I ≤ IsLocalRing.maximalIdeal R ^ (r - 1) :=
    relative_transform_le_pow_pred k h_le_8767
  have h1 : ((r - 1 : ℕ) : ℕ∞) ≤ ideal_order_1 (relative_ideal_transform_1 k I) :=
    (le_ideal_order_iff _ (r - 1)).mpr hle
  have h2 : ¬ (((r - 1) + 1 : ℕ) : ℕ∞) ≤ ideal_order_1 (relative_ideal_transform_1 k I) := by
    intro hc
    have h := (le_ideal_order_iff _ ((r - 1) + 1)).mp hc
    apply hnot
    rw [hx]
    have h_loc_5812 : (r - 1) + 1 = r := by omega
    rwa [h_loc_5812] at h
  exact enat_eq_of_le_not_succ_le (r - 1) _ h1 h2

theorem local_coordinate_transform_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {I : Ideal R} {r : ℕ} (hI : ideal_order_1 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_order_1 (iterate_ideal_operation k j I) = ((r - j : ℕ) : ℕ∞) := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [iterate_ideal_zero, Nat.sub_zero]
      exact hI
  | succ j ih =>
      intro hj
      have hj' : j ≤ r := by omega
      have h_le_3601 := ih hj'
      have h1 : 1 ≤ r - j := by omega
      have h := coordinate_derivation_ideal_bound k x D hD hx hunit h1 h_le_3601
      rw [iterate_ideal_succ]
      have heq : r - j - 1 = r - (j + 1) := by omega
      rwa [heq] at h

theorem coordinate_derivations_ideal_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hr : 1 ≤ r) (hI : ideal_order_1 I = (r : ℕ∞)) :
    ideal_order_1 (relative_ideal_transform_1 k I) = ((r - 1 : ℕ) : ℕ∞) :=
  coordinate_derivation_ideal_bound k x D hD hx (fun _ hn => is_unit_nat_cast_of_pos R hn) hr hI

theorem coordinate_derivations_submodule_bound (k : Type*) [CommRing k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    {I : Ideal R} {r : ℕ} (hI : ideal_order_1 I = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_order_1 (iterate_ideal_operation k j I) = ((r - j : ℕ) : ℕ∞) :=
  local_coordinate_transform_bound k x D hD hx (fun _ hn => is_unit_nat_cast_of_pos R hn) hI hj

end SchemeGeometry_7
