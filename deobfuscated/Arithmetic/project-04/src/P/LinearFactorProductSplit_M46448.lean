module
public import P.LinearFactorProductMonic_M00406

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem linear_factor_not_dvd_product {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    (hr : ∀ u ∈ s, a u ≠ r) : ¬ (X - C r) ∣ linear_factor_product a s := by
  rw [dvd_iff_isRoot, IsRoot, linear_factor_product, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun u hu ↦ ?_
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 (hr u hu).symm)

private theorem linear_factor_product_split {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) (r : k) :
    linear_factor_product a s = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) *
      linear_factor_product a (s.filter (fun u ↦ ¬ a u = r)) := by
  rw [linear_factor_product, linear_factor_product, ← Finset.prod_filter_mul_prod_filter_not s (fun u ↦ a u = r)]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ ↦ (X - C r) ^ 2)
    (fun u hu ↦ by rw [(Finset.mem_filter.1 hu).2]), Finset.prod_const, ← pow_mul]

private theorem linear_factor_product_split_at_root {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    {t : ι} (ht : t ∈ s) (hat : a t = r) :
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card - 2) *
      linear_factor_product a (s.filter (fun u ↦ ¬ a u = r)) := by
  have hn : 1 ≤ (s.filter (fun u ↦ a u = r)).card :=
    Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hat⟩⟩
  have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = linear_factor_product a s :=
    Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
  rw [linear_factor_product_split a s r, hat] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r)) ?_
  rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]

private theorem root_power_dvd_erased_product {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι}
    {r : k} {t : ι} (ht : t ∈ s) (hat : a t ≠ r) :
    (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) ∣ ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 := by
  refine (prime_X_sub_C r).pow_dvd_of_dvd_mul_right _ (b := (X - C (a t)) ^ 2) ?_ ?_
  · rw [dvd_iff_isRoot, IsRoot]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hat))
  · have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = linear_factor_product a s :=
      Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
    rw [h, linear_factor_product_split a s r]
    exact dvd_mul_right _ _

private theorem root_power_not_dvd_of_nonzero_sum {ι k : Type*} [Field k] {a c d : ι → k} {s : Finset ι}
    {t : ι} (ht : t ∈ s)
    (h_loc_23654 : (∑ u ∈ s.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ¬ (X - C (a t)) ^ (2 * (s.filter (fun u ↦ a u = a t)).card) ∣ auxiliary_polynomial_of_finset a c d s := by
  set r := a t with hr
  set F := s.filter (fun u ↦ a u = r) with hF
  set G := linear_factor_product a (s.filter (fun u ↦ ¬ a u = r)) with hG
  set Y : k[X] := X - C r with hY
  have hn : 1 ≤ F.card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  have h_loc_22666 : ¬ Y ∣ G := linear_factor_not_dvd_product fun u hu ↦ (Finset.mem_filter.1 hu).2
  have hlo_133 : ∑ u ∈ F, (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 =
      Y ^ (2 * F.card - 2) * ((C (∑ u ∈ F, c u) + C (∑ u ∈ F, d u) * Y) * G) := by
    rw [Finset.sum_congr rfl (g := fun u ↦ Y ^ (2 * F.card - 2) * ((C (c u) + C (d u) * Y) * G))
      (fun u hu ↦ by
        obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
        rw [linear_factor_product_split_at_root hus hau, hau]
        ring),
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, map_sum, map_sum]
  have h_mem_588 : Y ^ (2 * F.card) ∣ X * linear_factor_product a s + ∑ u ∈ s.filter (fun u ↦ ¬ a u = r),
      (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 := by
    refine dvd_add ?_ (Finset.dvd_sum fun u hu ↦ ?_)
    · rw [linear_factor_product_split a s r]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
    · obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
      exact Dvd.dvd.mul_left (root_power_dvd_erased_product hus hau) _
  intro hN
  rw [auxiliary_polynomial_of_finset, ← Finset.sum_filter_add_sum_filter_not s (fun u ↦ a u = r), ← hF, hlo_133,
    ← add_assoc, add_right_comm] at hN
  replace hN := (dvd_add_right h_mem_588).1 hN
  have hsplit : Y ^ (2 * F.card) = Y ^ (2 * F.card - 2) * Y ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero r))] at hN
  have h2 := (prime_X_sub_C r).pow_dvd_of_dvd_mul_right 2 h_loc_22666 hN
  have hc : ∑ u ∈ F, c u = 0 := by
    have h1 := (dvd_iff_isRoot.1 ((dvd_pow_self Y two_ne_zero).trans h2))
    simpa [IsRoot, hY, eval_finsetSum] using h1
  rw [hc, map_zero, zero_add, pow_two, mul_comm (C _)] at h2
  have hd : ∑ u ∈ F, d u = 0 := by
    have h1 := dvd_iff_isRoot.1 ((mul_dvd_mul_iff_left (X_sub_C_ne_zero r)).1 h2)
    simpa [IsRoot, eval_finsetSum] using h1
  exact h_loc_23654.elim (· hc) (· hd)

theorem auxiliary_polynomial_factor_comparison {ι k : Type*} [Field k] {a c d : ι → k}
    {s₁ s₂ : Finset ι} {e : ℕ} (he : 0 < e) {l m : k} (hl : l ≠ 0)
    (h : C l * auxiliary_polynomial_of_finset a c d s₁ ^ e * linear_factor_product a s₂ ^ e = C m * auxiliary_polynomial_of_finset a c d s₂ ^ e * linear_factor_product a s₁ ^ e)
    (h_loc_23654 : ∀ t ∈ s₁, (∑ u ∈ s₁.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s₁.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ∀ t ∈ s₁, ∃ u ∈ s₂, a u = a t := by
  intro t ht
  by_contra hno
  push Not at hno
  have hp := prime_X_sub_C (a t)
  set n := (s₁.filter (fun u ↦ a u = a t)).card
  have h_le_6526 : ((X - C (a t)) ^ (2 * n)) ^ e ∣ linear_factor_product a s₁ ^ e := by
    rw [linear_factor_product_split a s₁ (a t)]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) e
  have hL : ((X - C (a t)) ^ (2 * n)) ^ e ∣ C l * auxiliary_polynomial_of_finset a c d s₁ ^ e * linear_factor_product a s₂ ^ e := by
    rw [h]
    exact h_le_6526.mul_left _
  rw [← pow_mul] at hL
  have hL' := hp.pow_dvd_of_dvd_mul_right _
    (fun h' ↦ linear_factor_not_dvd_product hno (hp.dvd_of_dvd_pow h')) hL
  have h_le_1259 : ¬ (X - C (a t)) ∣ C l := by
    rw [dvd_iff_isRoot, IsRoot, eval_C]
    exact hl
  have hN := hp.pow_dvd_of_dvd_mul_left _ h_le_1259 hL'
  rw [pow_mul] at hN
  exact root_power_not_dvd_of_nonzero_sum ht (h_loc_23654 t ht) ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd he.ne').1 hN)

end Corollaries_1.SubspaceDegree
