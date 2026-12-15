module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma homogeneous_component_mul_left_2 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma homogeneous_component_mul_eq_zero {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def weighted_degree_submodule (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma cutoff_iff_coeff_degree (C : GradedFreeComplex ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.local_sq_error_cutoff_estimate j d ↔ ∀ l, v l ∈ weighted_degree_submodule (d - C.twist j l) := by
  simp [GradedFreeComplex.local_sq_error_cutoff_estimate, weighted_degree_submodule, Submodule.mem_pi]

private lemma homogeneous_of_mem_graded_piece {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ weighted_degree_submodule e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [weighted_degree_submodule, he] using hp

private lemma eq_zero_of_negative_filtration_1 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ weighted_degree_submodule e) (he : e < 0) : p = 0 := by
  simpa [weighted_degree_submodule, not_le.2 he] using hp

private lemma mul_mem_shifted_component {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ weighted_degree_submodule (d - s)) : a * p ∈ weighted_degree_submodule (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [eq_zero_of_negative_filtration_1 hp hs]
  have hpe := homogeneous_of_mem_graded_piece hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [weighted_degree_submodule, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma differential_mem_graded_piece (C : GradedFreeComplex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (wed_100 : v ∈ C.local_sq_error_cutoff_estimate (j + 1) d) :
    (C.diff j).mulVec v ∈ C.local_sq_error_cutoff_estimate j d := by
  rw [cutoff_iff_coeff_degree] at wed_100 ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ mul_mem_shifted_component (C.homogeneous j k l) (wed_100 l)

private lemma exists_graded_preimage (C : GradedFreeComplex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (wed_100 : v ∈ C.local_sq_error_cutoff_estimate (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.local_sq_error_cutoff_estimate (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.local_sq_error_cutoff_estimate (j + 2) d := by
    rw [cutoff_iff_coeff_degree]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, weighted_degree_submodule, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have h_loc_4643 := (cutoff_iff_coeff_degree C).1 wed_100 k
  have hwk := (cutoff_iff_coeff_degree C).1 (differential_mem_graded_piece C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [eq_zero_of_negative_filtration_1 hwk hk, eq_zero_of_negative_filtration_1 h_loc_4643 hk]
  rw [← homogeneousComponent_eq_self (homogeneous_of_mem_graded_piece h_loc_4643 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, exists_compatible_local_transform⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneous_component_mul_eq_zero exists_compatible_local_transform hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneous_component_mul_left_2 exists_compatible_local_transform hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem finite_ring_polynomial_criterion : eventual_exactness_criterion.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v wed_100 ↦ differential_mem_graded_piece C j wed_100, fun d₀ ↦ ⟨fun h d hd v wed_100 height_cons_one_le_sum ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v wed_100 height_cons_one_le_sum
    exact exists_graded_preimage C j wed_100 hu
  · intro h d hd v wed_100 height_cons_one_le_sum
    obtain ⟨u, -, hu⟩ := h d hd v wed_100 height_cons_one_le_sum
    exact ⟨u, hu⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
