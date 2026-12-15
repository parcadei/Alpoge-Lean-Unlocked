module

public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.ExistsMarkedCurveFamily_M13905
public import P.ValuationBoundOfDerivationStability_M47497

@[expose] public section

noncomputable section
namespace com_125
open Ari_102

section Frame
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def scalar_orbit_submodule (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem mem_orbit_submodule_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (scalar_orbit_submodule z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  weighted_atlas_transform.mem_coordinate_product_iff _ _

theorem bidiagonal_mul_vec_apply (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    arithmeticAction_1 M.W (weighted_atlas_transform.linear_form_mul_matrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [binary_map_apply_eq_sum]
  simp only [weighted_atlas_transform.linear_form_mul_matrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section FiltrationBreakpoints
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem const_add_mem {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem const_smul_mem {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem const_sub_mem {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem zero_mem_unit_submodule (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem mem_step_of_le (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  int_102.Sub.le_iff_pointwise.1 (z.anti h) hu

theorem linear_form_matrix_preserves_orbit (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    scalar_orbit_submodule z c e ≤ int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix α β e) (scalar_orbit_submodule z c (e + 1)) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [mem_orbit_submodule_iff] at hx
  rw [int_102.Sub.mem_matrix_preimage_iff, mem_orbit_submodule_iff]
  intro i
  rw [bidiagonal_mul_vec_apply]
  apply const_add_mem
  · split_ifs with h
    · apply const_smul_mem
      refine mem_step_of_le z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact zero_mem_unit_submodule _
  · split_ifs with h
    · exact const_smul_mem β (hx ⟨i, h⟩)
    · exact zero_mem_unit_submodule _

theorem map_scalar_orbit_shift (z : M.F) (c : ℤ) (e : ℕ) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix (1 : K) 0 e) (scalar_orbit_submodule z (c + 1) (e + 1)) = scalar_orbit_submodule z c e := by
  apply le_antisymm
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_matrix_preimage_iff, mem_orbit_submodule_iff] at hx
    rw [mem_orbit_submodule_iff]
    intro j
    have wed_100 : arithmeticAction_1 M.W (weighted_atlas_transform.linear_form_mul_matrix (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [bidiagonal_mul_vec_apply, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [wed_100] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [mem_orbit_submodule_iff] at hx
    rw [int_102.Sub.mem_matrix_preimage_iff, mem_orbit_submodule_iff]
    intro i
    rw [bidiagonal_mul_vec_apply]
    apply const_add_mem
    · split_ifs with h
      · apply const_smul_mem
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact zero_mem_unit_submodule _
    · split_ifs with h
      · rw [zero_smul]; exact zero_mem_unit_submodule _
      · exact zero_mem_unit_submodule _

end FiltrationBreakpoints

section uniform_polynomial_criterion
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem map_scalar_orbit_succ (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix α β e) (scalar_orbit_submodule z c (e + 1)) = scalar_orbit_submodule z c e := by
  refine le_antisymm ?_ (linear_form_matrix_preserves_orbit z c e α β)
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, mem_orbit_submodule_iff] at hx
  rw [mem_orbit_submodule_iff]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [bidiagonal_mul_vec_apply, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := const_smul_mem β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [bidiagonal_mul_vec_apply, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have h_le_3601 : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply const_smul_mem
        refine mem_step_of_le z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := const_sub_mem h1 h_le_3601
        have finite_prime_condition_of_max_valuation_diff : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [finite_prime_condition_of_max_valuation_diff]
        exact h4
      have h5 := const_smul_mem β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end uniform_polynomial_criterion

section Transport
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem symmetric_power_subspace_map {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix α β e) (int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix g (e + 1)) D) =
      int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix g e)
        (int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [weighted_atlas_transform.PolynomialMatrix_10.map_symmetric_power_eq_inverse_image hg, weighted_atlas_transform.PolynomialMatrix_10.map_symmetric_power_eq_inverse_image hg, int_102.Sub.matrix_pullback_comp,
    int_102.Sub.matrix_pullback_comp, weighted_atlas_transform.MatrixPolynomials.linear_form_symmetric_power_action]

end Transport

end com_125
