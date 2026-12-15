module

public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

namespace Ari_102.weighted_atlas_transform
variable {A : Type} [CommRing A]

theorem linear_form_matrix_entry {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ) (i : Fin e) :
    (t * linear_form_mul_matrix α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  simp only [Matrix.mul_apply, linear_form_mul_matrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single i.succ] <;> simp +contextual [Fin.ext_iff]
  · rw [Finset.sum_eq_single i.castSucc] <;> simp +contextual [Fin.ext_iff]

def bidiagonal_matrix (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def reverse_bidiagonal_matrix (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem left_inverse_mul_linear_form_eq_alpha_power (α β : A) (e : ℕ) : bidiagonal_matrix α β e * linear_form_mul_matrix α β e = α ^ e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [linear_form_matrix_entry, bidiagonal_matrix, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply, Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [show ¬ j < i + 1 by omega, show ¬ j < i by omega, h.ne']
  · obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ]
  · obtain ⟨a, rfl⟩ : ∃ a, i = j + a + 1 := ⟨i - j - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = a + 2 + b := ⟨e - a - 2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne, show j + a + 1 + 1 - j - 1 = a + 1 by omega,
      show a + 2 + b - (j + a + 1 + 1 - j) = b by omega, show j + a + 1 - j - 1 = a by omega,
      show a + 2 + b - (j + a + 1 - j) = b + 1 by omega]
    simp only [smul_zero]
    ring

theorem right_minor_mul_linear_form_eq_beta_power (α β : A) (e : ℕ) : reverse_bidiagonal_matrix α β e * linear_form_mul_matrix α β e = β ^ e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [linear_form_matrix_entry, reverse_bidiagonal_matrix, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
    Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨a, rfl⟩ : ∃ a, j = i + a + 1 := ⟨j - i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = a + 2 + b := ⟨e - a - 2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h.le, ite_eq_right h.ne', show i + a + 1 - (i + 1) = a by omega,
      show a + 2 + b - 1 - a = b + 1 by omega, show i + a + 1 - i = a + 1 by omega,
      show a + 2 + b - 1 - (a + 1) = b by omega]
    simp only [smul_zero]
    ring
  · obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ]
  · simp [show ¬ i + 1 ≤ j by omega, show ¬ i ≤ j by omega, h.ne]

theorem exists_left_inverse_linear_form_mul {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * linear_form_mul_matrix α β e = 1 := by
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  refine ⟨a • bidiagonal_matrix α β e + b • reverse_bidiagonal_matrix α β e, ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, left_inverse_mul_linear_form_eq_alpha_power, right_minor_mul_linear_form_eq_beta_power, smul_smul, smul_smul, ← add_smul,
    hab, one_smul]

end Ari_102.weighted_atlas_transform
