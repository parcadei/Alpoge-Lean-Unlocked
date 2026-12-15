module

public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

namespace Ari_102.weighted_atlas_transform
variable {A : Type} [CommRing A]

theorem linear_form_matrix_entry {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ)
    (i : Fin e) :
    (t * linear_form_mul_matrix α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  have (k : Fin (e + 1)) : (k : ℕ) = i ↔ k = i.castSucc := by simp [Fin.ext_iff]
  simp [Matrix.mul_apply, linear_form_mul_matrix, mul_add, Finset.sum_add_distrib, ← Fin.val_succ, Fin.val_inj,
    this]

def bidiagonal_matrix (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def reverse_bidiagonal_matrix (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem left_inverse_mul_linear_form_eq_alpha_power (α β : A) (e : ℕ) : bidiagonal_matrix α β e * linear_form_mul_matrix α β e = α ^ e • 1 := by
  ext j i
  simp only [linear_form_matrix_entry, Matrix.smul_apply, Matrix.one_apply, bidiagonal_matrix, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := i.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne,
      show b + 1 - a - 1 = b - a - 1 + 1 by omega,
      show e - (b - a) = e - (b + 1 - a) + 1 by omega]
    ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · simp [show ¬a < b + 1 by omega, h.ne', h.le.not_gt]

theorem right_minor_mul_linear_form_eq_beta_power (α β : A) (e : ℕ) : reverse_bidiagonal_matrix α β e * linear_form_mul_matrix α β e = β ^ e • 1 := by
  ext j i
  simp only [linear_form_matrix_entry, Matrix.smul_apply, Matrix.one_apply, reverse_bidiagonal_matrix, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := j.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · simp [show ¬b + 1 ≤ a by omega, h.ne, h.not_ge]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · rw [ite_eq_left (show b + 1 ≤ a from h), ite_eq_left h.le, ite_eq_right h.ne',
      show a - b = a - (b + 1) + 1 by omega,
      show e - 1 - (a - (b + 1)) = e - 1 - (a - (b + 1) + 1) + 1 by omega]
    ring

theorem exists_left_inverse_linear_form_mul {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * linear_form_mul_matrix α β e = 1 := by
  obtain ⟨u, v, huv⟩ := h.pow (m := e) (n := e)
  refine ⟨u • bidiagonal_matrix α β e + v • reverse_bidiagonal_matrix α β e, ?_⟩
  simp [Matrix.add_mul, left_inverse_mul_linear_form_eq_alpha_power, right_minor_mul_linear_form_eq_beta_power, smul_smul, ← add_smul, huv]

end Ari_102.weighted_atlas_transform
