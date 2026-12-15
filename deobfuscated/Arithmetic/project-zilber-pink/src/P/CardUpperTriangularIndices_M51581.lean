module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

variable {g : ℕ}

def upper_triangular_entry_2 (X : Matrix (Fin g) (Fin g) ℂ) (q : upper_triangular_indices g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def symmetric_square_matrix (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ :=
  Matrix.of fun q p => upper_triangular_entry_2 (Qᵀ * upper_triangular_basis_matrix p * Q) q

theorem upper_triangular_conjugation_entry (Q : Matrix (Fin g) (Fin g) ℂ) (q p : upper_triangular_indices g) :
    symmetric_square_matrix Q q p = upper_triangular_entry_2 (Qᵀ * upper_triangular_basis_matrix p * Q) q :=
  rfl

private lemma symmetric_coordinate_apply (p : upper_triangular_indices g) (a b : Fin g) :
    upper_triangular_basis_matrix p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [upper_triangular_basis_matrix, Matrix.single_apply]

theorem sum_upper_triangular_basis_eq {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, upper_triangular_entry_2 X q • upper_triangular_basis_matrix q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symmetric_coordinate_apply]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : upper_triangular_indices g)]
    · by_cases h : a = b
      · subst h; simp [upper_triangular_entry_2]; ring
      · simp [upper_triangular_entry_2, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : upper_triangular_indices g)]
    · simp [upper_triangular_entry_2, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma upper_triangular_entry_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : upper_triangular_indices g) :
    upper_triangular_entry_2 (∑ r, c r • Y r) q = ∑ r, c r * upper_triangular_entry_2 (Y r) q := by
  unfold upper_triangular_entry_2
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma upper_triangular_entry_basis (p q : upper_triangular_indices g) :
    upper_triangular_entry_2 (upper_triangular_basis_matrix p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [upper_triangular_entry_2, symmetric_coordinate_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h_le_2114 : c = d
  · subst h_le_2114
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [h_le_2114, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [h_le_2114]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact h_le_2114 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem upper_triangular_basis_matrix_symmetric (p : upper_triangular_indices g) : (upper_triangular_basis_matrix p).IsSymm := by
  simp [Matrix.IsSymm, upper_triangular_basis_matrix, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma symmetric_square_matrix_mul (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    symmetric_square_matrix (Q₁ * Q₂) = symmetric_square_matrix Q₂ * symmetric_square_matrix Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * upper_triangular_basis_matrix p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (upper_triangular_basis_matrix_symmetric p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * upper_triangular_basis_matrix p * (Q₁ * Q₂) =
      ∑ r, upper_triangular_entry_2 (Q₁ᵀ * upper_triangular_basis_matrix p * Q₁) r • (Q₂ᵀ * upper_triangular_basis_matrix r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * upper_triangular_basis_matrix p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * upper_triangular_basis_matrix p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← sum_upper_triangular_basis_eq hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [symmetric_square_matrix, Matrix.of_apply, Matrix.mul_apply]
  rw [key, upper_triangular_entry_sum_smul]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma symmetric_square_one : symmetric_square_matrix (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [symmetric_square_matrix, upper_triangular_entry_basis, Matrix.one_apply]

private lemma det_symmetric_square_mul (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (symmetric_square_matrix (Q₁ * Q₂)).det = (symmetric_square_matrix Q₁).det * (symmetric_square_matrix Q₂).det := by
  rw [symmetric_square_matrix_mul, Matrix.det_mul, mul_comm]

private lemma upper_triangular_entry_smul (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : upper_triangular_indices g) :
    upper_triangular_entry_2 (c • Y) q = c * upper_triangular_entry_2 Y q := by
  unfold upper_triangular_entry_2
  split_ifs <;> simp [mul_div_assoc]

private lemma symmetric_square_matrix_diagonal (d : Fin g → ℂ) :
    symmetric_square_matrix (diagonal d) = diagonal fun q : upper_triangular_indices g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : upper_triangular_indices g, (diagonal d)ᵀ * upper_triangular_basis_matrix p * diagonal d =
      (d p.1.1 * d p.1.2) • upper_triangular_basis_matrix p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      symmetric_coordinate_apply]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [symmetric_square_matrix, Matrix.of_apply, h, upper_triangular_entry_smul, upper_triangular_entry_basis,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma prod_upper_triangular_eq_pow (d : Fin g → ℂ) :
    ∏ q : upper_triangular_indices g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin g × Fin g => p.1 ≤ p.2)
    (fun p => by simp) (fun p : Fin g × Fin g => d p.1 * d p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ j k : Fin g, (if j ≤ k then d j * d k else 1) =
      (if j ≤ k then d j else 1) * (if j ≤ k then d k else 1) := by
    intro j k; split_ifs <;> simp
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun j k => if j ≤ k then d k else 1)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : ∀ j : Fin g, (Finset.univ.filter fun k : Fin g => j ≤ k).card = g - j := by
    intro j; rw [Finset.filter_le_eq_Ici]; exact Fin.card_Ici j
  have h2 : ∀ k : Fin g, (Finset.univ.filter fun j : Fin g => j ≤ k).card = k + 1 := by
    intro k; rw [Finset.filter_ge_eq_Iic]; exact Fin.card_Iic k
  simp only [h1, h2, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have := j.isLt
  omega

private lemma det_symmetric_square_diagonal (d : Fin g → ℂ) :
    (symmetric_square_matrix (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [symmetric_square_matrix_diagonal, det_diagonal, det_diagonal, prod_upper_triangular_eq_pow]

private lemma det_symmetric_square_transvection {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (symmetric_square_matrix (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (symmetric_square_matrix (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (symmetric_square_matrix (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [det_symmetric_square_diagonal, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (symmetric_square_matrix M).det) hcomm
    simp only [det_symmetric_square_mul] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, symmetric_square_one]
  have log_height_add_le_of_finrank_le : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, det_symmetric_square_mul]
  have eva_108 : φ 1 ≠ 0 := by
    intro h
    have := log_height_add_le_of_finrank_le 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := log_height_add_le_of_finrank_le 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h eva_108
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma det_symmetric_square_transvections (L : List (TransvectionStruct (Fin g) ℂ)) :
    (symmetric_square_matrix (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [symmetric_square_one]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, det_symmetric_square_mul, ih, mul_one]
    exact det_symmetric_square_transvection t.hij t.c

theorem det_symmetric_square (Q : Matrix (Fin g) (Fin g) ℂ) : (symmetric_square_matrix Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [det_symmetric_square_mul, det_symmetric_square_mul, det_symmetric_square_transvections,
    det_symmetric_square_transvections, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    det_symmetric_square_diagonal]
  ring

theorem card_upper_triangular_indices_3 : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end w_arith.AbelianHeights_1
