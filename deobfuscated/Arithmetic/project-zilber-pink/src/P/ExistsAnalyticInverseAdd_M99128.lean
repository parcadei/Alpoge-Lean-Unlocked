module
public import P.SymplecticLevelCondition_M20477

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.MatrixFinset

open Matrix

variable {g : ℕ}

lemma congruent_two_iff_dvd_sub_identity {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    matrix_congruence_condition_2 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [matrix_congruence_condition_2, Nat.cast_ofNat]

lemma matrix_congruence_mod_two_mul {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : matrix_congruence_condition_2 2 M) (hN : matrix_congruence_condition_2 2 N) : matrix_congruence_condition_2 2 (M * N) := by
  rw [congruent_two_iff_dvd_sub_identity] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma inverse_matrix_congruence {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : matrix_congruence_condition_2 2 M) : matrix_congruence_condition_2 2 N := by
  rw [congruent_two_iff_dvd_sub_identity] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma two_dvd_mul_vec_sub_self {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : matrix_congruence_condition_2 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((congruent_two_iff_dvd_sub_identity.1 hM) x k).mul_right _

lemma symplectic_level_condition.matrix_congruence_mod_two {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : symplectic_level_condition γ) : matrix_congruence_condition_2 2 γ := by
  rw [congruent_two_iff_dvd_sub_identity]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, double_le_scaled_pow, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := congruent_two_iff_dvd_sub_identity.1 (inverse_matrix_congruence (nonsing_inv_mul U hU) double_le_scaled_pow)
    have h_loc_22310 := congruent_two_iff_dvd_sub_identity.1 double_le_scaled_pow
    rintro (i | i) (j | j)
    · simpa [one_apply] using h_loc_22310 i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def integral_symplectic_subgroup_1 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | symplectic_level_condition γ.1}

lemma congruent_mod_two_of_mem_symplectic_subgroup {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ integral_symplectic_subgroup_1 g) : matrix_congruence_condition_2 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact symplectic_level_condition.matrix_congruence_mod_two hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact matrix_congruence_mod_two_mul hx hy
  | inv x _ hx =>
    refine inverse_matrix_congruence ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma symplectic_level_condition.exi_104 {γ : symplecticGroup (Fin g) ℤ} (h : symplectic_level_condition γ.1) :
    symplectic_level_condition (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, double_le_scaled_pow, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      inverse_matrix_congruence (nonsing_inv_mul U hU) double_le_scaled_pow, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma matrix_mem_closure_of_subgroup_mem {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ integral_symplectic_subgroup_1 g) :
    γ.1 ∈ Submonoid.closure {δ | symplectic_level_condition δ} := by
  rw [integral_symplectic_subgroup_1, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := symplectic_level_condition.exi_104 (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def symplectic_symmetric_shear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def symplectic_shear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def symplectic_diagonal_block (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma even_symmetric_shear_mem_group (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symplectic_symmetric_shear S hS ∈ integral_symplectic_subgroup_1 g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma shear_mem_of_even (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symplectic_shear S hS ∈ integral_symplectic_subgroup_1 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma block_diagonal_mem_congruence_subgroup (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : matrix_congruence_condition_2 2 U) : symplectic_diagonal_block U V h ∈ integral_symplectic_subgroup_1 g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [symplectic_diagonal_block, inv_eq_right_inv h]⟩))

lemma symplectic_shear_mul_vec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplectic_symmetric_shear S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symplectic_symmetric_shear, fromBlocks_mulVec]

lemma shear_mul_vec_1 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplectic_shear S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symplectic_shear, fromBlocks_mulVec]

lemma reindex_block_diagonal_mul_vec (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (symplectic_diagonal_block U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [symplectic_diagonal_block, fromBlocks_mulVec]

def is_symplectic_block_condition (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma is_symplectic_block_condition.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : is_symplectic_block_condition F γ) (hδ : is_symplectic_block_condition F δ) : is_symplectic_block_condition F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma symplectic_block_one (F : Finset (Fin g)) : is_symplectic_block_condition F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma sum_elim_single_zero (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma sum_elim_zero_single (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma symplectic_row_of_fixed_column_1 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_single_zero, h] at h2
  rw [sum_elim_single_zero, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma symplectic_row_of_fixed_column (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_zero_single, h] at h2
  rw [sum_elim_zero_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma is_symplectic_block_condition.block_fixes_coordinates_outside {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : is_symplectic_block_condition F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, symplectic_row_of_fixed_column γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, symplectic_row_of_fixed_column_1 γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def valuation_ring_coordinates (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma valuation_ring_coordinates.bounded_adjoint_lattice_of_block_action {v : Fin g ⊕ Fin g → ℤ} (wed_100 : valuation_ring_coordinates v)
    (γ : symplecticGroup (Fin g) ℤ) : valuation_ring_coordinates (γ.1 *ᵥ v) := by
  intro d hd
  apply wed_100 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma mul_vec_left_basis (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sum_elim_single_zero, mulVec_single_one]; rfl

lemma mul_vec_right_single (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sum_elim_zero_single, mulVec_single_one]; rfl

def elementary_symplectic_shear (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_symmetric_shear (single i i (2 * k)) (by simp)

def symplectic_shear_1 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_shear (single i i (2 * k)) (by simp)

def upper_symplectic_shear (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_symmetric_shear (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def lower_symplectic_shear (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_shear (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def elementary_symplectic_matrix (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  symplectic_diagonal_block (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def symplectic_coordinate_swap (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  symplectic_diagonal_block (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma transvection_mem_integral_symplectic (i : Fin g) (k : ℤ) : elementary_symplectic_shear i k ∈ integral_symplectic_subgroup_1 g :=
  even_symmetric_shear_mem_group _ (single i i k) _ (by simp) (by simp [smul_single])

lemma shear_mem_integral_symplectic (i : Fin g) (k : ℤ) : symplectic_shear_1 i k ∈ integral_symplectic_subgroup_1 g :=
  shear_mem_of_even _ (single i i k) _ (by simp) (by simp [smul_single])

lemma symplectic_shear_mem_subgroup (i j : Fin g) (k : ℤ) : upper_symplectic_shear i j k ∈ integral_symplectic_subgroup_1 g :=
  even_symmetric_shear_mem_group _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma symplectic_transvection_mem_subgroup (i j : Fin g) (k : ℤ) : lower_symplectic_shear i j k ∈ integral_symplectic_subgroup_1 g :=
  shear_mem_of_even _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma transvection_mem_symplectic (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    elementary_symplectic_matrix i j k hij ∈ integral_symplectic_subgroup_1 g := by
  refine block_diagonal_mem_congruence_subgroup _ _ _ (congruent_two_iff_dvd_sub_identity.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma symplectic_reflection_mem_subgroup (p : Fin g) : symplectic_coordinate_swap p ∈ integral_symplectic_subgroup_1 g := by
  refine block_diagonal_mem_congruence_subgroup _ _ _ (congruent_two_iff_dvd_sub_identity.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma shear_mul_vec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (elementary_symplectic_shear i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [elementary_symplectic_shear, symplectic_shear_mul_vec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma shear_mul_vec_2 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_shear_1 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [symplectic_shear_1, shear_mul_vec_1]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma upper_shear_mul_vec (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (upper_symplectic_shear i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [upper_symplectic_shear, symplectic_shear_mul_vec]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma lower_shear_mul_vec (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (lower_symplectic_shear i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [lower_symplectic_shear, shear_mul_vec_1]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma symplectic_shear_mul_vec_1 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (elementary_symplectic_matrix i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [elementary_symplectic_matrix, reindex_block_diagonal_mul_vec]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma reflection_mul_vec (p : Fin g) (a c : Fin g → ℤ) :
    (symplectic_coordinate_swap p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [symplectic_coordinate_swap, reindex_block_diagonal_mul_vec]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma transvection_symplectic_block {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    is_symplectic_block_condition F (elementary_symplectic_shear i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shear_mul_vec] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma shear_preserves_block {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    is_symplectic_block_condition F (symplectic_shear_1 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shear_mul_vec_2] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma shear_supported_on_block {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : is_symplectic_block_condition F (upper_symplectic_shear i j k) := by
  intro l hl
  have intermediate_valuation_condition_holds_2 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [upper_shear_mul_vec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, intermediate_valuation_condition_holds_2, hjl]

lemma transvection_supported_on_block {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : is_symplectic_block_condition F (lower_symplectic_shear i j k) := by
  intro l hl
  have intermediate_valuation_condition_holds_2 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [lower_shear_mul_vec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, intermediate_valuation_condition_holds_2, hjl]

lemma transvection_block_condition {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : is_symplectic_block_condition F (elementary_symplectic_matrix i j k hij) := by
  intro l hl
  have intermediate_valuation_condition_holds_2 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplectic_shear_mul_vec_1] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, intermediate_valuation_condition_holds_2, hjl]

lemma reflection_supported_on_block {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    is_symplectic_block_condition F (symplectic_coordinate_swap p) := by
  intro l hl
  have mat_106 : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [reflection_mul_vec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, mat_106]

end w_arith.AbelianHeights_1.MatrixFinset
