module
public import P.PeriodRelationIdeal_M99757

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

variable {g : ℕ}

private def integral_symplectic_subgroup (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def symplectic_symmetric_shear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def symplectic_shear (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def symplectic_diagonal_block (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma even_symmetric_shear_mem_group (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplectic_symmetric_shear S hS ∈ integral_symplectic_subgroup g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma block_diagonal_mem_congruence_subgroup (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplectic_diagonal_block U V h ∈ integral_symplectic_subgroup g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [symplectic_diagonal_block, inv_eq_right_inv h]

private lemma shear_mem_of_even (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplectic_shear S hS ∈ integral_symplectic_subgroup g := by
  have blo_104 : SymplecticGroup.symJ (Fin g) ℤ ∈ integral_symplectic_subgroup g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : symplectic_shear S hS = SymplecticGroup.symJ (Fin g) ℤ *
      symplectic_symmetric_shear (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [symplectic_shear, symplectic_symmetric_shear, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem blo_104 (even_symmetric_shear_mem_group _ _)) (inv_mem blo_104)

private lemma symplectic_shear_mul_vec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplectic_symmetric_shear S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symplectic_symmetric_shear, fromBlocks_mulVec]

private lemma shear_mul_vec_1 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplectic_shear S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symplectic_shear, fromBlocks_mulVec]

private lemma reindex_block_diagonal_mul_vec (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (symplectic_diagonal_block U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [symplectic_diagonal_block, fromBlocks_mulVec]

private def is_symplectic_block_condition (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma is_symplectic_block_condition.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : is_symplectic_block_condition F γ) (hδ : is_symplectic_block_condition F δ) : is_symplectic_block_condition F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma sum_elim_single_zero (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma sum_elim_zero_single (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma symplectic_row_of_fixed_column_1 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_single_zero, h] at h2
  rw [sum_elim_single_zero, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma symplectic_row_of_fixed_column (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_zero_single, h] at h2
  rw [sum_elim_zero_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def valuation_ring_coordinates (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma valuation_ring_coordinates.bounded_adjoint_lattice_of_block_action {v : Fin g ⊕ Fin g → ℤ} (wed_100 : valuation_ring_coordinates v)
    (γ : symplecticGroup (Fin g) ℤ) : valuation_ring_coordinates (γ.1 *ᵥ v) := by
  intro d hd
  apply wed_100 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def elementary_symplectic_shear (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_symmetric_shear (single i i k) (by simp)

private def symplectic_shear_1 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplectic_shear (single i i k) (by simp)

private def elementary_symplectic_matrix (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  symplectic_diagonal_block (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma transvection_mem_integral_symplectic (i : Fin g) (k : ℤ) : elementary_symplectic_shear i k ∈ integral_symplectic_subgroup g :=
  even_symmetric_shear_mem_group _ _

private lemma shear_mem_integral_symplectic (i : Fin g) (k : ℤ) : symplectic_shear_1 i k ∈ integral_symplectic_subgroup g :=
  shear_mem_of_even _ _

private lemma transvection_mem_symplectic (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    elementary_symplectic_matrix i j k hij ∈ integral_symplectic_subgroup g :=
  block_diagonal_mem_congruence_subgroup _ _ _

private lemma shear_mul_vec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (elementary_symplectic_shear i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [elementary_symplectic_shear, symplectic_shear_mul_vec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma shear_mul_vec_2 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_shear_1 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [symplectic_shear_1, shear_mul_vec_1]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma symplectic_shear_mul_vec_1 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (elementary_symplectic_matrix i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [elementary_symplectic_matrix, reindex_block_diagonal_mul_vec]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma transvection_symplectic_block {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    is_symplectic_block_condition F (elementary_symplectic_shear i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shear_mul_vec] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma shear_preserves_block {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    is_symplectic_block_condition F (symplectic_shear_1 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shear_mul_vec_2] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma transvection_block_condition {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : is_symplectic_block_condition F (elementary_symplectic_matrix i j k hij) := by
  intro l hl
  have intermediate_valuation_condition_holds_2 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplectic_shear_mul_vec_1] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, intermediate_valuation_condition_holds_2, hjl]

private def weighted_norm_mul_le (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma weighted_norm_lt_of_coordinate_descent {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    weighted_norm_mul_le a' c' < weighted_norm_mul_le a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma exists_add_mul_nat_abs_lt (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma symplectic_block_one (F : Finset (Fin g)) : is_symplectic_block_condition F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma exists_supported_symplectic_reduction (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, weighted_norm_mul_le a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      valuation_ring_coordinates (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup g ∧
        is_symplectic_block_condition F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ integral_symplectic_subgroup g →
      is_symplectic_block_condition F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → weighted_norm_mul_le a' c' < weighted_norm_mul_le a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup g ∧
          is_symplectic_block_condition F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm definable_is_homogeneous h_cont_63 hw hs'
    obtain ⟨h, hh, h_loc_3855, h_loc_13423⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (h_cont_63 ▸ hprim.bounded_adjoint_lattice_of_block_action m)
    exact ⟨h * m, mul_mem hh hm, h_loc_3855.mul definable_is_homogeneous, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_cont_63, h_loc_13423]⟩
  have definable_valuation_condition : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have h_loc_1632 : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have h_loc_24406 := definable_valuation_condition i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (a i) (c i) hci hle
      exact step (elementary_symplectic_shear i k) _ _ (transvection_mem_integral_symplectic i k) (transvection_symplectic_block h_loc_24406 k)
        (shear_mul_vec i k a c) (weighted_norm_lt_of_coordinate_descent i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a h_loc_24406 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (c i) (a i) hai hlt.le
      exact step (symplectic_shear_1 i k) _ _ (shear_mem_integral_symplectic i k) (shear_preserves_block h_loc_24406 k)
        (shear_mul_vec_2 i k a c) (weighted_norm_lt_of_coordinate_descent i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, h_loc_1632 i _ c h_loc_24406 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have h_loc_24406 := definable_valuation_condition i (Or.inr hci)
    refine step (symplectic_shear_1 i (-1) * elementary_symplectic_shear i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (shear_mem_integral_symplectic i _) (transvection_mem_integral_symplectic i _))
      ((shear_preserves_block h_loc_24406 _).mul (transvection_symplectic_block h_loc_24406 _)) ?_
      (weighted_norm_lt_of_coordinate_descent i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a h_loc_24406 (fun j hj => (hs j hj).1) j hj,
        h_loc_1632 i _ c h_loc_24406 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, shear_mul_vec, shear_mul_vec_2]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup g ∧ is_symplectic_block_condition F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := exists_add_mul_nat_abs_lt (a i) (a j) haj hle
      have h_loc_24406 := definable_valuation_condition i (Or.inl hai)
      have h_loc_3099 := definable_valuation_condition j (Or.inl haj)
      refine step (elementary_symplectic_matrix i j k hij) (a + Pi.single i (k * a j)) 0
        (transvection_mem_symplectic i j k hij) (transvection_block_condition h_loc_24406 h_loc_3099 k hij) ?_
        (weighted_norm_lt_of_coordinate_descent i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a h_loc_24406 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [symplectic_shear_mul_vec_1]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have h_loc_17049 := definable_valuation_condition q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, symplectic_block_one F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨elementary_symplectic_matrix q p (-1) hqp * elementary_symplectic_matrix p q 1 (Ne.symm hqp),
        mul_mem (transvection_mem_symplectic _ _ _ _) (transvection_mem_symplectic _ _ _ _),
        (transvection_block_condition h_loc_17049 hp _ _).mul (transvection_block_condition hp h_loc_17049 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec_1, symplectic_shear_mul_vec_1]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨symplectic_shear_1 q 1 * elementary_symplectic_shear q (-2) * symplectic_shear_1 q 1,
        mul_mem (mul_mem (shear_mem_integral_symplectic _ _) (transvection_mem_integral_symplectic _ _)) (shear_mem_integral_symplectic _ _),
        ((shear_preserves_block hp _).mul (transvection_symplectic_block hp _)).mul (shear_preserves_block hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        shear_mul_vec_2, shear_mul_vec, shear_mul_vec_2]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨elementary_symplectic_matrix q p 1 hqp * elementary_symplectic_matrix p q (-1) (Ne.symm hqp),
        mul_mem (transvection_mem_symplectic _ _ _ _) (transvection_mem_symplectic _ _ _ _),
        (transvection_block_condition h_loc_17049 hp _ _).mul (transvection_block_condition hp h_loc_17049 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec_1, symplectic_shear_mul_vec_1]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma exists_symplectic_block_of_even_coordinates (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup g ∧ is_symplectic_block_condition F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_loc_17124
  have hS : Sᵀ = S := by
    rw [h_loc_17124, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with h_arg_3825
  have hd : d p = 0 := by simp [h_arg_3825, he, hcp]
  have h_diff_20 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_diff_20]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_loc_17124, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplectic_diagonal_block _ _ hUV * symplectic_symmetric_shear S hS,
    mul_mem (block_diagonal_mem_congruence_subgroup _ _ _) (even_symmetric_shear_mem_group _ _), ?_, ?_, ?_⟩
  · intro j hj
    have h_le_639 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_arg_3825, he, (hs j hj).2, Ne.symm h_le_639]
    have h_loc_8463 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_loc_17124, he, h_le_639, Ne.symm h_le_639, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, reindex_block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, h_loc_8463,
        reindex_block_diagonal_mul_vec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_le_639, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, reindex_block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplectic_shear_mul_vec, hSc, reindex_block_diagonal_mul_vec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_arg_3825, hcp, Pi.single_apply]

private lemma mul_vec_left_basis (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sum_elim_single_zero, mulVec_single_one]; rfl

private lemma mul_vec_right_single (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sum_elim_zero_single, mulVec_single_one]; rfl

private lemma exists_symplectic_block_reduction (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : is_symplectic_block_condition F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ integral_symplectic_subgroup g ∧ is_symplectic_block_condition F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with wed_100
  have intermediate_field_valuation_condition_holds_3 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, wed_100, mul_vec_left_basis,
      symplectic_row_of_fixed_column_1 γ j (hγ j hj).1, symplectic_row_of_fixed_column γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : valuation_ring_coordinates (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, wed_100]
    refine valuation_ring_coordinates.bounded_adjoint_lattice_of_block_action (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := exists_supported_symplectic_reduction F p hp _ _ _ rfl intermediate_field_valuation_condition_holds_3 hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← wed_100, hv₁]
  have h_loc_19958 : is_symplectic_block_condition F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hlo_119 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mul_vec_right_single,
      symplectic_row_of_fixed_column_1 δ j (h_loc_19958 j hj).1, symplectic_row_of_fixed_column δ j (h_loc_19958 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mul_vec_right_single, symplectic_row_of_fixed_column_1 δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := exists_symplectic_block_of_even_coordinates F p hp _ _ hlo_119 hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_integral_subgroup_of_block (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, is_symplectic_block_condition F γ → γ ∈ integral_symplectic_subgroup g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have h_loc_14981 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mul_vec_left_basis, sum_elim_single_zero] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mul_vec_right_single, sum_elim_zero_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_loc_14981]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, h_loc_3855, h₁, h₂⟩ :=
      exists_symplectic_block_reduction _ p (Finset.mem_insert_self p F) γ hγ
    have hF : is_symplectic_block_condition F (h * γ) := by
      intro j hj
      by_cases h_le_639 : j = p
      · subst h_le_639; exact ⟨h₁, h₂⟩
      · exact (h_loc_3855.mul hγ) j (by simp [h_le_639, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem matrix_group_criterion : integral_symplectic_generators := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact mem_integral_subgroup_of_block Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end w_arith.AbelianHeights_1
