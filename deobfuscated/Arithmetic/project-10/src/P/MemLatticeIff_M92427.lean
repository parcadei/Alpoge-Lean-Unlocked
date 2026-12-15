module
public import P.MatrixDeterminantCondition_M94055

@[expose] public section

open scoped BigOperators

namespace w_arith.exists_symplectic_action_with_shift.submodule_fg_of_finite_dimensional_containment

open w_arith.exists_symplectic_action_with_shift.Core

def congruence_lattice_1 {ι : Type} (y : ι → ℤ) (U : ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {v | ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w}
  add_mem' := by
    rintro _ _ ⟨s, w, rfl⟩ ⟨s', w', rfl⟩
    exact ⟨s + s', w + w', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, w, rfl⟩
    exact ⟨-s, -w, by rw [neg_smul, smul_neg, neg_add]⟩

theorem mem_lattice_iff {ι : Type} (y : ι → ℤ) (U : ℤ) (v : ι → ℤ) :
    v ∈ congruence_lattice_1 y U ↔ ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w :=
  Iff.rfl

theorem bounded_family_of_linear_independence {ι : Type} [Fintype ι] (y : ι → ℤ) (U B : ℕ)
    (hU : (B : ℤ) * ∑ i, |y i| < U)
    (hy : ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) :
    lattice_box_condition (congruence_lattice_1 y U) U B := by
  intro μ hμ h_loc_16134
  apply hy μ hμ
  have hmem : y ∈ congruence_lattice_1 y U := (mem_lattice_iff _ _ _).2 ⟨1, 0, by simp⟩
  refine Int.eq_zero_of_abs_lt_dvd (h_loc_16134 y hmem) ?_
  calc |∑ i, μ i * y i| ≤ ∑ i, |μ i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (B : ℤ) * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
    _ = (B : ℤ) * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ < U := hU

theorem sqrt_div_le_succ (M B : ℕ) (hB : 0 < B) : √((M : ℝ) / B) ≤ M + 1 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have adm_100 : (M : ℝ) / B ≤ ((M : ℝ) + 1) ^ 2 :=
    calc (M : ℝ) / B ≤ M := div_le_self hM hB1
      _ ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc √((M : ℝ) / B) ≤ √(((M : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt adm_100
    _ = M + 1 := Real.sqrt_sq (by positivity)

theorem matrix_determinant_condition_1 : determinant_power_bound := by
  intro hind ι _ _ y U B hB hU hy
  have h_loc_10578 : (0 : ℤ) < U :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)) hU
  have h_ne_zero_462 : 0 < U := by exact_mod_cast h_loc_10578
  obtain ⟨v, h_mem_2482, dif_105, hbound⟩ := hind ι (congruence_lattice_1 y U) U B h_ne_zero_462 hB
    (fun w => (mem_lattice_iff _ _ _).2 ⟨0, w, by simp⟩)
    (bounded_family_of_linear_independence y U B hU hy)
  choose s w' hlo_119 using fun b => (mem_lattice_iff _ _ _).1 (h_mem_2482 b)
  have h_loc_874 : ∀ b, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) = s b % U := fun b =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ h_loc_10578.ne')
  have hlo_102 : ∀ b i, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) * y i + (U : ℤ) * (s b / U * y i + w' b i) =
      v b i := by
    intro b i
    rw [h_loc_874 b, hlo_119 b]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * Int.mul_ediv_add_emod (s b) U
  refine ⟨fun b => (s b % (U : ℤ)).toNat, fun b i => s b / U * y i + w' b i, ?_, ?_, ?_, ?_⟩
  · intro b
    beta_reduce
    have h1 := h_loc_874 b
    have h2 := Int.emod_lt_of_pos (s b) h_loc_10578
    generalize s b % (U : ℤ) = r at h1 h2 ⊢
    omega
  · convert dif_105 using 2
    funext b i
    exact hlo_102 b i
  · intro b i
    beta_reduce
    rw [hlo_102 b i]
    exact hbound b i
  · intro b i
    beta_reduce
    have hk := hlo_102 b i
    have adj_101 : (0 : ℤ) ≤ ((s b % (U : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
    have hTU : ((s b % (U : ℤ)).toNat : ℤ) ≤ U := by
      rw [h_loc_874 b]; exact (Int.emod_lt_of_pos (s b) h_loc_10578).le
    generalize ((s b % (U : ℤ)).toNat : ℤ) = T at hk adj_101 hTU
    generalize s b / (U : ℤ) * y i + w' b i = W at hk ⊢
    have h_loc_3192 : (0 : ℝ) < U := by exact_mod_cast h_ne_zero_462
    have h_loc_16453 : (0 : ℝ) ≤ T := by exact_mod_cast adj_101
    have h_loc_23164 : (T : ℝ) ≤ U := by exact_mod_cast hTU
    have hWr : (U : ℝ) * W = v b i - T * y i := by
      have h : (U : ℤ) * W = v b i - T * y i := by linarith
      exact_mod_cast h
    have hsq := sqrt_div_le_succ (Fintype.card ι) B hB
    have h1 : (U : ℝ) * |(W : ℝ)| ≤ U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) :=
      calc (U : ℝ) * |(W : ℝ)| = |(U : ℝ) * W| := by rw [abs_mul, abs_of_pos h_loc_3192]
        _ = |(v b i : ℝ) - T * y i| := by rw [hWr]
        _ ≤ |(v b i : ℝ)| + |(T : ℝ) * y i| := abs_sub _ _
        _ = |(v b i : ℝ)| + T * |(y i : ℝ)| := by rw [abs_mul, abs_of_nonneg h_loc_16453]
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * √((Fintype.card ι : ℝ) / B)) + U * |(y i : ℝ)| :=
            add_le_add (hbound b i) (mul_le_mul_of_nonneg_right h_loc_23164 (abs_nonneg _))
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)) + U * |(y i : ℝ)| := by
            gcongr
        _ = U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) := by ring
    have h2 : |(W : ℝ)| ≤ |(y i : ℝ)| + ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have := le_of_mul_le_mul_left h1 h_loc_3192
      linarith
    exact_mod_cast h2

end w_arith.exists_symplectic_action_with_shift.submodule_fg_of_finite_dimensional_containment
