module
public import P.RealFourMatrix_M50917

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def four_by_four_integer_matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma real_four_matrix_apply_1 (i k : Fin 4) :
    real_four_matrix i k = (four_by_four_integer_matrix i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [real_four_matrix, four_by_four_integer_matrix]

private lemma real_four_matrix_sum (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, real_four_matrix i k * (v k : ℝ) = ((∑ k, four_by_four_integer_matrix i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_four_matrix_apply_1]
  ring

private def theta_parity (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma parity_eq_sum_mod_two (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((theta_parity n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def theta_index_set : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def quadruple_transform (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, four_by_four_integer_matrix i k * n k j - (∑ k, n k j) % 2) / 2

private def permute_integer_coordinates (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, four_by_four_integer_matrix k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma matrix_mul_parity_lift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, four_by_four_integer_matrix i k * permute_integer_coordinates α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [permute_integer_coordinates, four_by_four_integer_matrix, Fin.sum_univ_four] <;> omega

private lemma parity_lift_of_even (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : theta_parity (permute_integer_coordinates α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, permute_integer_coordinates α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [permute_integer_coordinates, four_by_four_integer_matrix, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, permute_integer_coordinates α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma twice_component_add_parity (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * quadruple_transform n i j + (∑ k, n k j) % 2 = ∑ k, four_by_four_integer_matrix i k * n k j := by
  fin_cases i <;> simp [quadruple_transform, four_by_four_integer_matrix, Fin.sum_univ_four] <;> omega

private lemma even_column_sum (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, quadruple_transform n i j) := by
  rw [Int.even_iff]
  simp [quadruple_transform, four_by_four_integer_matrix, Fin.sum_univ_four]
  omega

private lemma integer_four_matrix_injective (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, four_by_four_integer_matrix i k * n k j = ∑ k, four_by_four_integer_matrix i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [four_by_four_integer_matrix, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma real_four_matrix_transform (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, real_four_matrix i k * (permute_integer_coordinates α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := real_four_matrix_sum (fun k => permute_integer_coordinates α m k j) i
  rw [h, matrix_mul_parity_lift α m hm]
  push_cast
  ring

private lemma real_four_matrix_sum_eq (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, real_four_matrix i k * (n k j : ℝ) =
      (quadruple_transform n i j : ℝ) + ((theta_parity n j : ℕ) : ℝ) / 2 := by
  have h := real_four_matrix_sum (fun k => n k j) i
  rw [h, ← twice_component_add_parity n i j,
    show ((theta_parity n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← parity_eq_sum_mod_two]; norm_cast]
  push_cast
  ring

private lemma real_four_matrix_injective (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, real_four_matrix i k * (n k j : ℝ) = ∑ k, real_four_matrix i k * (n' k j : ℝ)) :
    n = n' := by
  refine integer_four_matrix_injective n n' fun i j => ?_
  have e := h i j
  have hn := real_four_matrix_sum (fun k => n k j) i
  have hn' := real_four_matrix_sum (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma sum_binary_character (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have height_bound_prod := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at height_bound_prod
  simp_rw [hsplit]
  rw [← height_bound_prod]
  have h_loc_5629 : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [h_loc_5629]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma parity_filter_tsum (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, theta_index_set.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, sum_binary_character (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [theta_index_set, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma has_sum_parity_fiber (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if theta_parity n = α then
        F (fun i j => ∑ k, real_four_matrix i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, theta_index_set.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator theta_index_set).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : theta_index_set => permute_integer_coordinates α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := real_four_matrix_transform α m.1 m.2 i j
    rw [show permute_integer_coordinates α m.1 = permute_integer_coordinates α m'.1 from h,
      real_four_matrix_transform α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨quadruple_transform n, even_column_sum n⟩, ?_⟩
    refine real_four_matrix_injective _ _ fun i j => ?_
    rw [real_four_matrix_transform _ _ (even_column_sum n), real_four_matrix_sum_eq]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [parity_lift_of_even α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact real_four_matrix_transform α m.1 m.2 i j

theorem tsum_four_matrix_transform (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, real_four_matrix i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => has_sum_parity_fiber F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (parity_filter_tsum F α (hF α)).symm

end w_arith.AbelianHeights_1
