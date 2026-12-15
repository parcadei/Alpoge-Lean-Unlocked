import P.ModularPrimeCondition_M24672

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_residue_of_modular_witnesses

variable {n : ℕ} {σ B : Type}

theorem tail_sum_recursion (a : Fin n → ℝ≥0) (i : Fin n) : norm_kronecker_eq_mul a i = a i + norm_kronecker_eq_mul a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have wed_100 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [norm_kronecker_eq_mul, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem coordinate_zero_of_ge_length (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : norm_kronecker_eq_mul a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def paired_weight (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  norm_kronecker_eq_mul (fun j => a (top β, j)) l - norm_kronecker_eq_mul (fun j => a (bot β, j)) l

def filtration_sum_translate [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem filtration_sum_translate_top (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : filtration_sum_translate top bot a (top β, i) = paired_weight top bot a β i := by
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [coordinate_pair_weight]
  · rintro ⟨β', j⟩ _ eva_108
    simp only [coordinate_pair_weight]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact eva_108 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem filtration_sum_translate_bot (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : filtration_sum_translate top bot a (bot β, i) = paired_weight top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_loc_5629 : ∀ x : B × Fin n, paired_weight top bot a x.1 x.2 * coordinate_pair_weight (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then paired_weight top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [coordinate_pair_weight]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_loc_5629]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ eva_108
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact eva_108 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, paired_weight, coordinate_zero_of_ge_length _ (by omega), coordinate_zero_of_ge_length _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem translate_zero_off_rows (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : filtration_sum_translate top bot a (r, i) = 0 := by
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [coordinate_pair_weight]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem adjacent_norm_difference_le {x y : Fin n → ℝ≥0} (hI : weight_vector_condition x y) (i : Fin n) :
    norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i ≤ x i ∧ x i - (norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) ∧
    norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) ≤ y i ∧
    y i - (norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1)) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_loc_21736, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := tail_sum_recursion x i
  have hy := tail_sum_recursion y i
  have r1 : ((norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i : ℝ≥0) : ℝ) = norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i := NNReal.coe_sub h1
  have r2 : ((norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_loc_21736
  have add_le_mul_add_div : ((norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (norm_kronecker_eq_mul x i : ℝ) = x i + norm_kronecker_eq_mul x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (norm_kronecker_eq_mul y i : ℝ) = y i + norm_kronecker_eq_mul y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_loc_24669 : (norm_kronecker_eq_mul x ((i : ℕ) + 1) : ℝ) ≤ norm_kronecker_eq_mul y i := NNReal.coe_le_coe.mpr h3
  have h_loc_7385 : (norm_kronecker_eq_mul y ((i : ℕ) + 1) : ℝ) ≤ norm_kronecker_eq_mul x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_loc_21736
  have l1 : norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have exi_119 : norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, exi_119, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, add_le_mul_add_div]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub exi_119, r2, add_le_mul_add_div]; linarith

theorem filtration_translate_le (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, weight_vector_condition (fun i => a (top β, i)) fun i => a (bot β, i)) : filtration_sum_translate top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [filtration_sum_translate_top top bot hinj]
      exact (adjacent_norm_difference_le (hI β) i).1
    · rw [filtration_sum_translate_bot top bot hinj]
      exact (adjacent_norm_difference_le (hI β) i).2.2.1
  · push Not at h
    rw [translate_zero_off_rows top bot a r h]
    simp

theorem residual_top_eq_bottom (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, weight_vector_condition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - filtration_sum_translate top bot a) (top β, i) = (a - filtration_sum_translate top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, filtration_sum_translate_top top bot hinj, filtration_sum_translate_bot top bot hinj]
  exact (adjacent_norm_difference_le (hI β) i).2.1.trans (adjacent_norm_difference_le (hI β) i).2.2.2.symm

end prime_residue_of_modular_witnesses

open prime_residue_of_modular_witnesses

theorem modular_prime_criterion_2 : prime_residue_of_modular_witnesses := by
  intro h_arg_10671 h_le_891 h_loc_11661 h_arg_9910 h_subset_44 h_arg_685 h_arg_12723 h_loc_12139 h_loc_4797 p _ _ W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107 h_le_6360
  refine h_arg_10671 p W n ξ κ ζ hne_107 (h_le_891 p W n ξ κ ζ hne_107 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have bounded_field_representation_one : ∀ x : B × Fin n, ∃ c, WeightedRowPairData ξ κ Z w top bot N s a
      (paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have eva_108 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_arg_12723 h_loc_4797 p W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107
      (h_arg_685 h_loc_4797 h_loc_12139 p W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107 h_le_6360) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)) (Finset.univ.image fun v => ((N v : witt_vector_ring p).coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)))
      eva_108 hU hF
    exact ⟨_, h_subset_44 p W n ξ κ ζ hne_107 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using bounded_field_representation_one
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, WeightedRowPairData ξ κ Z w top bot N s a
      (∑ x ∈ S, paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2 + (a - filtration_sum_translate top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_arg_9910 p W n ξ κ ζ hne_107 Z w top bot k N s a _ hU hF hinj (residual_top_eq_bottom top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_loc_11661 p W n ξ κ ζ hne_107 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← filtration_sum_translate, add_tsub_cancel_of_le (filtration_translate_le top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
