module

public import P.TendstoOfFlatValuationTransfer_M35571
public import P.MarkedResiduePairRelation_M04763
import P.FgAdjoinAndIsTranscendenceBasis_M13128

@[expose] public section

open Finset Filter

namespace Ari_102

namespace finite_index_family_2

theorem sum_fin_four_eq_iterated_sum {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def binary_sign_value (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) : ℤ :=
  ∑ h_loc_24030, ∑ i₂₃, ∑ h_arg_1193, ∑ h_arg_7429, (t.table 0 (z (marked_labels 0)) h_loc_24030 h_arg_1193 : ℤ) *
    (t.table 1 (z (marked_labels 1)) h_loc_24030 h_arg_7429 : ℤ) *
    (t.table 2 (z (marked_labels 2)) i₂₃ h_arg_7429 : ℤ) * (t.table 3 (z (marked_labels 3)) i₂₃ h_arg_1193 : ℤ)

theorem sign_table_value_eq_div (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) :
    t.value_1 (fun v => z (marked_labels v)) = binary_sign_value t z / 2 ^ t.h := by
  simp [BinarySignTable.value_1, binary_sign_value]

theorem binary_sign_value_abs_bound (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) :
    |(binary_sign_value t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := transcendental_curve_parameter_spec.FiniteSums.weight_abs_le_card_sq t.table fun v => z (marked_labels v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |binary_sign_value t z| ≤ _ at h
  calc |(binary_sign_value t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem marked_label_block_equiv (t : BinarySignTable u) : tensor_comparison (fun z => (binary_sign_value t z : ℚ))
    (eval_section_eq_edge_sum marked_label fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine tensor_comparison.tensor_of_local_factorization marked_labels
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [binary_sign_value, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (sum_fin_four_eq_iterated_sum (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (marked_labels 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (marked_labels 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (marked_labels 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (marked_labels 3)) b c : ℤ) : ℚ)).symm

theorem marked_weight_eq_plane_permutation (z : MarkedLabel → Fin (2 ^ u)) :
    marked_label_weight_1 _ z = plane_order_permutation u fun v => z (marked_labels v) := by
  unfold marked_label_weight_1 plane_order_permutation
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, marked_labels, eq_comm]) rfl rfl

theorem sum_abs_le_card_pow_mul {T : (MarkedLabel → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem binary_sign_table_expansion {J C₀ : ℕ} (hu : 2 ≤ u) (blo_104 : (J : ℝ) ≤ 2 ^ u)
    (h : finite_approximation_condition_1 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (t : Fin J → BinarySignTable u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (binary_sign_value (t j) z : ℚ)) ∧
        MatrixSplittingConditions L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, int_109⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have exi_138 : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (MarkedLabel → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (binary_sign_value (t j) z : ℚ)
  set Z' := fun z : MarkedLabel → Fin (2 ^ u) => 2 * (Z fun v => z (marked_labels v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((marked_label_weight_1 (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (marked_labels v)
    have hs : |∑ j, (t j).value_1 x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [sign_table_value_eq_div, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (binary_sign_value_abs_bound _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).value_1 x := by
      simp [D, x, sign_table_value_eq_div, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ plane_order_permutation u x ∧ (plane_order_permutation u x : ℝ) ≤ 1 := by
      unfold plane_order_permutation; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (int_109 x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', marked_weight_eq_plane_permutation, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, marked_label_weight_1 _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (sum_abs_le_card_pow_mul fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (sum_abs_le_card_pow_mul fun z => (key z).1).trans (exi_138 2 (by linarith)),
    (sum_abs_le_card_pow_mul fun z => (key z).2.2).trans (exi_138 4 h4)⟩⟩
  · show D + (marked_label_weight_1 _ - D - Z') + Z' = marked_label_weight_1 _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end finite_index_family_2

end Ari_102
