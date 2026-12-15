module

public import P.TendstoOfFlatValuationTransfer_M35571
public import P.MarkedResiduePairRelation_M04763

@[expose] public section

open Finset Filter

namespace Ari_102

namespace finite_index_family_2

theorem sum_fin_four_eq_iterated_sum {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def binary_sign_value (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) : ℤ :=
  ∑ h_loc_24030, ∑ i₂₃, ∑ h_arg_1193, ∑ h_arg_7429, (t.table 0 (z (marked_labels 0)) h_loc_24030 h_arg_1193 : ℤ) * (t.table 1 (z (marked_labels 1)) h_loc_24030 h_arg_7429 : ℤ) *
    (t.table 2 (z (marked_labels 2)) i₂₃ h_arg_7429 : ℤ) * (t.table 3 (z (marked_labels 3)) i₂₃ h_arg_1193 : ℤ)

theorem sign_table_value_eq_div (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) :
    t.value_1 (fun v => z (marked_labels v)) = binary_sign_value t z / 2 ^ t.h := by
  simp [BinarySignTable.value_1, binary_sign_value]

theorem binary_sign_value_abs_bound (t : BinarySignTable u) (z : MarkedLabel → Fin (2 ^ u)) : |(binary_sign_value t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [binary_sign_value, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem marked_label_block_equiv (t : BinarySignTable u) : tensor_comparison (fun z => (binary_sign_value t z : ℚ))
    (eval_section_eq_edge_sum marked_label fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine tensor_comparison.tensor_of_local_factorization marked_labels (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [binary_sign_value, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sum_fin_four_eq_iterated_sum (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem marked_weight_eq_plane_permutation (z : MarkedLabel → Fin (2 ^ u)) : marked_label_weight_1 _ z = plane_order_permutation u fun v => z (marked_labels v) := by
  rw [marked_label_weight_1, plane_order_permutation, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [marked_labels, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem sum_abs_le_card_pow_mul {T : (MarkedLabel → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem binary_sign_table_expansion {J C₀ : ℕ} (hu : 2 ≤ u) (blo_104 : (J : ℝ) ≤ 2 ^ u)
    (h : finite_approximation_condition_1 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (t : Fin J → BinarySignTable u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (binary_sign_value (t j) z : ℚ)) ∧
        MatrixSplittingConditions L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, int_109⟩ := h
  set D : (MarkedLabel → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (binary_sign_value (t j) z : ℚ) with hD
  set Z' : (MarkedLabel → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (marked_labels v) with hZ'
  have h_loc_17076 : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).value_1 fun v => z (marked_labels v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sign_table_value_eq_div, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have bounded_field_representation_one : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((marked_label_weight_1 (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := int_109 fun v => z (marked_labels v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, h_loc_17076, hZ', marked_weight_eq_plane_permutation]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have h_le_3096 : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).value_1 fun v => z (marked_labels v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [sign_table_value_eq_div, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (bounded_field_representation_one _)).trans (binary_sign_value_abs_bound _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [h_loc_17076, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have h_le_6929 : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (h_le_3096 z)
    have h3 : |(marked_label_weight_1 _ z : ℝ)| ≤ 1 := by
      unfold marked_label_weight_1
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (bounded_field_representation_one _)
    have abv_100 : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h_loc_9582 : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, marked_label_weight_1 _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sum_abs_le_card_pow_mul hE).trans ?_,
    div_le_self zero_le_one (bounded_field_representation_one _), bounded_field_representation_one _, (sum_abs_le_card_pow_mul h_le_3096).trans (le_trans (by gcongr; norm_num) h_loc_9582),
    (sum_abs_le_card_pow_mul h_le_6929).trans h_loc_9582⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end finite_index_family_2

end Ari_102
