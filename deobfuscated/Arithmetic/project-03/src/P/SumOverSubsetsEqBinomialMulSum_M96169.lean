module
public import P.DerivationEmbeddingInvariance_M08333

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open Finset

theorem card_subsets_containing_eq_choose {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h_mem_1598 : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [h_mem_1598, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have h_loc_1265 : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have h_le_2527 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert h_loc_1265, erase_insert h_le_2527] using this

theorem sum_subset_index_embedding {n p : ℕ} (φ : Fin n → ℝ) (S : integral_coordinate_index n p) :
    ∑ a : Fin p, φ (subset_index_embedding n p (subsets_equiv_fin_choose n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : subset_index_embedding n p (subsets_equiv_fin_choose n p S) = S.1.orderEmbOfFin S.2 := by
    simp [subset_index_embedding]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_over_subsets_eq_binomial_mul_sum {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (subset_index_embedding n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (subsets_equiv_fin_choose n p).sum_comp]
  simp_rw [sum_subset_index_embedding]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, card_subsets_containing_eq_choose hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem add_le_apply_add {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := add_le_apply_add f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem order_emb_of_fin_add_card_le {n p : ℕ} (J : Finset (Fin n)) (blo_104 : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin blo_104 a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin blo_104 b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin blo_104).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := add_le_apply_add _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin blo_104 ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem subset_product_of_small_index {n k p : ℕ} (hkp : k + p = n) (val_151 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (eq_zero_of_rat_mul_integral : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (blo_104 : J.card = p) (h_loc_14297 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin blo_104 a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin blo_104 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, h_loc_702, hik⟩ := h_loc_14297
    have hz : J.orderEmbOfFin blo_104 0 = J.min' ⟨i, h_loc_702⟩ :=
      orderEmbOfFin_zero blo_104 (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i h_loc_702
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin blo_104 a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => eq_zero_of_rat_mul_integral _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := order_emb_of_fin_add_card_le J blo_104 a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin blo_104 a.succ) := prod_nonneg fun a _ => eq_zero_of_rat_mul_integral _
  rw [← hk]
  calc f (J.orderEmbOfFin blo_104 0) * (∏ a : Fin q, f (J.orderEmbOfFin blo_104 a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact eq_zero_of_rat_mul_integral _
        · exact eq_zero_of_rat_mul_integral _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem subset_index_embedding_injective (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (subset_index_embedding n s I) := by
  unfold subset_index_embedding
  exact (Finset.orderEmbOfFin _ _).injective

theorem two_le_choose_complement {n k : ℕ} (hk : k < n) (val_151 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem choose_mul_factorial_le_factorial {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem factorial_growth_bound_2 (n d C₃ h_arg_1109 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * h_arg_1109 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + h_arg_1109 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + h_arg_1109 + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg h_arg_1109 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + h_arg_1109 + 1
  set map_polynomial_family_comp : ℝ := (d : ℝ) + 1
  set admissible_weight_valuation_bound_1 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * map_polynomial_family_comp * admissible_weight_valuation_bound_1
  have hcb : 1 ≤ cc * map_polynomial_family_comp := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ map_polynomial_family_comp * admissible_weight_valuation_bound_1 := one_le_mul_of_one_le_of_one_le hb hf
  have h_loc_3705 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have one_sub_commutes_ad : cc ≤ Q := by
    have : cc * 1 ≤ cc * (map_polynomial_family_comp * admissible_weight_valuation_bound_1) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : admissible_weight_valuation_bound_1 ≤ Q := by
    have : 1 * admissible_weight_valuation_bound_1 ≤ (cc * map_polynomial_family_comp) * admissible_weight_valuation_bound_1 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have h_le_903 : map_polynomial_family_comp * admissible_weight_valuation_bound_1 ≤ Q := by
    have : 1 * (map_polynomial_family_comp * admissible_weight_valuation_bound_1) ≤ cc * (map_polynomial_family_comp * admissible_weight_valuation_bound_1) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : map_polynomial_family_comp ≤ Q := by
    have : map_polynomial_family_comp * 1 ≤ map_polynomial_family_comp * admissible_weight_valuation_bound_1 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left one_sub_commutes_ad form_nonneg_of_mem
  have a2 : (n : ℝ) * (map_polynomial_family_comp * admissible_weight_valuation_bound_1) ≤ n * Q := mul_le_mul_of_nonneg_left h_le_903 form_nonneg_of_mem
  have a3 : (n : ℝ) ^ 2 * map_polynomial_family_comp ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have le_one_sub_inv_mul : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h_loc_3705 (by linarith)
  have iterate_two_pow_le_ack : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have iterate_ack_le_higher_ack : (n : ℝ) * map_polynomial_family_comp * (n.factorial + n) = n * (map_polynomial_family_comp * admissible_weight_valuation_bound_1) - n * map_polynomial_family_comp + n ^ 2 * map_polynomial_family_comp := by
    simp only [admissible_weight_valuation_bound_1]; ring
  have a7 : (0 : ℝ) ≤ n * map_polynomial_family_comp := by positivity
  have iterate_ack_six_le_ack_eight : cc * (n + 2) ^ 2 * map_polynomial_family_comp * admissible_weight_valuation_bound_1 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [iterate_ack_six_le_ack_eight]
  nlinarith

end w_arith.Roth_1.Subspace_1
