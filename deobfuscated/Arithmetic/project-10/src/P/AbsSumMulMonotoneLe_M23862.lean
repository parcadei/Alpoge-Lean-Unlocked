module

public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Finset

private noncomputable def integer_pair_weight (m : ℕ) (a A : ℤ) : ℝ :=
  (if A ≡ a [ZMOD m] then 1 else 0) - 1 / (m : ℝ)

private theorem abs_sum_residue_error_le_one {m : ℕ} (hm : 1 ≤ m) (a p q : ℤ) :
    |∑ A ∈ Icc p q, integer_pair_weight m a A| ≤ 1 := by
  unfold integer_pair_weight
  rcases lt_or_ge q p with hqp | hpq
  · simp [Icc_eq_empty_of_lt hqp]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hcard := Int.Ico_filter_modEq_card p (q + 1) hm' a
  rw [Ico_add_one_right_eq_Icc] at hcard
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hceil : ⌈((p : ℚ) - a) / m⌉ ≤ ⌈((q : ℚ) + 1 - a) / m⌉ :=
    Int.ceil_mono (by gcongr; linarith)
  have hN : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℤ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    rw [hcard]
    push_cast
    exact max_eq_left (sub_nonneg.2 hceil)
  have h_loc_21562 : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    exact_mod_cast hN
  have hlen : ((q : ℚ) + 1 - a) / m - ((p : ℚ) - a) / m = ((q : ℚ) + 1 - p) / m := by ring
  have hQ : |((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) - ((q : ℚ) + 1 - p) / m| ≤ 1 := by
    rw [h_loc_21562, abs_le]
    constructor <;> linarith [Int.le_ceil (((q : ℚ) + 1 - a) / m),
      Int.ceil_lt_add_one (((q : ℚ) + 1 - a) / m), Int.le_ceil (((p : ℚ) - a) / m),
      Int.ceil_lt_add_one (((p : ℚ) - a) / m)]
  have hR := (Rat.cast_le (K := ℝ)).2 hQ
  push_cast at hR
  have h_loc_16517 : ((q + 1 - p).toNat : ℝ) = (q : ℝ) + 1 - p := by
    have : ((q + 1 - p).toNat : ℤ) = q + 1 - p := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [sum_sub_distrib, sum_boole, sum_const, Int.card_Icc, nsmul_eq_mul]
  convert hR using 2
  rw [h_loc_16517]
  ring

private theorem abs_sum_mul_monotone_le {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hmono : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f A ≤ f B) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  rcases lt_or_ge r l with h_loc_14562 | hlr
  · simp only [Icc_eq_empty_of_lt h_loc_14562, sum_empty, abs_zero]
    linarith [hf l]
  have key : ∀ n, l ≤ n → n ≤ r →
      |∑ A ∈ Icc l n, f A * h A - f n * ∑ A ∈ Icc l n, h A| ≤ f n - f l := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      intro hnr
      have exists_square_parameter_configuration := sub_nonneg.2 (hmono n (n + 1) hn (by omega) hnr)
      have h_le_3601 := ih (by omega)
      have h_loc_1503 : |(f (n + 1) - f n) * ∑ A ∈ Icc l n, h A| ≤ f (n + 1) - f n := by
        rw [abs_mul, abs_of_nonneg exists_square_parameter_configuration]
        exact mul_le_of_le_one_right exists_square_parameter_configuration (hh l n)
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by rw [mem_Icc]; omega),
        sum_insert (by rw [mem_Icc]; omega)]
      rw [abs_le] at h_le_3601 h_loc_1503 ⊢
      constructor <;> linarith
  have hr := key r hlr le_rfl
  have product_index_transfer : |f r * ∑ A ∈ Icc l r, h A| ≤ f r := by
    rw [abs_mul, abs_of_nonneg (hf r).1]
    exact mul_le_of_le_one_right (hf r).1 (hh l r)
  rw [abs_le] at hr product_index_transfer ⊢
  constructor <;> linarith [hf l, hf r]

private theorem sum_icc_neg (F : ℤ → ℝ) (p q : ℤ) :
    ∑ A ∈ Icc p q, F (-A) = ∑ A ∈ Icc (-q) (-p), F A :=
  sum_nbij' (fun A ↦ -A) (fun A ↦ -A)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A _ ↦ neg_neg A) (fun A _ ↦ neg_neg A) fun _ _ ↦ rfl

private theorem abs_weighted_sum_le_twice_bound {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hanti : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f B ≤ f A) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  have hrefl := sum_icc_neg (fun A ↦ f A * h A) (-r) (-l)
  simp only [neg_neg] at hrefl
  rw [← hrefl]
  refine abs_sum_mul_monotone_le (f := fun A ↦ f (-A)) (h := fun A ↦ h (-A))
    (fun A ↦ hf (-A)) (fun p q ↦ ?_) fun A B hA hAB hB ↦
      hanti (-B) (-A) (by omega) (by omega) (by omega)
  simp only [sum_icc_neg h]
  exact hh _ _

theorem finite_residue_sum_estimate : prime_local_density := by
  intro g M c hg h_loc_1503 h_mem_1416 m hm a l r
  have hsum : ∑ A ∈ Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Icc l r, g A) / m =
      ∑ A ∈ Icc l r, g A * integer_pair_weight m a A := by
    rw [sum_filter, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ ↦ ?_
    unfold integer_pair_weight
    split_ifs <;> ring
  have hei_109 : (Icc l r).filter (· ≤ ⌊c⌋) = Icc l (min r ⌊c⌋) := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have h_loc_13721 : (Icc l r).filter (fun A ↦ ¬A ≤ ⌊c⌋) = Icc (max l (⌊c⌋ + 1)) r := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have hsplit : ∑ A ∈ Icc l r, g A * integer_pair_weight m a A =
      ∑ A ∈ Icc l (min r ⌊c⌋), g A * integer_pair_weight m a A +
        ∑ A ∈ Icc (max l (⌊c⌋ + 1)) r, g A * integer_pair_weight m a A := by
    rw [← sum_filter_add_sum_filter_not (Icc l r) (· ≤ ⌊c⌋), hei_109, h_loc_13721]
  have hh := abs_sum_residue_error_le_one hm a
  have h_lt_599 : ∀ A : ℤ, 0 ≤ g A ∧ g A ≤ M := fun A ↦ hg A
  have h1 := abs_sum_mul_monotone_le (f := fun A : ℤ ↦ g A) h_lt_599 hh
    (l := l) (r := min r ⌊c⌋) fun A B _ hAB hB ↦
      h_loc_1503 (Set.mem_Iic.2 (Int.le_floor.1 (by omega))) (Set.mem_Iic.2 (Int.le_floor.1 (by omega)))
        (by exact_mod_cast hAB)
  have h2 := abs_weighted_sum_le_twice_bound (f := fun A : ℤ ↦ g A) h_lt_599 hh
    (l := max l (⌊c⌋ + 1)) (r := r) fun A B hA hAB _ ↦
      h_mem_1416 (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le)
        (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le) (by exact_mod_cast hAB)
  rw [hsum, hsplit]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end Corollaries_1.ConductorCount_1
