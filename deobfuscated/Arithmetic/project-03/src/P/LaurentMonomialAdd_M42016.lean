import P.SkolemPeriod_M40951

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

private theorem laurent_monomial_add {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : laurent_monomial x (v + w) = laurent_monomial x v * laurent_monomial x w := by
  simp only [laurent_monomial, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem laurent_monomial_single {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    laurent_monomial x (Pi.single j k) = x j ^ k := by
  unfold laurent_monomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def integer_polynomial_value (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def encode_exponent {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, integer_polynomial_value D (v j)

private def integer_vector_weight_2 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def integer_vector_weight {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  encode_exponent D v * (s + 1) + integer_vector_weight_2 D v

private theorem integer_polynomial_value_nonneg (D : ℕ) (t : ℤ) : 0 ≤ integer_polynomial_value D t := le_max_left _ _

private theorem encode_exponent_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ encode_exponent D v :=
  Finset.sum_nonneg fun j _ => integer_polynomial_value_nonneg D (v j)

private theorem integer_vector_weight_le {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : integer_vector_weight_2 D v ≤ s := by
  unfold integer_vector_weight_2
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem vector_weight_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ integer_vector_weight D v := by
  unfold integer_vector_weight integer_vector_weight_2
  have := encode_exponent_nonneg D v
  positivity

private theorem encoded_exponent_le {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, integer_polynomial_value D (w l) ≤ integer_polynomial_value D (v l) + b - if l = j then a else 0) :
    encode_exponent D w ≤ encode_exponent D v + s * b - a := by
  unfold encode_exponent
  calc ∑ l, integer_polynomial_value D (w l) ≤ ∑ l, (integer_polynomial_value D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem weight_lt_of_encode_lt {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : encode_exponent D w + 1 ≤ encode_exponent D v) : integer_vector_weight D w < integer_vector_weight D v := by
  unfold integer_vector_weight
  have h1 := integer_vector_weight_le D w
  have h2 : 0 ≤ integer_vector_weight_2 D v := by unfold integer_vector_weight_2; positivity
  have h3 : encode_exponent D w * (s + 1) ≤ (encode_exponent D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem value_sub_twice_le (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    integer_polynomial_value D (t + -(2 * D : ℤ)) ≤ integer_polynomial_value D t + 0 - 0 := by
  unfold integer_polynomial_value
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem value_sub_twice_le_pred (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    integer_polynomial_value D (t + -(2 * D : ℤ)) ≤ integer_polynomial_value D t + 0 - 1 := by
  unfold integer_polynomial_value
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem value_add_twice_le (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    integer_polynomial_value D (t + (2 * D : ℤ)) ≤ integer_polynomial_value D t + 0 - 0 := by
  unfold integer_polynomial_value
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem value_add_twice_le_pred (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    integer_polynomial_value D (t + (2 * D : ℤ)) ≤ integer_polynomial_value D t + 0 - 1 := by
  unfold integer_polynomial_value
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem value_sub_add_error_le (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    integer_polynomial_value D (t + -(D : ℤ) + f) ≤ integer_polynomial_value D t + 2 * D₀ - D := by
  unfold integer_polynomial_value
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem value_add_add_error_le (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    integer_polynomial_value D (t + (D : ℤ) + f) ≤ integer_polynomial_value D t + 2 * D₀ - D := by
  unfold integer_polynomial_value
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem integer_polynomial_value_add_le (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    integer_polynomial_value D (t + f) ≤ integer_polynomial_value D t + 2 * D₀ - 0 := by
  unfold integer_polynomial_value
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem weight_sub_single_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    integer_vector_weight D (v + Pi.single j (-(2 * D : ℤ))) < integer_vector_weight D v := by
  by_cases h_le_8549 : 2 * (D : ℤ) ≤ v j
  · apply weight_lt_of_encode_lt
    have := encoded_exponent_le D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using value_sub_twice_le_pred D (v l) hD h_le_8549
      · simp [hl])
    linarith
  · have hΦ := encoded_exponent_le D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using value_sub_twice_le D (v l) hj
      · simp [hl])
    have hout : integer_vector_weight_2 D (v + Pi.single j (-(2 * D : ℤ))) < integer_vector_weight_2 D v := by
      unfold integer_vector_weight_2
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold integer_vector_weight
    have : encode_exponent D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ encode_exponent D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem weight_add_single_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    integer_vector_weight D (v + Pi.single j (2 * D : ℤ)) < integer_vector_weight D v := by
  by_cases h_le_8549 : v j < -(2 * D : ℤ)
  · apply weight_lt_of_encode_lt
    have := encoded_exponent_le D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using value_add_twice_le_pred D (v l) hD h_le_8549
      · simp [hl])
    linarith
  · have hΦ := encoded_exponent_le D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using value_add_twice_le D (v l) hj
      · simp [hl])
    have hout : integer_vector_weight_2 D (v + Pi.single j (2 * D : ℤ)) < integer_vector_weight_2 D v := by
      unfold integer_vector_weight_2
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold integer_vector_weight
    have : encode_exponent D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ encode_exponent D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem weight_sub_single_add_error_lt {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    integer_vector_weight D (v + Pi.single j (-(D : ℤ)) + f) < integer_vector_weight D v := by
  apply weight_lt_of_encode_lt
  have := encoded_exponent_le D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using value_sub_add_error_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using integer_polynomial_value_add_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem weight_add_single_add_error_lt {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    integer_vector_weight D (v + Pi.single j (D : ℤ) + f) < integer_vector_weight D v := by
  apply weight_lt_of_encode_lt
  have := encoded_exponent_le D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using value_add_add_error_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using integer_polynomial_value_add_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem perturbed_weight_lt_cutoff {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * positivity_threshold s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    integer_vector_weight (positivity_threshold s D₀) (exponent_of_fin (positivity_threshold s D₀) a + f) <
      (positivity_cutoff s D₀ : ℤ) := by
  have hD : ((positivity_threshold s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [positivity_threshold]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, integer_polynomial_value (positivity_threshold s D₀) ((exponent_of_fin (positivity_threshold s D₀) a + f) l) ≤
      (positivity_threshold s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, exponent_of_fin, integer_polynomial_value]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (positivity_threshold s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : encode_exponent (positivity_threshold s D₀) (exponent_of_fin (positivity_threshold s D₀) a + f) ≤
      s * ((positivity_threshold s D₀ : ℤ) + 2 * D₀) := by
    unfold encode_exponent
    calc _ ≤ ∑ _l : Fin s, ((positivity_threshold s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => exists_ad_nilpotent_eigenvector_of_row_pairings l
      _ = _ := by simp
  have hout := integer_vector_weight_le (positivity_threshold s D₀) (exponent_of_fin (positivity_threshold s D₀) a + f)
  unfold integer_vector_weight
  have hmul : encode_exponent (positivity_threshold s D₀) (exponent_of_fin (positivity_threshold s D₀) a + f) * (s + 1) ≤
      s * ((positivity_threshold s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [positivity_cutoff]
  push_cast
  nlinarith

private def bounded_exponent_digits {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (wed_100 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := wed_100 j; omega⟩

private theorem exponent_of_fin_inverse {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (wed_100 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : exponent_of_fin D (bounded_exponent_digits D v wed_100) = v := by
  funext j
  have := wed_100 j
  simp only [exponent_of_fin, bounded_exponent_digits]
  omega

def bounded_exponent_recursion {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → R[X]
  | 0, _ => 0
  | n + 1, v =>
    if wed_100 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (bounded_exponent_digits D v wed_100) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      bounded_exponent_recursion D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : R) * c i) * X *
          bounded_exponent_recursion D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      bounded_exponent_recursion D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : R) * c i) * X *
          bounded_exponent_recursion D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem eval_linear_correction_sum {R : Type} [CommRing R] {m : ℕ} {β : Type} [Fintype β]
    (σ : R →+* ℂ) (u : ℂ) (P : β → R[X]) (Q : Fin m → β → R[X]) (a : Fin m → R) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem bounded_exponent_eval {R : Type} [CommRing R] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : R →+* ℂ) (c : Fin m → R) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * laurent_monomial x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), integer_vector_weight D v < n →
      ∑ b, (bounded_exponent_recursion D c e n v b).eval₂ σ u * laurent_monomial x (exponent_of_fin D b) =
        laurent_monomial x v := by
  intro n
  induction n with
  | zero =>
    intro v wed_100
    have := vector_weight_nonneg D v
    push_cast at wed_100
    omega
  | succ n ih =>
    intro v wed_100
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have h_loc_21870 : integer_vector_weight D v ≤ n := by push_cast at wed_100; omega
    rw [bounded_exponent_recursion]
    split_ifs with combine_arithmetic_bounds hu hd
    · rw [Finset.sum_eq_single (bounded_exponent_digits D v combine_arithmetic_bounds)]
      · simp [exponent_of_fin_inverse]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [eval_linear_correction_sum]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have h_loc_3471 := weight_sub_single_lt D hD1 v j hj
      have h_le_8100 := fun i => weight_sub_single_add_error_lt D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_loc_3471 h_loc_21870)]
      have h_loc_2874 := fun i => ih _ (lt_of_lt_of_le (h_le_8100 i) h_loc_21870)
      simp only [h_loc_2874]
      have hP : laurent_monomial x v =
          laurent_monomial x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : laurent_monomial x (v + Pi.single j (-(2 * D : ℤ))) =
          laurent_monomial x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * laurent_monomial x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [laurent_monomial_add hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [eval_linear_correction_sum]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have h_loc_3471 := weight_add_single_lt D hD1 v j hj
      have h_le_8100 := fun i => weight_add_single_add_error_lt D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_loc_3471 h_loc_21870)]
      have h_loc_2874 := fun i => ih _ (lt_of_lt_of_le (h_le_8100 i) h_loc_21870)
      simp only [h_loc_2874]
      have hP : laurent_monomial x v =
          laurent_monomial x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : laurent_monomial x (v + Pi.single j (2 * D : ℤ)) =
          laurent_monomial x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * laurent_monomial x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [laurent_monomial_add hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply combine_arithmetic_bounds
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem nat_degree_linear_correction_le {R : Type} [CommRing R] {m : ℕ} (n : ℕ) (P : R[X])
    (Q : Fin m → R[X]) (a : Fin m → R) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h2 := hQ i
  omega

private theorem recursion_degree_bound {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (bounded_exponent_recursion D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [bounded_exponent_recursion]
  | succ n ih =>
    intro v b
    rw [bounded_exponent_recursion]
    split_ifs with combine_arithmetic_bounds hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact nat_degree_linear_correction_le n _ _ _ (ih _ _) fun i => ih _ _
    · exact nat_degree_linear_correction_le n _ _ _ (ih _ _) fun i => ih _ _
    · simp


def exponent_polynomial_matrix {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    Matrix (Fin s → Fin (2 * positivity_threshold s D₀)) (Fin s → Fin (2 * positivity_threshold s D₀)) R[X] :=
  fun a b => ∑ i, C (c i) * bounded_exponent_recursion (positivity_threshold s D₀) c e (positivity_cutoff s D₀)
    (exponent_of_fin (positivity_threshold s D₀) a + e i) b

theorem nat_degree_exponent_matrix_le {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (a b : Fin s → Fin (2 * positivity_threshold s D₀)) :
    (exponent_polynomial_matrix D₀ c e a b).natDegree ≤ positivity_cutoff s D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (recursion_degree_bound _ _ _ _ _ _)

theorem laurent_power_relation {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ) (u : ℂ) (x : Fin s → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (positivity_threshold s D₀ : ℤ) - x j ^ (-(positivity_threshold s D₀ : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * laurent_monomial x (e i))
    (a : Fin s → Fin (2 * positivity_threshold s D₀)) :
    ∑ b, (exponent_polynomial_matrix D₀ c e a b).eval₂ σ u * laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) b) =
      laurent_polynomial_eval (fun i => σ (c i)) e x * laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) a) := by
  have hD : ((positivity_threshold s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [positivity_threshold]
  simp only [exponent_polynomial_matrix, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hi : ∀ i, ∑ b, (bounded_exponent_recursion (positivity_threshold s D₀) c e (positivity_cutoff s D₀)
      (exponent_of_fin (positivity_threshold s D₀) a + e i) b).eval₂ σ u *
        laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) b) =
      laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) a + e i) := fun i =>
    bounded_exponent_eval (positivity_threshold s D₀) D₀ hD σ c e he u x hx hrel _ _
      (perturbed_weight_lt_cutoff D₀ a (e i) (he i))
  simp only [hi]
  unfold laurent_polynomial_eval
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [laurent_monomial_add hx]; ring

theorem map_exponent_recursion {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)),
      (bounded_exponent_recursion D c e n v b).map f = bounded_exponent_recursion D (fun i => f (c i)) e n v b := by
  intro n
  induction n with
  | zero => intro v b; simp [bounded_exponent_recursion]
  | succ n ih =>
    intro v b
    rw [bounded_exponent_recursion, bounded_exponent_recursion]
    split_ifs with combine_arithmetic_bounds hu hd
    · rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · simp

theorem map_exponent_polynomial_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    (exponent_polynomial_matrix D₀ c e).map (Polynomial.map f) = exponent_polynomial_matrix D₀ (fun i => f (c i)) e := by
  ext a b : 1
  simp only [Matrix.map_apply, exponent_polynomial_matrix, Polynomial.map_sum, Polynomial.map_mul, map_C,
    map_exponent_recursion]

end w_arith.Roth_1.Positivity_1
