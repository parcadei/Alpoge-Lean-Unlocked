import P.IntegralMatrixWitness_M04338
import P.MulMemWeightFiltrationAdd_M22549

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial Finset

private theorem weighted_sum_le_fourth_power (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤ (d + a + c + ∑ i, Γ i + 2) ^ 4 := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ 4 := by
      have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
          (b + 2) ^ 4 := by ring
      omega

theorem quartic_arithmetic_bound : ArithmeticPolynomials.bounded_weight_filtration_recurrence fun b => (b + 2) ^ 4 := by
  intro d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c, weighted_sum_le_fourth_power d a c Γ, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg szp_100 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : IntegralPolynomialModel.polynomial_coordinate_index K n ι, y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → IntegralPolynomialModel.polynomial_coordinate_index K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have h_loc_13235 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have h_loc_281 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    height_bound_with_error.is_adapted_family.prod_mem_weight_filtration _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono
        (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 i).2.1) (a + Γ
            i)) (h_loc_281 i))
        (Nat.add_le_add (Nat.mul_one _).le (h_loc_13235 i))
    · exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have bra_100 : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have h_loc_16142 : ∀ j' : ℕ, F j' ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ hg) (height_bound_with_error.is_adapted_family.prod_mem_weight_filtration univ _ _
        fun i _ => hfac j' i)
  refine ⟨height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (h_loc_16142 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have h_loc_23063 : B j j = h j ^ a := by rw [hB]; simp
  have h_loc_7494 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have h_exists_12 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have h_le_4490 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_loc_23063, hR]; ring
  have h_loc_18682 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_loc_7494, hR, prod_congr rfl h_exists_12]; ring
  have h_loc_12037 : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have h_mem_1190 : R ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono
      (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ hg) (height_bound_with_error.is_adapted_family.prod_mem_weight_filtration _ _ _
          fun i _ => hfac j i)) (by omega)
  have h_loc_23711 : W ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (h_loc_281 j) ((h_loc_13235 j).trans (le_trans (Nat.le_add_left _ _)
        (he j)))
  have hxm : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.1) (u _ (szp_100 j).1))
      (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.2.1) (u _ (szp_100 j).2.2.2.2.1))
  have h_le_7064 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_loc_15221 : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_loc_20356 : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (szp_100 j).2.2.2.2.2))
  have h_mem_1883 : R * h j ^ a ∈ T := by
    rw [← h_le_4490]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h_loc_24468 := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_loc_18682]; linear_combination (-(R * W)) * h_loc_24468
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_loc_20356 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weight_filtration_1 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have nonnegative_scale_3 := mem_range.1 hi
      exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono
        (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 j).2.1) i)
            (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration hxm _))
        (by omega)
    exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add
        (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add h_mem_1190 h_loc_23711) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : IntegralPolynomialModel.polynomial_coordinate_index K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.2.1) (u _ (szp_100 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_mem_1883 ?_
      exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add
          (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add h_loc_23711
        (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 j).2.2.1) _)) (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u
            _ (szp_100 j).1) r))
        (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← h_loc_12037]
      refine Submodule.mul_mem_mul h_loc_15221 ?_
      have h_loc_3150 : t j * h j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.1) (u _ (szp_100 j).1)
      exact height_bound_with_error.is_adapted_family.mem_weight_filtration_mul_mono (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add
          (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add (height_bound_with_error.is_adapted_family.mul_mem_weight_filtration_add h_mem_1190
        (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration h_loc_3150 m)) (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100
            j).2.2.2.1) s))
        (height_bound_with_error.is_adapted_family.pow_mem_weight_filtration (u _ (szp_100 j).2.2.2.2.1) _)) (by omega)

private theorem mul_pow_le_growth_bound (A b e : ℕ) (he : e ≤ 100) : (b + 2) ^ e ≤ power_growth_bound A b := by
  unfold power_growth_bound
  have h_loc_18083 : 100 ≤ (A + 10) ^ 2 := by
    simpa using Nat.pow_le_pow_left (show 10 ≤ A + 10 by omega) 2
  calc (b + 2) ^ e ≤ (A + b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (A + b + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (he.trans h_loc_18083)

private theorem pow_le_generator_step {A : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep A G G') (b e : ℕ) (he : e ≤ 100) :
    (b + 2) ^ e ≤ G' b := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := h
  have hb : b ≤ G b := by
    have := (mul_pow_le_growth_bound A b 1 (by norm_num)).trans (h_le_3110 b)
    rw [pow_one] at this
    omega
  calc (b + 2) ^ e ≤ G^[1] b := (mul_pow_le_growth_bound A b e he).trans (h_le_3110 b)
    _ ≤ G^[9] b := hmono.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := exists_strip_exp_power b

theorem degree_product_le_growth_1 {A : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep A G G')
    (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine le_trans ?_ (pow_le_generator_step h S 5 (by norm_num))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ (S + 2) ^ 5 := by ring_nf; omega

theorem combined_degree_le_growth {A : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep A G G')
    (d N n k a a' κ E s self_pairing_eq_one_of_not_isomorphic : ℕ) (h_ne_93 : self_pairing_eq_one_of_not_isomorphic ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + self_pairing_eq_one_of_not_isomorphic ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  set T := d + N + n + k + a + a' + κ + E + s
  refine le_trans ?_ (pow_le_generator_step h T 21 (by norm_num))
  have hd : d ≤ T + 2 := by omega
  have hN : N ≤ T + 2 := by omega
  have hn : n ≤ T + 2 := by omega
  have hk : k ≤ T + 2 := by omega
  have ha : a ≤ T + 2 := by omega
  have ha' : a' ≤ T + 2 := by omega
  have hκ : κ ≤ T + 2 := by omega
  have hE : E ≤ T + 2 := by omega
  have hs : s ≤ T + 2 := by omega
  have hY : d + a' + (d * (E + E * N) + κ + 1) + s + 2 ≤ 4 * (T + 2) ^ 3 := by
    calc d + a' + (d * (E + E * N) + κ + 1) + s + 2
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) + 2 := by gcongr
      _ ≤ 4 * (T + 2) ^ 3 := by ring_nf; omega
  have h_loc_663 : self_pairing_eq_one_of_not_isomorphic ≤ (4 * (T + 2) ^ 3) ^ 4 := h_ne_93.trans (Nat.pow_le_pow_left hY 4)
  have h_mem_588 : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ 25 * (T + 2) ^ 3 := by
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (T + 2) * ((T + 2) + (T + 2)) + (2 * (T + 2) * ((T + 2) + 1) + (T + 2) + (T + 2) +
          (T + 2) + (T + 2) * ((T + 2) + (T + 2) + 1)) + (T + 2) * ((T + 2) +
          ((T + 2) * (T + 2) + (T + 2) * (T + 2) + (T + 2)) + (T + 2)) := by gcongr
      _ ≤ 25 * (T + 2) ^ 3 := by ring_nf; omega
  obtain ⟨B, hB⟩ : ∃ B, B = T + 2 := ⟨_, rfl⟩
  rw [← hB] at h_loc_663 h_mem_588 ⊢
  have submodule_independence : 2 ≤ B := by omega
  have h3 : B ^ 3 ≤ B ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_102 : 2 ^ 9 ≤ B ^ 9 := Nat.pow_le_pow_left submodule_independence 9
  calc _ ≤ (4 * B ^ 3) ^ 4 + 25 * B ^ 3 := by omega
    _ = 256 * B ^ 12 + 25 * B ^ 3 := by ring
    _ ≤ 2 ^ 9 * B ^ 12 := by norm_num; omega
    _ ≤ B ^ 9 * B ^ 12 := Nat.mul_le_mul_right _ h_loc_102
    _ = B ^ 21 := by ring

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
