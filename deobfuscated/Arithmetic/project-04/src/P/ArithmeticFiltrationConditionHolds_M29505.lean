module
public import P.InvariantFamilyPolynomialBounds_M48614
public import P.MulMemWeightFiltrationAdd_M46901

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial Finset w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family.polynomial_relation_condition_1

private theorem self_power_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) :
    (b + 2) ^ (b + 2) ≤ G' b := by
  have hb : b ≤ G b := (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 b))
  calc (b + 2) ^ (b + 2) ≤ G^[1] b := hL.1.2 b
    _ ≤ G^[99] b := hL.1.1.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := hL.2 b

private theorem weighted_sum_le_self_power (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤
      (d + a + c + ∑ i, Γ i + 2) ^ (d + a + c + ∑ i, Γ i + 2) := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> norm_num
      · have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
            (b + 2) ^ 4 := by ring
        exact (by omega : _ ≤ (b + 2) ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem arithmetic_filtration_condition_holds : arithmetic_filtration_condition := by
  intro G G' hL d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c,
    (weighted_sum_le_self_power d a c Γ).trans (self_power_le_lift hL _), ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg szp_100 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : AnalyticCoordinateData K n ι, y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → AnalyticCoordinateData K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have h_loc_13235 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have h_loc_281 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    prod_mem_weight_filtration _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => pow_mem_weight_filtration (u _ (szp_100 i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact mem_weight_filtration_mul_mono
        (mul_mem_weight_filtration_add (pow_mem_weight_filtration (u _ (szp_100 i).2.1) (a + Γ i)) (h_loc_281 i))
        (Nat.add_le_add (Nat.mul_one _).le (h_loc_13235 i))
    · exact mem_weight_filtration_mul_mono (pow_mem_weight_filtration (u _ (szp_100 i).1) a)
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
    exact mul_mem_weight_filtration_add (u _ hg) (prod_mem_weight_filtration univ _ _ fun i _ => hfac j' i)
  refine ⟨mem_weight_filtration_mul_mono (h_loc_16142 _) (by omega), ?_⟩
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
    exact mem_weight_filtration_mul_mono
      (mul_mem_weight_filtration_add (u _ hg) (prod_mem_weight_filtration _ _ _ fun i _ => hfac j i)) (by omega)
  have h_loc_23711 : W ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact mem_weight_filtration_mul_mono (h_loc_281 j) ((h_loc_13235 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.1) (u _ (szp_100 j).1))
      (mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.2.1) (u _ (szp_100 j).2.2.2.2.1))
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
      exact mem_weight_filtration_mul_mono
        (mul_mem_weight_filtration_add (pow_mem_weight_filtration (u _ (szp_100 j).2.1) i) (pow_mem_weight_filtration hxm _))
        (by omega)
    exact mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_mem_1190 h_loc_23711) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : AnalyticCoordinateData K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.2.1) (u _ (szp_100 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_mem_1883 ?_
      exact mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_loc_23711
        (pow_mem_weight_filtration (u _ (szp_100 j).2.2.1) _)) (pow_mem_weight_filtration (u _ (szp_100 j).1) r))
        (pow_mem_weight_filtration hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← h_loc_12037]
      refine Submodule.mul_mem_mul h_loc_15221 ?_
      have h_loc_3150 : t j * h j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mul_mem_weight_filtration_add (u _ (szp_100 j).2.2.1) (u _ (szp_100 j).1)
      exact mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_mem_1190
        (pow_mem_weight_filtration h_loc_3150 m)) (pow_mem_weight_filtration (u _ (szp_100 j).2.2.2.1) s))
        (pow_mem_weight_filtration (u _ (szp_100 j).2.2.2.2.1) _)) (by omega)

end w_arith.V.EffectiveForm_1.FiniteIndexData
