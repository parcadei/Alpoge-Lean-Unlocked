import P.Count_M51156
import P.PlaceNormNonneg_M75334

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition Real
open w_arith.MonotoneChainCompleteness Height
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)

namespace prime_condition_of_bounded_degree

private theorem lt_two_pow_2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem tower_two_eq_double_exponential (x : ℕ) : tower_1 2 x = 2 ^ 2 ^ x := rfl

private theorem succ_le_depth (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, tower_two_eq_double_exponential]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((lt_two_pow_2 y).le.trans (lt_two_pow_2 _).le)

private theorem le_size_depth (g : ℕ) : g ≤ size (depth g) := by
  have h := succ_le_depth g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((lt_two_pow_2 D).le.trans (lt_two_pow_2 _).le)

private theorem add_cube_le_power_tower (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have nor_101 : c ≤ c ^ 2 := by nlinarith
  have h_loc_1476 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (lt_two_pow_2 m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := lt_two_pow_2 m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem depth_add_genus_bound_le_count (g : ℕ) : depth g + submodule_dimension_bound_of_span (g + 1) 3 ≤ count_1 g := by
  unfold count_1 genus_depth_size_bound submodule_dimension_bound_of_span size
  exact add_cube_le_power_tower _ _ (by omega)

private theorem pow_depth_add_le_genus_degree_bound (g : ℕ) : 2 ^ (depth g + submodule_dimension_bound_of_span (g + 1) 2) ≤ genus_depth_size_bound g := by
  unfold genus_depth_size_bound size
  exact (lt_two_pow_2 _).le

private theorem depth_pow_le_genus_degree_bound (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ genus_depth_size_bound g := by
  unfold genus_depth_size_bound size submodule_dimension_bound_of_span
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h_le_950 : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have nor_101 : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (lt_two_pow_2 _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ nor_101

private theorem mul_size_depth_le_pow_genus_degree (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ genus_depth_size_bound g := by
  have h := depth_pow_le_genus_degree_bound g n hn
  generalize size (depth g) = s at h ⊢
  generalize genus_depth_size_bound g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (lt_two_pow_2 n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (lt_two_pow_2 β).le

private theorem projective_condition_iff_bounded {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : projective_point_field_condition 2 b P ↔ Bounded_1 b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem effective_form_bound_mono {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) :
    Bounded_1 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sized_of_algebraic_size {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : Alg_102 b y f) : Sized_1 2 L y f :=
  let ⟨H, hH, hB, wed_100⟩ := h
  ⟨H, hH, projective_condition_iff_bounded.2 (effective_form_bound_mono hb hB), wed_100⟩

private theorem exceptional_of_scale_failure {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L)
    (h : ¬ 𝒢.ArithmeticScaleConditions a 2 L k) : Exceptional_1 (size (L + submodule_dimension_bound_of_span a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.ArithmeticScaleConditions at h
  push_neg at h
  obtain ⟨H, hH, hS, wed_100⟩ := h hs h_ne_zero_72 le_rfl
  exact ⟨H, hH, projective_condition_iff_bounded.1 hS, wed_100⟩

private theorem bound_one {F : Type} [Field F] [NumberField F] (w : Place_1 F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((AbsoluteValueExtensionLaws.place_norm_eq_zero_iff w 1).1 h0)
    have h1 := AbsoluteValueExtensionLaws.integral_local_product_estimate w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [Place_1.bound, h, inv_one, max_self]

private theorem val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  unfold FieldValuedPoint.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem jacobian_eq_derivation_jacobian (P : Pair) (u : Fin P.n → P.K) : der_108 (fun i => P.aev_100 i) u = P.der_117 u := by
  unfold der_108 Pair.der_117
  rw [← Matrix.det_transpose]
  rfl

private theorem log_height_ratio_le_1 {F : Type} [Field F] [NumberField F] (P : Pair) (z : FieldValuedPoint P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_100]
  rw [h]
  exact logHeight_comp_le _ _

def local_sections_eq_near_of_eq (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T)
    {F : Type} [Field F] (z : FieldValuedPoint P.K F) (hloc : EffectiveHeightBounds.ChartedDeformationData z) (h_loc_19293 : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.aev_100 i
  dual i j := by
    show P.aev_100 i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  exists_valuation_extension_adjoin := h_loc_19293
  mem i := hmem (T i)

end prime_condition_of_bounded_degree

open prime_condition_of_bounded_degree in
theorem coefficient_height_bound : LogarithmicHeights_1.prime_condition_of_bounded_degree := by
  intro _ hSR h_le_7061 hCe h_loc_16342 e err h_loc_23403 g P T h_loc_15553 h_loc_24806 h_loc_6143 F _ _ y hy
  obtain ⟨z, h_analytic_18, hzx, hloc, h_loc_19293⟩ := h_loc_16342 P.K F (Fin (P.M + 1)) P.x y P.integral_comparison_eq hy
  let 𝒢 := local_sections_eq_near_of_eq P T h_loc_15553.1 h_loc_6143 z hloc h_loc_19293 h_analytic_18
  have com_102 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := h_loc_15553.2.1
  have h_mem_12 := succ_le_depth g
  have h_loc_1476 : depth g ≤ count_1 g := (Nat.le_add_right _ _).trans (depth_add_genus_bound_le_count g)
  by_cases h_loc_21996 : 𝒢.ArithmeticScaleConditions (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, wed_100⟩ := exceptional_of_scale_failure 𝒢 hn h_mem_12 h_loc_21996
    refine ⟨H, hH, effective_form_bound_mono ?_ hB, com_102 ▸ wed_100⟩
    exact (polynomial_size_bounds_mono_2 ((depth_add_genus_bound_le_count g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases hlo_118 : 𝒢.ArithmeticScaleConditions (count_1 g) 2 (count_1 g) 0
  swap
  · left
    obtain ⟨H, hH, hB, wed_100⟩ := exceptional_of_scale_failure 𝒢 (hn.trans (h_mem_12.trans h_loc_1476)) le_rfl hlo_118
    exact ⟨H, hH, effective_form_bound_mono (Nat.le_add_left _ _) hB, com_102 ▸ wed_100⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) h_loc_24806.2.1
  rw [Fintype.card_fin] at hcard
  have h_loc_11165 := hcard.trans (Nat.pow_le_pow_right two_pos (depth_pow_le_genus_degree_bound g P.n hn))
  have hreg : ∀ f, Alg_102 (size (depth g)) (P.x ∘ T) f → 𝒢.EquivariantDomainMap 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x h_loc_21996
      (fun b => ⟨h_analytic_18 b, sized_of_algebraic_size (le_size_depth g) (h_loc_24806.2.2.1 b)⟩) P.integral_comparison_eq f
      (sized_of_algebraic_size le_rfl hf)
  rcases h_loc_23403 F 𝒢 (g + 1) (g + 1) (depth g) (genus_depth_size_bound g) hfin.toFinset hn h_loc_21996 (pow_depth_add_le_genus_degree_bound g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at h_loc_11165; exact h_loc_11165)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with h_loc_4299 | h_le_5518
  · left
    obtain ⟨H, hH, hB, wed_100⟩ := h_loc_4299
    exact ⟨H, hH, effective_form_bound_mono (Nat.le_add_right _ _) hB, com_102 ▸ wed_100⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | Alg_102 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | Alg_102 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have h_loc_24499 : Fintype.card A ≤ 2 ^ genus_depth_size_bound g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans h_loc_11165
    have h_loc_13642 : Fintype.card B ≤ 2 ^ genus_depth_size_bound g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans h_loc_11165
    have h_loc_20465 : Fintype.card A + Fintype.card B ≤ count_1 g := by
      have : count_1 g = 2 ^ genus_depth_size_bound g + 2 ^ genus_depth_size_bound g := by rw [count_1, pow_succ]; ring
      omega
    have h_loc_11110 : ∀ x, Alg_102 (size (depth g)) (P.x ∘ T) x → 𝒢.EquivariantDomainMap 2 (count_1 g) x := fun x hx =>
      ⟨(hreg x hx).1, sized_of_algebraic_size (polynomial_size_bounds_mono_2 h_loc_1476) hx⟩
    obtain ⟨j, -, hj⟩ := h_le_7061 F A B 𝒢 (count_1 g) (count_1 g) (fun x => (x : P.K)) (fun x => (x : P.K)) hlo_118 h_loc_20465
      (fun i => h_loc_11110 i.1 (hAs i.2)) (fun j => h_loc_11110 j.1 (hBs j.2))
      (fun O h_loc_22481 => let ⟨b, hb, h1⟩ := hO O h_loc_22481; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (bound_one w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := h_le_5518 N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, blo_104⟩, hle⟩ := hw w
      have hJ' : der_108 𝒢.D u = P.der_117 u := jacobian_eq_derivation_jacobian P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact blo_104
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ genus_depth_size_bound g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ genus_depth_size_bound g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have h_ne_zero_173 : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => log_height_ratio_le_1 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ genus_depth_size_bound g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (mul_size_depth_le_pow_genus_degree g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ genus_depth_size_bound g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ genus_depth_size_bound g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ genus_depth_size_bound g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ genus_depth_size_bound g := mul_le_mul_of_nonneg_left hnb h_ne_zero_173
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end w_arith.LogarithmicHeights_1
