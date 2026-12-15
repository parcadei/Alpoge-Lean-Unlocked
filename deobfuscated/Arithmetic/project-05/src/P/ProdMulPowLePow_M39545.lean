import P.AbsoluteValueBoundReduction_M69094
import P.SelectedProductHomogeneous_M36746

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module
open AmpleCotangent_1.PolynomialHeights (coordinate_minor_polynomial_1 selected_polynomial_product homogeneous_matrix_action selected_product_homogeneous subst_selected_product)

namespace absolute_value_bound_reduction

theorem polynomial_absolute_size_const_mul {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : mvp_100 v (C c * p) = v c * mvp_100 v p := by
  classical
  unfold mvp_100
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem coefficient_norm_const_mul {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : coefficient_norm v (C c * p) = v c * coefficient_norm v p := by
  classical
  unfold coefficient_norm
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem prod_mul_pow_le_pow {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem submultiplicative_polynomial_substitution_bound {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c h_arg_5219 polar_bilinear_form : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ h_arg_5219) (hl : ∀ p, f (l p) ≤ polar_bilinear_form) :
    f (AmpleCotangent_1.PolynomialHeights.selected_polynomial_product ω l A B) * c ^ a ≤ h_arg_5219 ^ a * polar_bilinear_form ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := prod_mul_pow_le_pow Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ polar_bilinear_form ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, polar_bilinear_form :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = polar_bilinear_form ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have h_le_4376 : 0 ≤ h_arg_5219 ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold AmpleCotangent_1.PolynomialHeights.selected_polynomial_product
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ h_arg_5219 ^ a * polar_bilinear_form ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) h_le_4376

theorem coordinate_representation_binop {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (h_le_225 : 0 ≤ V'') (first_period_eq : 0 ≤ M)
    (int_109 : 0 ≤ Z)
    (ten_101 : V'' ^ q = D ^ (N * R) * V ^ q) (h_mem_91 : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg h_le_225 (pow_nonneg int_109 _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg int_109 _) h_mem_91 _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg int_109 _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [ten_101, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg first_period_eq _)

end absolute_value_bound_reduction

theorem polynomial_absolute_value_bound_2 : absolute_value_bound_reduction := by
  intro h_loc_18302 h_arg_7347 h_arg_10674 h_arg_10890 h_arg_11273 h_loc_17475 h_arg_3251 h_loc_8905 h_arg_10033 h_loc_15176 h_loc_23042 h_loc_22129 F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ complexity_select_option hq hτ hm hW hΛ h_arg_14368 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have int_109 : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have h_lt_267 : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at h_lt_267
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have h_loc_15469 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, h_loc_18716, dif_105⟩ := h_arg_11273 F v τ q z y _ b hind hμ h_loc_15469
  have first_period_eq : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (AmpleCotangent_1.augmented_minor z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at dif_105
  have h_mem_91 : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (int_109 ▸ h_lt_267.le) _)]
      exact ciSup_le fun I => int_109 ▸ h_loc_17475 F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right dif_105 (pow_nonneg (int_109 ▸ h_lt_267.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', h_loc_10606⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have eval2_smul_of_is_homogeneous : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := h_loc_18716 j l
    subst h_loc_10606
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have h_le_592 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (eval2_smul_of_is_homogeneous j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨h_ne_zero_1075, h_loc_822⟩ := h_arg_10674 F ι τ Λ ρ s z q y G c b₀ h_arg_14368 htan
  have h_loc_11495 := (h_arg_10674 F ι τ Λ ρ s z q y G c b h_arg_14368 htan).1
  rw [← h_loc_10606] at h_ne_zero_1075 h_loc_822 h_loc_11495
  have h_loc_1676 : ∀ i, C (z b) ^ (s.W + s.k) * reflected_polynomial_derivation_bound s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * reflected_polynomial_derivation_bound s z y'' b i := by
    intro i
    have h := congrArg (AmpleCotangent_1.PolynomialHeights.subst G.transpose) (h_arg_10890 F ι τ Λ ρ s z q y h_arg_14368 htan b₀ b i)
    rw [h_ne_zero_1075 i, h_loc_11495 i]
    simpa only [AmpleCotangent_1.PolynomialHeights.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have h_le_452 : Z = v (z b) := int_109
  have h_diff : 0 ≤ Z := int_109 ▸ h_lt_267.le
  have eval_weighted_homogeneous_smul_1 : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (reflected_polynomial_derivation_bound s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (reflected_polynomial_derivation_bound s z y'' b i) := by
    intro f hf i
    have h := congrArg f (h_loc_1676 i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have h_loc_16477 : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [h_le_452]
    refine le_of_mul_le_mul_left ?_ (pow_pos h_lt_267 s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have h_loc_854 : ∀ i, mvp_100 v (reflected_polynomial_derivation_bound s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    h_loc_16477 (eval_weighted_homogeneous_smul_1 (mvp_100 v) (fun p hx => absolute_value_bound_reduction.polynomial_absolute_size_const_mul v hx p) i)
      (h_loc_23042 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ eval2_smul_of_is_homogeneous).1
  have h_le_3216 : IsNonarchimedean v → ∀ i, coefficient_norm v (reflected_polynomial_derivation_bound s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    h_loc_16477 (eval_weighted_homogeneous_smul_1 (coefficient_norm v) (fun p hx => absolute_value_bound_reduction.coefficient_norm_const_mul v hx p) i)
      ((h_loc_23042 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ eval2_smul_of_is_homogeneous).2 hna)
  have h_mem_1551 : ∀ p, mvp_100 v (coordinate_minor_polynomial_1 z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    h_le_452 ▸ (h_loc_22129 F v τ q z y'' b hmax h_le_592 p).1
  have h_loc_785 : IsNonarchimedean v → ∀ p, coefficient_norm v (coordinate_minor_polynomial_1 z y'' p) ≤ Z ^ 2 := fun hna p =>
    h_le_452 ▸ (h_loc_22129 F v τ q z y'' b hmax h_le_592 p).2 hna
  have h_loc_24779 : ∀ k, (selected_polynomial_product (reflected_polynomial_derivation_bound s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).IsHomogeneous N :=
    fun k => selected_product_homogeneous _ _ (h_loc_18302 F τ Λ s z q y b₀) (h_arg_7347 F τ q z y).1 _ _
  have he'' : (fun k => selected_polynomial_product (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'') (complexity_select_option k).1 (complexity_select_option k).2) =
      fun k => AmpleCotangent_1.PolynomialHeights.subst G.transpose
        (selected_polynomial_product (reflected_polynomial_derivation_bound s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2) := by
    funext k
    rw [← subst_selected_product]
    congr 1
    · funext x; exact h_ne_zero_1075 x
    · funext x; exact h_loc_822 x
  obtain ⟨hrank, hconj⟩ := h_arg_3251 F q N
  have hV : v (monomial_coeff_matrix fun k => selected_polynomial_product (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'') (complexity_select_option k).1 (complexity_select_option k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ h_loc_24779, map_mul, mul_pow, ← map_pow, h_loc_8905 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (polynomial_bound_data_1 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (h_arg_5219 polar_bilinear_form : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (monomial_coeff_matrix fun k => selected_polynomial_product (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'') (complexity_select_option k).1 (complexity_select_option k).2).det ≤
        ∏ k, f (selected_polynomial_product (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'') (complexity_select_option k).1 (complexity_select_option k).2) →
      (∀ i, f (reflected_polynomial_derivation_bound s z y'' b₀ i) * Z ^ s.k ≤ h_arg_5219) → (∀ p, f (coordinate_minor_polynomial_1 z y'' p) ≤ polar_bilinear_form) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (h_arg_5219 ^ a * polar_bilinear_form ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f h_arg_5219 polar_bilinear_form eq_zero_of_rat_mul_integral hmul h_loc_3551 hω hl
    have hfac := fun k => absolute_value_bound_reduction.submultiplicative_polynomial_substitution_bound f eq_zero_of_rat_mul_integral hmul (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'')
      (complexity_select_option k).1 (complexity_select_option k).2 (pow_nonneg h_diff s.k) hω hl
    have szp_100 := absolute_value_bound_reduction.prod_mul_pow_le_pow Finset.univ _ (fun k => eq_zero_of_rat_mul_integral _)
      (pow_nonneg (pow_nonneg h_diff s.k) a) hfac
    rw [hcard] at szp_100
    have hB : v (monomial_coeff_matrix fun k => selected_polynomial_product (reflected_polynomial_derivation_bound s z y'' b₀) (coordinate_minor_polynomial_1 z y'') (complexity_select_option k).1 (complexity_select_option k).2).det *
        Z ^ (s.k * a * R) ≤ (h_arg_5219 ^ a * polar_bilinear_form ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right h_loc_3551 (pow_nonneg (pow_nonneg (pow_nonneg h_diff _) _) _)).trans szp_100
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact absolute_value_bound_reduction.coordinate_representation_binop q (s.k * a) N R (v.nonneg _) (v.nonneg _) first_period_eq h_diff hV h_mem_91 hB
  have h_loc_544 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ mvp_100 v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have hle_111 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coefficient_norm v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (mvp_100 v) _ _ h_loc_544 (fun β t g => (h_loc_15176 F v (Fin q) β t g).1) (h_arg_10033 F v q N _).1
      h_loc_854 h_mem_1551).trans (le_of_eq ?_), fun hna => (hbound (coefficient_norm v) _ _ hle_111
      (fun β t g => (h_loc_15176 F v (Fin q) β t g).2 hna) ((h_arg_10033 F v q N _).2 hna) (h_le_3216 hna) (h_loc_785 hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
