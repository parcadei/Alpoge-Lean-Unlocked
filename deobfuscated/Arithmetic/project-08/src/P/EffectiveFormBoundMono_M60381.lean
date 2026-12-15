module
public import P.NumberFieldPolynomialCondition_M04412

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 NumberField Module AbcStatement_1 Height w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

variable {G : ℕ → ℕ}

private theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => prime_power_window_bounds_1 hG b) hij b).trans (hG.1.iterate j hb)

private theorem le_iterate_of_le_of_le (hG : Num_100 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (maj_100 hG hij hb)

private theorem iterate_add_two_sq_le_next (hG : Num_100 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next hG (max i j) b
  nlinarith

private theorem iterate_mul_iterate_le_succ (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem map_and_succ_le_iterate (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem three_le_prime_power_window_iterate (hG : Num_100 G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (prime_power_window_bounds_1 hG _))

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 a P) : Bounded_1 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : height_polynomial_bound a q) : height_polynomial_bound b q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ProjectiveImageCriterion γ s Φ B} (hM : projective_coset_condition a 𝓜) : projective_coset_condition b 𝓜 :=
  ⟨hM.1.trans h, effective_form_bound_mono h hM.2.1, height_polynomial_bound_mono h hM.2.2.1,
    fun f => height_polynomial_bound_mono h (hM.2.2.2.1 f), fun β => effective_form_bound_mono h (hM.2.2.2.2 β)⟩

private theorem polynomial_bound_of_adjoint_lattice {Φ B : Type} {s l c W A b : ℕ} {κ : AdmissiblePolynomialFamily Φ B s}
    (hκ : κ.BoundedAdjointLattice l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : admissible_family_condition b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem number_field_relation_condition_holds : number_field_relation_condition_3 := by
  intro h_arg_3057 G G' hGG' h_loc_2306 h_arg_13254 γ Φ B _ _ _ s 𝓜 I g δ C hs h_arg_197 h_arg_12123 h_arg_14705 h_le_1418 h_mem_990
  have hG := hGG'.1
  obtain ⟨D, c₀, h_loc_1476, h_arg_10926⟩ := h_loc_2306 γ Φ B s 𝓜 g hs h_arg_14705
  obtain ⟨l, h_arg_66⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, h_loc_18800, hn, h_arg_1178⟩ := h_arg_10926 l
  obtain ⟨g₁, h_arg_5871⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have h_loc_2463 : projective_coset_condition g₁ 𝓜 := arithmetic_polynomial_mono (by omega) h_arg_14705
  have h_le_8187 : C ≤ g₁ := h_mem_990.trans (by rw [h_arg_5871]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, h_ne_zero_583⟩ := h_arg_13254 γ Φ B s 𝓜 I n k g₁ C h_arg_197 h_arg_12123 h_loc_2463 hn (by omega) h_le_8187
  have hsg : s ≤ G^[0] g := by have := h_arg_14705.1; simp only [Function.iterate_zero_apply]; omega
  have h_le_4314 : Fintype.card Φ ≤ G^[0] g := by
    have := h_arg_14705.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have h_loc_2606 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := h_arg_66 ▸ le_iterate_of_le_of_le hG (iterate_mul_iterate_le_succ hG hgg (add_le_iterate_succ_of_le_iterate_2 hG
    (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG
      (add_le_iterate_succ_of_le_iterate_2 hG h_loc_2606 hcg) hsg) (three_le_prime_power_window_iterate hG g)) h_le_4314) hgg)
    ((by omega : 2 ≤ 3).trans (three_le_prime_power_window_iterate hG g)))) (by norm_num) le_rfl
  have h_loc_20603 : G (g + l) ≤ G^[10] g :=
    le_iterate_of_le_of_le hG (map_and_succ_le_iterate hG (add_le_iterate_succ_of_le_iterate_2 hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    h_arg_5871 ▸ le_iterate_of_le_of_le hG (add_le_iterate_succ_of_le_iterate_2 hG hgg h_loc_20603) (by norm_num) le_rfl
  refine ⟨e, he.trans ((le_iterate_of_le_of_le hG (map_and_succ_le_iterate hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have h_le_2147 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have h_le_2876 : g' ≤ G^[0] g' := le_rfl
  have h_ne_zero_260 : g ≤ G^[0] g' := hgg'
  have h3 := three_le_prime_power_window_iterate hG g'
  have hW' : W ≤ G^[10] g' :=
    le_iterate_of_le_of_le hG (((by omega : W ≤ n + W + k).trans h_loc_18800).trans h_loc_20603) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    le_iterate_of_le_of_le hG (((by omega : k ≤ n + W + k).trans h_loc_18800).trans h_loc_20603) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := le_iterate_of_le_of_le hG (add_le_iterate_succ_of_le_iterate_2 hG
    (iterate_mul_iterate_le_succ hG hW' h_le_2147) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := le_iterate_of_le_of_le hG (add_le_iterate_succ_of_le_iterate_2 hG
    (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG ((by omega : 2 ≤ 3).trans h3) h_ne_zero_260)
      h_le_2147) h_ne_zero_260) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, h_arg_2433⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := h_arg_2433 ▸ le_iterate_of_le_of_le hG (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG
    (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG
      (add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_le_of_le hG hg₁ le_rfl hgg') (le_iterate_of_le_of_le hG hl le_rfl hgg'))
      (le_iterate_of_le_of_le hG h_loc_2606 le_rfl hgg')) (add_le_iterate_succ_of_le_iterate_2 hG hk' hA')) h_le_2147)
      (add_le_iterate_succ_of_le_iterate_2 hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') h_le_2876) (by norm_num) le_rfl
  have h_le_6096 : G g₂ ≤ G' g' :=
    (le_iterate_of_le_of_le hG (map_and_succ_le_iterate hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have h_subset_71 : W * d + 1 ≤ G' g' :=
    (le_iterate_of_le_of_le hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have h_le_3171 : max C 0 ≤ g := max_le h_mem_990 (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast h_arg_14705.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h_le_3171 (by positivity)
    have h_loc_11463 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_arg_66]; push_cast; ring
    rw [h_loc_11463]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) h_le_1418)
  have h_le_3758 : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ h_le_3171 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', h_loc_17569, h_arg_14175⟩ := h_ne_zero_583 {κ | κ.BoundedAdjointLattice l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (h_le_3758.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => polynomial_bound_of_adjoint_lattice hκ (by omega) (by omega)) (h_arg_1178 (W * d + 1) I h_arg_197)
  have h_ne_zero_1198 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have h_ne_zero_454 : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have h_lt_1294 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ h_ne_zero_454]
    refine le_min ?_ ?_
    · exact h_loc_17569.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_6096) h_lt_1294.le)
    · rw [mul_one_div, le_div_iff₀ h_ne_zero_1198, one_mul]
      exact_mod_cast h_subset_71
  intro F _ _ hd J c t ϑ v h_le_7493 h_arg_7972 hc theta_pos_1 wed_100 h_loc_19869 hW h_loc_1938 a b h_loc_2605
  have h_loc_8282 : IsUnit (eval_nested_mv_polynomial c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_loc_19869
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_arg_197 F c t ϑ v h_arg_7972 h_loc_8282 hW h_loc_1938).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_loc_5865⟩ :=
    h_arg_3057 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_loc_5865
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_lt_1294 (by positivity)
  have h_le_8298 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_1198]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have h_loc_10918 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have blo_104 : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have hle_101 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := wed_100 f
    simp only [AbcStatement_1.ht, hd] at h
    have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ has_matrix_derivative_at_ratio] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) has_matrix_derivative_at_ratio.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => hle_101 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have tan_101 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have tangent_size_one_of_height_axioms : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_1198]; push_cast; linarith
  have pol_110 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) tan_101
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) tangent_size_one_of_height_axioms
  have polynomial_relation_iff : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_loc_999 : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_le_7493 h_loc_999
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_le_8298 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 h_loc_999
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) tangent_size_one_of_height_axioms
    linarith
  have h_loc_5449 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_loc_2605 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' h_loc_5449
  have root_relations := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_arg_14175 F hd J c t ϑ v u a' b' (h_le_7493.trans ?_) h_arg_7972 (fun g => (hc g).trans ?_) theta_pos_1 wed_100 ?_
    h_loc_19869 hW h_loc_1938 (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_loc_5865
    have h_le_2156 : J ≤ d * J := le_mul_of_one_le_left (by linarith) exists_normalized_moment_derivative
    linarith

end w_arith.V.EffectiveForm_1.FiniteIndexData
