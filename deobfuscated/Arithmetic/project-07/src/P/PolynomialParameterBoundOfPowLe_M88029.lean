module
public import P.Value_M15303

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open NumberField Height Real w_arith.V.EffectiveForm_1 w_arith.quadratic_field_conjugate_height_bound Corollaries_1.Curves_1

private theorem abs_log_infinite_place_le_height {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (y : L) :
    |log (w y)| ≤ logHeight₁ y := by
  have key : ∀ u : L, log (w u) ≤ logHeight₁ u := by
    intro u
    rw [NumberField.logHeight₁_eq]
    have h₁ : log (w u) ≤ (w.mult : ℝ) * log⁺ (w u) := by
      have h₀ : log (w u) ≤ log⁺ (w u) := le_max_right _ _
      have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
      nlinarith [posLog_nonneg (x := w u)]
    have h₂ : (w.mult : ℝ) * log⁺ (w u) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v u) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v u))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    have h₃ : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v u) := finsum_nonneg fun _ => posLog_nonneg
    linarith
  rw [abs_le]
  refine ⟨?_, key y⟩
  have := key y⁻¹
  rw [map_inv₀, log_inv, logHeight₁_inv] at this
  linarith

private theorem pol_103 {G : ℕ → ℕ} (h : Num_100 G) (n : ℕ) :
    (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) *
      (G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[12] n := by
  have c : ∀ m ≤ 10 ^ 9, m ≤ G^[3] n := fun m hm => hm.trans (h.third_iterate_lower_bound n)
  have n₃ : n ≤ G^[3] n := h.le_iterate_of_growth 3 n
  have n₁ : n + 1 ≤ G^[4] n := h.lev_100 n₃ (c 1 (by norm_num))
  have n₂ : n + 2 ≤ G^[4] n := h.lev_100 n₃ (c 2 (by norm_num))
  have n₄ : n + 4 ≤ G^[4] n := h.lev_100 n₃ (c 4 (by norm_num))
  have p₃ : (n + 4) ^ 3 ≤ G^[5] n := h.pow_le_span_bounded_monomials n₄ (h.up (c 3 (by norm_num)) (by norm_num))
  have m₄ : 4 * (n + 1) ≤ G^[5] n := h.mat_101 (h.up (c 4 (by norm_num)) (by norm_num)) n₁
  have hg : 4 * (n + 1) * (n + 4) ^ 3 ≤ G^[6] n := h.mat_101 m₄ p₃
  have h_le_422 : G (4 * (n + 1) * (n + 4) ^ 3) ≤ G^[7] n := h.apply_le_iterate_succ hg
  have hC : n + G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[9] n :=
    h.lev_100 (h.lev_100 (h.up n₃ (by norm_num)) h_le_422) (h.up (c 1 (by norm_num)) (by norm_num))
  have h₉ : 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[10] n :=
    h.pow_le_span_bounded_monomials (h.up (c 9 (by norm_num)) (by norm_num)) hC
  have hM : G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[8] n := h.lev_100 h_le_422 (h.up (c 1 (by norm_num)) (by norm_num))
  have a₁ : (n + 2) * (n + 2) ≤ G^[5] n := h.mat_101 n₂ n₂
  have a₂ : (n + 2) * (n + 2) * (2 * (n + 1)) ≤ G^[6] n :=
    h.mat_101 a₁ (h.mat_101 (h.up (c 2 (by norm_num)) (by norm_num)) n₁)
  have a₃ : (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 ≤ G^[7] n :=
    h.mat_101 a₂ (h.up (c (10 ^ 4) (by norm_num)) (by norm_num))
  have a₄ := h.mat_101 (h.up a₃ (by norm_num : 7 ≤ 10)) h₉
  exact h.mat_101 (h.up a₄ le_rfl) (h.up hM (by norm_num : 8 ≤ 11))


theorem finset_bound_of_exceptional_place_estimate (cells : CoreHypotheses) (G G' : ℕ → ℕ) (hG : Lift G G') (h_arg_11974 : field_growth_function_condition G)
    (cell : exceptional_place_estimate G) : tuple_card_bound_of_prime_support G' := by
  intro k n J L _ _ ρ z X hk hL blo_104 hρ h_loc_7538 hzJ hX
  classical
  have hK := (pol_103 hG.1 n).trans ((hG.1.iterate_le_size_add_mul (by norm_num : 12 ≤ 99) le_rfl).trans (hG.2 n))
  set g : ℕ := 4 * (n + 1) * (n + 4) ^ 3 with hg
  set C : ℕ := n + G g + 1 with hC
  set θ : ℝ := exp (-(C + J / (4 * (n + 1)))) with hθ
  set R : ℝ := (n + 2) * J with hR
  set E : ℝ := exp (J / (2 * (n + 1))) with hE
  have h_lt_987 : 0 < θ := exp_pos _
  have h_le_4756 : θ ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ J / (4 * (n + 1)) := by positivity
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    linarith)
  have h_loc_16140 : log θ = -(C + J / (4 * (n + 1))) := log_exp _
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  choose mab_100 h_loc_19040 using fun x : L => Finite.exists_min fun a => w (x - integral_family_over_fraction_field ρ a)
  have scaled_root_bound : ∀ a, logHeight₁ (integral_family_over_fraction_field ρ a) ≤ J := by
    intro a
    cases a using Fin.cases with
    | zero => simp only [integral_family_over_fraction_field, Fin.cons_zero, logHeight₁_zero]; linarith
    | succ j => simpa only [integral_family_over_fraction_field, Fin.cons_succ] using h_loc_7538 j
  have hlo_133 : ∀ a, (({x ∈ X | mab_100 x = a}.card : ℕ) : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    intro a
    refine cells L _ (fun x => w.embedding (x - integral_family_over_fraction_field ρ a)) R θ (G g + 1) ?_ h_lt_987 h_le_4756 ?_ ?_
    · have : (1 : ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_mul_of_one_le_of_one_le this blo_104
    · intro x hx
      obtain ⟨h_loc_23044, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxr, hxJ, -⟩ := hX x h_loc_23044
      have eva_108 : x - integral_family_over_fraction_field ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
      refine ⟨(map_ne_zero _).mpr eva_108, ?_⟩
      rw [InfinitePlace.norm_embedding_eq]
      have h₁ := abs_log_infinite_place_le_height w (x - integral_family_over_fraction_field ρ a)
      have h₂ := logHeight₁_sub_le x (integral_family_over_fraction_field ρ a)
      have h₃ : (totalWeight L : ℝ) ≤ n := by rw [totalWeight_eq_finrank]; exact_mod_cast hL.1
      have h₄ : log 2 ≤ J := by linarith [log_two_lt_d9]
      have h₅ : (totalWeight L : ℝ) * log 2 ≤ n * J :=
        mul_le_mul h₃ h₄ (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith [scaled_root_bound a]
    · intro T' hT' nonvanishing_on_closed_ball_of_frequently
      by_contra hlt'
      have hlt := not_le.mp hlt'
      obtain ⟨x₀, hx₀⟩ : T'.Nonempty := Finset.card_pos.mp (by omega)
      have h_mem_186 : x₀ ∈ X := (Finset.mem_filter.mp (hT' hx₀)).1
      obtain ⟨h_lt_481, h_arg_3611, -⟩ := hX x₀ h_mem_186
      have hcard : G g < (T'.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
      obtain ⟨x, hx, hxc⟩ := cell k n g J θ L ρ z w x₀ (T'.erase x₀) hk hL (by
        rw [hg]; nlinarith [Nat.zero_le n]) blo_104 h_lt_987 h_le_4756 hρ h_loc_7538 hzJ h_arg_3611 h_lt_481 (by
          intro x hx
          obtain ⟨hxx₀, h_loc_6446⟩ := Finset.mem_erase.mp hx
          obtain ⟨h_loc_23044, hxa⟩ := Finset.mem_filter.mp (hT' h_loc_6446)
          obtain ⟨hxr, hxJ, -⟩ := hX x h_loc_23044
          refine ⟨hxr, hxx₀, hxJ, fun b => ?_⟩
          have h₁ := nonvanishing_on_closed_ball_of_frequently x h_loc_6446 x₀ hx₀
          rw [← map_sub, show x - integral_family_over_fraction_field ρ a - (x₀ - integral_family_over_fraction_field ρ a) = x - x₀ by ring,
            InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h₁
          have h₂ := h_loc_19040 x b
          rw [hxa] at h₂
          exact h₁.trans (mul_le_mul_of_nonneg_left h₂ h_lt_987.le)) hcard
      have h_loc_23044 : x ∈ X := (Finset.mem_filter.mp (hT' (Finset.mem_of_mem_erase hx))).1
      have hxS := (hX x h_loc_23044).2.2 x₀ h_mem_186
      have h_loc_14347 : ((n + 4) ^ 3 * J / g : ℝ) = J / (4 * (n + 1)) := by
        rw [hg]; push_cast; field_simp
      rw [h_loc_16140, h_loc_14347, hC] at hxc
      push_cast at hxc
      linarith
  have hB : 0 ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    have : 0 ≤ R := by rw [hR]; positivity
    positivity
  have hsum : (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := mab_100) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => hlo_133 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by push_cast at hB; exact hB)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have double_block_equiv_1 : E * E = exp (J / (n + 1)) := by
    rw [hE, ← exp_add]
    congr 1
    field_simp
    ring
  have h_le_8273 : J ≤ 2 * (n + 1) * E := by
    have h₁ := add_one_le_exp (J / (2 * (n + 1)))
    rw [← hE] at h₁
    have h₂ : J / (2 * (n + 1)) ≤ E := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h₂
  have h₉ : exp (2 * C) ≤ 9 ^ C := by
    rw [show (2 : ℝ) * C = C * 2 by ring, exp_nat_mul]
    have : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact pow_le_pow_left₀ (exp_pos 2).le this C
  have h_loc_3297 : θ ^ 2 * (exp (2 * C) * E) = 1 := by
    rw [hθ, hE, sq, ← exp_add, ← exp_add, ← exp_add, exp_eq_one_iff]
    field_simp
    ring
  have height_ratio_le : 10 ^ 4 * R / θ ^ 2 = 10 ^ 4 * R * (exp (2 * C) * E) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-(10 ^ 4 * R)) * h_loc_3297
  have h_loc_1940 : 0 ≤ E := (exp_pos _).le
  calc (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := hsum
    _ = (n + 2) * (10 ^ 4 * ((n + 2) * J) * (exp (2 * C) * E) * ((G g + 1 : ℕ) : ℝ)) := by rw [height_ratio_le, hR]
    _ ≤ (n + 2) * (10 ^ 4 * ((n + 2) * (2 * (n + 1) * E)) * (9 ^ C * E) * ((G g + 1 : ℕ) : ℝ)) := by gcongr
    _ = (((n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ C * (G g + 1) : ℕ) : ℝ) * (E * E) := by
      push_cast
      ring
    _ ≤ G' n * exp (J / (n + 1)) := by
      rw [double_block_equiv_1]
      gcongr

end Corollaries_1.PolynomialAdjoin
