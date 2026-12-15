import P.RelationCountingBound_M57774
import P.Jump_M35996
import P.BoundOfDisjointPrimeSupports_M05467

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype NumberFieldEmbeddings_1 ArithmeticAnalysis
open scoped Nat

namespace number_field_polynomial_coefficient_bound

variable {G : ℕ → ℕ}

theorem lift_iterate_of_prime_power_window_1 (h : Num_100 G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem iterate_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (blo_104.1.iterate_le_jump_2 (blo_104.1.up (hm.trans (blo_104.1.third_iterate_lower_bound b)) (by norm_num))).trans (blo_104.2 b)

theorem le_iterate_of_le_of_le (h : Num_100 G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.le_iterate_of_growth i b)

theorem finite_scale_estimate {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : period_relation_auxiliary_degree M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ matrix_dimension_bound_1 g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold period_relation_auxiliary_degree at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (matrix_dimension_bound_1 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (matrix_dimension_bound_1 g + T)) = Z at this hle
  omega

end number_field_polynomial_coefficient_bound

open number_field_polynomial_coefficient_bound in
theorem polynomial_coefficient_le : number_field_polynomial_coefficient_bound := by
  intro h_mem_1663 h_loc_24323 local_measure_eq h_subset_27 h_le_3214 M₁ N h_mem_412 h_loc_23519
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_mem_412 g n hg).1 (by unfold matrix_dimension_bound_1; positivity),
    fun M hM hd => (h_mem_412 g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' blo_104 => ?_⟩
  have h := blo_104.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := lift_iterate_of_prime_power_window_1 h (by norm_num)
  have hF := h_mem_1663 G G^[99] L₀
  have hS := h_le_3214 G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_mem_412 g n hg).1 (by unfold matrix_dimension_bound_1; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (h_mem_412 g n hg).1 (by unfold matrix_dimension_bound_1; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D h_loc_15195
    obtain ⟨-, h₄, exists_bounded_automorphy_factor_1, -⟩ := finite_scale_estimate (h_mem_412 g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [theta_derivative_coefficient]⟩, ?_⟩
      unfold relative_height
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := h_loc_24323 G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ exists_bounded_automorphy_factor_1 h₄ hk ((h_subset_27 g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.lev_100 (h.mat_101 (le_iterate_of_le_of_le h (by omega) 3)
          (h.lev_100 (le_iterate_of_le_of_le h (by omega) 2) (w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow h (by norm_num) (by norm_num))))
          (h.mat_101 (w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow h (by norm_num) (by norm_num)) (le_iterate_of_le_of_le h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.iterate_le_size_add_mul le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.lev_100 (h.up (h.lev_100 (le_iterate_of_le_of_le h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.iterate_le_iterate_add_1 (99 * 99) k₃).trans (iterate_le_majorant blo_104 (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, exists_bounded_automorphy_factor_1, hN⟩ := finite_scale_estimate (h_mem_412 g n hg).1 hM hd
    have h_loc_16619 := h_loc_23519 g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have h_loc_16958 : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨eva_108, hei_109⟩ := local_measure_eq G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (period_rank_value M) exists_bounded_automorphy_factor_1 h₄ (by omega) (h_subset_27 g M hM h₄).1 (hS g M hM).1 n _ h_loc_16619 h_loc_16958 τ hτ
    intro D
    refine ⟨eva_108, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((hei_109 L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.add_two_le_majorant_1 _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.iterate_le_size_add_mul le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.lev_100 (h.lev_100 (h.lev_100 (le_iterate_of_le_of_le h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (le_iterate_of_le_of_le h (by omega) 101)
    exact_mod_cast (h.iterate_le_iterate_add_1 (99 * 99) k₃).trans (iterate_le_majorant blo_104 (by norm_num) _)

end w_arith.AbelianHeights_1.GradedOperatorExpansion
