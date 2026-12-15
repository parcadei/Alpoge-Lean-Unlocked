module
public import P.ExistsRootReflectionMatrix_M59772
public import P.ExistsUnimodularPeriodTransformOfPosDe_M36246
public import P.DistLeOfApproximatesLinear_M35967

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex w_arith.AnalyticHypotheses

private theorem im_integral_congruence {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = integral_matrix_transform U (τ.map Complex.im) := by
  ext i j
  simp [integral_matrix_transform, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_integral_transform_of_unit {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (integral_matrix_transform U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [integral_matrix_transform, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem im_add_single_int {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem exists_reduced_quadratic_form {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {relation_idempotent_presentation : ℝ} (h_loc_7048 : 0 < relation_idempotent_presentation)
    (blo_104 : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, real_period_matrix_condition Y →
      (∀ x : Fin (g + 1) → ℝ, relation_idempotent_presentation * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → relation_idempotent_presentation * Y i i ≤ Y j j) ∧ ∀ i j, relation_idempotent_presentation * |Y i j| ≤ Y i i) :
    complex_matrix_bound_2 (g + 1) M (relation_idempotent_presentation / 2) := by
  intro τ hτ
  have hbdd := IntegralSymplecticAction.bdd_above_siegel_im_det (M := M) hτ
  have eva_108 : (Set.range fun Γ : IntegralSymplecticAction (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, IntegralSymplecticAction.exists_root_reflection_matrix (g + 1) M, rfl⟩
  have hpos : 0 < (((IntegralSymplecticAction.exists_root_reflection_matrix (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup eva_108 (half_lt_self hs)
  have h_loc_6163 : Siegel_1 (Γ₀.act τ) := Γ₀.siegel_act hτ
  obtain ⟨U, hU, h_le_1487⟩ := exists_unimodular_period_transform_of_pos_def h_loc_6163.2
  obtain ⟨Γ₁', h_loc_10359⟩ := exists_symplectic_integral_congruence hM h4 hU
  have hτ₁ : Siegel_1 ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).siegel_act hτ
  have h_loc_480 : ((Γ₁'.comp Γ₀).act τ).map Complex.im = integral_matrix_transform U ((Γ₀.act τ).map Complex.im) := by
    rw [IntegralSymplecticAction.homogeneous_binary_comp_apply, h_loc_10359 _ h_loc_6163, im_integral_congruence]
  obtain ⟨h_arg_11820, h_loc_10618⟩ := exists_symplectic_translation (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have h_loc_15169 : ((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [IntegralSymplecticAction.homogeneous_binary_comp_apply, h_loc_10618 _ hτ₁]
  have hτ₂ : Siegel_1 ((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) := (h_arg_11820.comp (Γ₁'.comp Γ₀)).siegel_act hτ
  have h_loc_1239 : ((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = integral_matrix_transform U ((Γ₀.act τ).map Complex.im) := by
    rw [h_loc_15169, im_add_single_int, h_loc_480]
  have h_loc_6869 : sSup (Set.range fun Γ : IntegralSymplecticAction (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [h_loc_1239, det_integral_transform_of_unit hU]
    exact h₀
  have twisted_real_part_cosine_bound : |(((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [h_loc_15169]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := blo_104 _ (h_loc_1239 ▸ h_le_1487)
  by_cases h_loc_2946 : 1 / 2 ≤ (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(h_arg_11820.comp (Γ₁'.comp Γ₀)).toSmoothDomainSurjection, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self h_loc_7048.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at h_loc_2946
    obtain ⟨h_arg_11239, h_arg_11448⟩ := exists_symplectic_inversion (g := g) hM h4
    have h3 := (h_arg_11448 _ hτ₂).2
    have hle : ((h_arg_11239.act ((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : IntegralSymplecticAction (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨h_arg_11239.comp (h_arg_11820.comp (Γ₁'.comp Γ₀)), rfl⟩
    have has_fderiv_at_im_of_has_deriv_at : 0 < (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h_loc_14828 := abs_le.mp twisted_real_part_cosine_bound
    have hlt : ‖((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((h_arg_11239.act ((h_arg_11820.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem matrix_bound_of_four_dvd (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : complex_matrix_bound_2 g M (1 / genus_matrix_size g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨SmoothDomainSurjection.exists_root_reflection_matrix 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (genus_matrix_size (g + 1) : ℝ) = 2 * matrix_size_bound_1 (g + 1) := by
      have h : genus_matrix_size (g + 1) = 2 * matrix_size_bound_1 (g + 1) := by
        simp only [genus_matrix_size, matrix_size_bound_1]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / genus_matrix_size (g + 1) = 1 / matrix_size_bound_1 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact exists_reduced_quadratic_form hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (matrix_index_bound_pos _)))
      fun _ blo_104 => blo_104.reduced_matrix_comparison

theorem complex_matrix_bound_3 : complex_matrix_condition := fun g =>
  ⟨1 / genus_matrix_size g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold genus_matrix_size; positivity)),
    fun _ hM h4 => matrix_bound_of_four_dvd g hM h4⟩

end w_arith.AbelianHeights_1
