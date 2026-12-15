module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open w_arith.V.EffectiveForm_1

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem rational_parameter_condition_iterate_mono (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    rational_parameter_condition (G^[j] g) x :=
  hx.mono (hG.iterate_le_size_add_mul hij le_rfl)

private theorem rational_parameter_mul (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x)
    (hy : rational_parameter_condition (G^[i] g) y) : rational_parameter_condition (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.mat_101 le_rfl le_rfl)

private theorem parameter_condition_sq (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x) :
    rational_parameter_condition (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact rational_parameter_mul hG hx hx

private theorem rational_parameter_div (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x)
    (hy : rational_parameter_condition (G^[i] g) y) : rational_parameter_condition (G^[i + 1] g) (x / y) :=
  (hx.hol_100 hy).mono (hG.mat_101 le_rfl le_rfl)

private theorem rational_parameter_add (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x)
    (hy : rational_parameter_condition (G^[i] g) y) : rational_parameter_condition (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.lev_100 (hG.mat_101 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.mat_101 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem rational_parameter_sub (hG : Num_100 G) (hx : rational_parameter_condition (G^[i] g) x)
    (hy : rational_parameter_condition (G^[i] g) y) : rational_parameter_condition (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact rational_parameter_add hG hx hy.exi_106

private theorem parameter_condition_of_le_small (hG : Num_100 G) {n : ℕ} (hn : n ≤ 999) :
    rational_parameter_condition (G^[2] g) n :=
  (rational_parameter_condition.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.thousand_le_majorant g))

private theorem dist_sq_eq_symm_integral (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem planar_distance_identity (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [dist_sq_eq_symm_integral]
  ring

theorem complex_field_condition_1 : dedekind_growth_of_lift_1 := by
  rintro G G' hGG' g u₀ u₁ z o eva_108 ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, h_diff_20⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact eva_108 (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := planar_distance_identity u₀ u₁ z o
    rw [hde, hda, hdc, hdb, h_diff_20, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : rational_parameter_condition g x) : rational_parameter_condition (G^[1] g) (x ^ 2) :=
    parameter_condition_sq (i := 0) hG hx
  have matrix_submodule_law : rational_parameter_condition (G^[5] g) A :=
    rational_parameter_sub hG (rational_parameter_add hG (hsq ha) (hsq he))
      (rational_parameter_condition_iterate_mono hG (hsq hc) (by norm_num))
  have matrix_submodule_bound : rational_parameter_condition (G^[5] g) B :=
    rational_parameter_sub hG (rational_parameter_add hG (hsq hb) (hsq he))
      (rational_parameter_condition_iterate_mono hG (hsq hd) (by norm_num))
  have h4 : rational_parameter_condition (G^[5] g) 4 :=
    rational_parameter_condition_iterate_mono hG (parameter_condition_of_le_small (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : rational_parameter_condition g x) (hX : rational_parameter_condition (G^[5] g) X) :
      rational_parameter_condition (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact rational_parameter_sub hG (rational_parameter_mul hG h4
      (rational_parameter_condition_iterate_mono hG (rational_parameter_mul hG (hsq hx) (hsq he)) (by norm_num))) (parameter_condition_sq hG hX)
  have h_le_8759 : rational_parameter_condition (G^[9] g) Q := by
    refine rational_parameter_condition.valuation_le_of_sq_le ?_
    rw [hQP, hP]
    exact rational_parameter_mul hG (hfac ha matrix_submodule_law) (hfac hb matrix_submodule_bound)
  have hnum : rational_parameter_condition (G^[11] g) (A * B + Q) :=
    rational_parameter_add hG (rational_parameter_condition_iterate_mono hG (rational_parameter_mul hG matrix_submodule_law matrix_submodule_bound) (by norm_num)) h_le_8759
  have hden : rational_parameter_condition (G^[11] g) (2 * e ^ 2) := by
    refine rational_parameter_condition_iterate_mono hG (rational_parameter_mul hG (parameter_condition_of_le_small (n := 2) hG (by norm_num))
      (rational_parameter_condition_iterate_mono hG (hsq he) (by norm_num))) (by norm_num)
  have h_loc_21588 : rational_parameter_condition (G^[14] g) t := by
    refine rational_parameter_condition.valuation_le_of_sq_le ?_
    rw [ht]
    exact rational_parameter_sub hG (rational_parameter_condition_iterate_mono hG (rational_parameter_add hG (hsq ha) (hsq hb)) (by norm_num))
      (rational_parameter_div hG hnum hden)
  exact ⟨t, h_loc_21588.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end Corollaries_1.NumberFieldPolynomials_4
