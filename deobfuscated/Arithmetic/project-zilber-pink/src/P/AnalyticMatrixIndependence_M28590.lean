import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex

variable {g : ℕ}

private lemma summable_product_integer_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℝ)
    (eq_zero_of_rat_mul_integral : ∀ i m, 0 ≤ f i m) (hf : ∀ i, Summable (f i)) :
    Summable fun n : ι → ℤ => ∏ i, f i (n i) := by
  refine summable_of_sum_le (c := ∏ i, ∑' m, f i m)
    (fun n => Finset.prod_nonneg fun i _ => eq_zero_of_rat_mul_integral i (n i)) fun u => ?_
  calc ∑ n ∈ u, ∏ i, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset fun i => u.image (· i), ∏ i, f i (n i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => Finset.prod_nonneg fun i _ => eq_zero_of_rat_mul_integral i (n i)
        rw [Fintype.mem_piFinset]
        exact fun i => Finset.mem_image_of_mem _ hn
    _ = ∏ i, ∑ m ∈ u.image (· i), f i m := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' m, f i m :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun m _ => eq_zero_of_rat_mul_integral i m)
          fun i _ => (hf i).sum_le_tsum _ fun m _ => eq_zero_of_rat_mul_integral i m

private lemma summable_shifted_inv_quadratic (a : ℝ) :
    Summable fun m : ℤ => 1 / (1 + ((m : ℝ) - a) ^ 2) := by
  have h1 := (Real.summable_one_div_int_add_rpow (-a) 2).2 one_lt_two
  have h2 := (Real.summable_one_div_int_add_rpow (-a - 1) 2).2 one_lt_two
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.add h2)
  have key : ∀ t : ℝ, t ≠ 0 → 1 / (1 + t ^ 2) ≤ 1 / |t| ^ (2 : ℝ) := by
    intro t ht
    rw [Real.rpow_two, sq_abs]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have power_growth_estimate_of_le_pow : 0 ≤ 1 / |(m : ℝ) + (-a - 1)| ^ (2 : ℝ) := by positivity
  by_cases ht : (m : ℝ) - a = 0
  · rw [ht]
    have : (m : ℝ) + (-a - 1) = -1 := by linarith
    rw [this]
    norm_num
    positivity
  · have := key _ ht
    rw [show (m : ℝ) + -a = (m : ℝ) - a by ring]
    linarith

private lemma gaussian_mul_quadratic_sq_le (t X : ℝ) (hX : 1 ≤ X) :
    Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2 ≤ 2 * X ^ 2 := by
  have h_loc_24386 : 0 < X := by linarith
  set w := t ^ 2 / X with hw
  have hw0 : 0 ≤ w := by positivity
  have hπ : w ≤ Real.pi * t ^ 2 / X := by
    rw [hw, mul_div_assoc]
    exact le_mul_of_one_le_left hw0 (by linarith [Real.pi_gt_three])
  have he : Real.exp (-(Real.pi * t ^ 2 / X)) ≤ Real.exp (-w) := Real.exp_le_exp.2 (by linarith)
  have ht : 1 + t ^ 2 ≤ X * (1 + w) := by
    have : t ^ 2 = X * w := by rw [hw]; field_simp
    nlinarith
  have hq : (1 + w) ^ 2 ≤ 2 * Real.exp w := by
    nlinarith [Real.quadratic_le_exp_of_nonneg hw0]
  have h_loc_21868 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2
      ≤ Real.exp (-w) * (X * (1 + w)) ^ 2 := by
        gcongr
    _ = X ^ 2 * (Real.exp (-w) * (1 + w) ^ 2) := by ring
    _ ≤ X ^ 2 * (Real.exp (-w) * (2 * Real.exp w)) := by gcongr
    _ = 2 * X ^ 2 := by linear_combination (2 * X ^ 2) * h_loc_21868

private lemma gaussian_le_rational_majorant (t X : ℝ) (hX : 1 ≤ X) :
    Real.exp (-(Real.pi * t ^ 2 / X)) ≤ 2 * X ^ 2 * (1 / (1 + t ^ 2)) := by
  have h := gaussian_mul_quadratic_sq_le t X hX
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-(Real.pi * t ^ 2 / X))]

private lemma abs_mul_gaussian_le_bound (t X : ℝ) (hX : 1 ≤ X) :
    |t| * Real.exp (-(Real.pi * t ^ 2 / X)) ≤ 2 * X ^ 2 * (1 / (1 + t ^ 2)) := by
  have h := gaussian_mul_quadratic_sq_le t X hX
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he := Real.exp_pos (-(Real.pi * t ^ 2 / X))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc |t| * Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2)
      ≤ (1 + t ^ 2) * Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) := by gcongr
    _ = Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2 := by ring
    _ ≤ 2 * X ^ 2 := h

private lemma im_quadratic_form_real (τ : WittCoordinateLift g) (a : Fin g → ℝ) :
    ((fun j => (a j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ)).im = a ⬝ᵥ τ.map im *ᵥ a := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma theta_summand_gaussian_bound (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℝ) (n : Fin g → ℤ) :
    ‖lattice_theta_summand τ (fun i => (y i : ℂ)) n‖ = Real.exp (-(Real.pi *
      ((fun j => (n j : ℝ) - y (.inr j)) ⬝ᵥ τ.map im *ᵥ fun j => (n j : ℝ) - y (.inr j)))) := by
  have hu : (fun j => (n j : ℂ) - ((y (.inr j) : ℝ) : ℂ)) =
      fun j => (((n j : ℝ) - y (.inr j) : ℝ) : ℂ) := by
    funext j; push_cast; ring
  rw [lattice_theta_summand, ex, hu, Complex.norm_exp]
  congr 1
  have h1 := im_quadratic_form_real τ fun j => (n j : ℝ) - y (.inr j)
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.div_ofNat_im,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, h1]
  simp [dotProduct, Complex.im_sum]
  ring

private lemma norm_lattice_term_le_gaussian_prod (v : invariant_forms_submodule g) (X : ℝ) (hX : 1 ≤ X) (wed_100 : PolynomialExpressionBound v X) (y : coordinate_linear_map_2 g → ℝ)
    (n : Fin g → ℤ) :
    ‖lattice_theta_summand (sym v) (fun i => (y i : ℂ)) n‖ ≤
      ∏ j, Real.exp (-(Real.pi * ((n j : ℝ) - y (.inr j)) ^ 2 / X)) := by
  rw [theta_summand_gaussian_bound, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  set u : Fin g → ℝ := fun j => (n j : ℝ) - y (.inr j)
  have h_loc_24386 : 0 < X := by linarith
  have h := wed_100.2 u
  have hs : ∑ j, -(Real.pi * u j ^ 2 / X) = -(Real.pi * (u ⬝ᵥ u) / X) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib, sq]
  rw [hs, neg_le_neg_iff, div_le_iff₀ h_loc_24386]
  nlinarith [Real.pi_pos]

private lemma norm_theta_summand_le_prod (v : invariant_forms_submodule g) (X : ℝ) (hX : 1 ≤ X) (wed_100 : PolynomialExpressionBound v X) (y : coordinate_linear_map_2 g → ℝ)
    (n : Fin g → ℤ) :
    ‖lattice_theta_summand (sym v) (fun i => (y i : ℂ)) n‖ ≤
      (2 * X ^ 2) ^ g * ∏ j, 1 / (1 + ((n j : ℝ) - y (.inr j)) ^ 2) := by
  refine (norm_lattice_term_le_gaussian_prod v X hX wed_100 y n).trans ?_
  have hc : (2 * X ^ 2) ^ g = ∏ _j : Fin g, 2 * X ^ 2 := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
    fun j _ => gaussian_le_rational_majorant _ X hX

private lemma norm_theta_summand_le (v : invariant_forms_submodule g) (X : ℝ) (hX : 1 ≤ X) (wed_100 : PolynomialExpressionBound v X) (y : coordinate_linear_map_2 g → ℝ)
    (n : Fin g → ℤ) (k : Fin g) :
    ‖((n k : ℂ) - (y (.inr k) : ℂ)) * lattice_theta_summand (sym v) (fun i => (y i : ℂ)) n‖ ≤
      (2 * X ^ 2) ^ g * ∏ j, 1 / (1 + ((n j : ℝ) - y (.inr j)) ^ 2) := by
  have hk : ‖(n k : ℂ) - (y (.inr k) : ℂ)‖ = |(n k : ℝ) - y (.inr k)| := by
    have : (n k : ℂ) - (y (.inr k) : ℂ) = (((n k : ℝ) - y (.inr k) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hk]
  refine (mul_le_mul_of_nonneg_left (norm_lattice_term_le_gaussian_prod v X hX wed_100 y n) (abs_nonneg _)).trans ?_
  have hc : (2 * X ^ 2) ^ g = ∏ _j : Fin g, 2 * X ^ 2 := by simp
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine mul_le_mul (abs_mul_gaussian_le_bound _ X hX)
    (Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
      fun j _ => gaussian_le_rational_majorant _ X hX)
    (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) (by positivity)

theorem analytic_matrix_independence : analytic_family_independence_1 := by
  intro hb g y
  set yr : coordinate_linear_map_2 g → ℝ := fun i => (y i : ℝ)
  have hyc : (fun i => (y i : ℂ)) = fun i => ((yr i : ℝ) : ℂ) := by
    funext i; simp [yr]
  set M : (Fin g → ℤ) → ℝ := fun n => ∏ j, 1 / (1 + ((n j : ℝ) - yr (.inr j)) ^ 2)
  have hM : Summable M :=
    summable_product_integer_coordinates (fun j (m : ℤ) => 1 / (1 + ((m : ℝ) - yr (.inr j)) ^ 2))
      (fun j m => by positivity) fun j => summable_shifted_inv_quadratic _
  have bound : ∀ X : ℝ, ∑' n, (2 * X ^ 2) ^ g * M n = 2 ^ g * (∑' n, M n) * X ^ (2 * g) := by
    intro X
    rw [tsum_mul_left, mul_pow, pow_mul]; ring
  refine ⟨⟨fun v wed_100 => ?_, 2 ^ g * ∑' n, M n, 2 * g, fun v wed_100 X hX hS => ?_⟩,
    fun k => ⟨fun v wed_100 => ?_, 2 ^ g * ∑' n, M n, 2 * g, fun v wed_100 X hX hS => ?_⟩⟩
  · have hf : (fun v : invariant_forms_submodule g => exists_rational_intertwiner_of_weight_vanishing (sym v) y) = fun v => period_point_functional (sym v) fun i => (y i : ℂ) :=
      funext fun v => (hb g).1 _ y
    rw [hf]
    exact AnalyticAt.comp (g := fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => period_point_functional (sym p.1) p.2)
      (f := fun w : invariant_forms_submodule g => (w, fun i => (y i : ℂ))) ((hb g).2 v wed_100 _).1
      (analyticAt_id.prod analyticAt_const)
  · show ‖exists_rational_intertwiner_of_weight_vanishing (sym v) y‖ ≤ _
    rw [(hb g).1, hyc, ← bound X]
    exact tsum_of_norm_bounded (hM.mul_left _).hasSum fun n => norm_theta_summand_le_prod v X hX hS yr n
  · exact AnalyticAt.comp (g := fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => lifted_complex_coordinate (sym p.1) p.2 k)
      (f := fun w : invariant_forms_submodule g => (w, fun i => (y i : ℂ))) (((hb g).2 v wed_100 _).2.1 k)
      (analyticAt_id.prod analyticAt_const)
  · show ‖lifted_complex_coordinate (sym v) (fun i => (y i : ℂ)) k‖ ≤ _
    rw [hyc, ← bound X]
    exact tsum_of_norm_bounded (hM.mul_left _).hasSum fun n => norm_theta_summand_le v X hX hS yr n k

end SiegelGeometry.holds_for_admissible_forms
