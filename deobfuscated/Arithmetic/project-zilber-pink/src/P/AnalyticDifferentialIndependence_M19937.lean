import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
import P.SummableLatticeProd_M97486
import P.NormDotProductLe_M62152

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology SiegelGeometry.holds_for_admissible_forms.PositiveDefiniteContinuity SiegelGeometry.holds_for_admissible_forms.MatrixMinors

variable {g : ℕ}

private def indexed_coordinate_vector (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def torsion_coordinate_value (n : Fin g → ℤ) : (invariant_forms_submodule g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (indexed_coordinate_vector n ⬝ᵥ sym e.1 *ᵥ indexed_coordinate_vector n / 2 + indexed_coordinate_vector n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, sym_add_smul_2, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, sym_smul_1, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma torsion_coordinate_value_eq (n : Fin g → ℤ) (e : invariant_forms_submodule g × (Fin g → ℂ)) :
    torsion_coordinate_value n e = 2 * Real.pi * I * (indexed_coordinate_vector n ⬝ᵥ sym e.1 *ᵥ indexed_coordinate_vector n / 2 + indexed_coordinate_vector n ⬝ᵥ e.2) :=
  rfl

private def linear_coordinates (y : coordinate_linear_map_2 g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def dual_coordinates (y : coordinate_linear_map_2 g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def invariant_form_eval (v : invariant_forms_submodule g) (y : coordinate_linear_map_2 g → ℂ) : ℂ :=
  ex (linear_coordinates y ⬝ᵥ sym v *ᵥ linear_coordinates y / 2 + linear_coordinates y ⬝ᵥ dual_coordinates y / 2)

private def complex_lattice_vector_2 (v : invariant_forms_submodule g) (y : coordinate_linear_map_2 g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ linear_coordinates y + dual_coordinates y

private lemma analytic_at_form_coordinate (k : right_index_finset g) (q : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ)) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (invariant_forms_submodule g) (coordinate_linear_map_2 g → ℂ))).analyticAt q

private lemma analytic_at_snd_coord (k : coordinate_linear_map_2 g) (q : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ)) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (invariant_forms_submodule g) (coordinate_linear_map_2 g → ℂ))).analyticAt q

private lemma analytic_at_sym_entry_1 (i j : Fin g) (q : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ)) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact analytic_at_form_coordinate _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact analytic_at_form_coordinate _ q

private lemma analytic_at_lattice_vector (q : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ)) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => complex_lattice_vector_2 p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => fun i => complex_lattice_vector_2 p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => analytic_at_sym_entry_1 i j q
  have h2 := fun k => analytic_at_snd_coord (g := g) k q
  simp only [complex_lattice_vector_2, Pi.add_apply, mulVec, dotProduct, linear_coordinates, dual_coordinates]
  fun_prop

private lemma analytic_at_form_pair (q : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ)) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => invariant_form_eval p.1 p.2) q := by
  have h1 := fun i j => analytic_at_sym_entry_1 (g := g) i j q
  have h2 := fun k => analytic_at_snd_coord (g := g) k q
  simp only [invariant_form_eval, ex, mulVec, dotProduct, linear_coordinates, dual_coordinates]
  fun_prop


private lemma theta_exponent_norm_le (n : Fin g → ℤ) :
    ‖torsion_coordinate_value n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖indexed_coordinate_vector n‖ ^ 2 + g * ‖indexed_coordinate_vector n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [torsion_coordinate_value_eq]
  have hQ := (norm_dot_product_le_1 (indexed_coordinate_vector n) (sym e.1 *ᵥ indexed_coordinate_vector n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sym_mul_vec_le e.1 (indexed_coordinate_vector n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := norm_dot_product_le_1 (indexed_coordinate_vector n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (indexed_coordinate_vector n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_loc_21736 : (g : ℝ) ^ 2 * ‖indexed_coordinate_vector n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖indexed_coordinate_vector n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖indexed_coordinate_vector n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖indexed_coordinate_vector n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have log_height_add_le_of_finrank_le : ‖indexed_coordinate_vector n ⬝ᵥ sym e.1 *ᵥ indexed_coordinate_vector n / 2 + indexed_coordinate_vector n ⬝ᵥ e.2‖ ≤
      ‖indexed_coordinate_vector n ⬝ᵥ sym e.1 *ᵥ indexed_coordinate_vector n‖ / 2 + ‖indexed_coordinate_vector n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖indexed_coordinate_vector n ⬝ᵥ sym e.1 *ᵥ indexed_coordinate_vector n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma im_lattice_quadratic_form_1 (A : WittCoordinateLift g) (n : Fin g → ℤ) :
    (indexed_coordinate_vector n ⬝ᵥ A *ᵥ indexed_coordinate_vector n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, indexed_coordinate_vector, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma norm_real_lattice_vector (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖indexed_coordinate_vector n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖indexed_coordinate_vector n j‖ := fun j => by simp [indexed_coordinate_vector]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (indexed_coordinate_vector n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma theta_exponent_re_le {v : invariant_forms_submodule g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (torsion_coordinate_value n (v, z)).re ≤ -(Real.pi * m * ‖indexed_coordinate_vector n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖indexed_coordinate_vector n‖ := by
  have twisted_real_part_cosine_bound : (torsion_coordinate_value n (v, z)).re = -(Real.pi * (indexed_coordinate_vector n ⬝ᵥ sym v *ᵥ indexed_coordinate_vector n).im) -
      2 * Real.pi * (indexed_coordinate_vector n ⬝ᵥ z).im := by
    rw [torsion_coordinate_value_eq]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [norm_real_lattice_vector, ← im_lattice_quadratic_form_1] at hQ
  have hL : -(indexed_coordinate_vector n ⬝ᵥ z).im ≤ g * (‖indexed_coordinate_vector n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_dot_product_le_1 _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [twisted_real_part_cosine_bound]
  nlinarith

private lemma lattice_vector_add_smul (v : invariant_forms_submodule g) (y η : coordinate_linear_map_2 g → ℂ) (s : ℂ) :
    complex_lattice_vector_2 v (y + s • η) = complex_lattice_vector_2 v y + s • complex_lattice_vector_2 v η := by
  have h1 : linear_coordinates (y + s • η) = linear_coordinates y + s • linear_coordinates η := by
    ext j; simp only [linear_coordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : dual_coordinates (y + s • η) = dual_coordinates y + s • dual_coordinates η := by
    ext j; simp only [dual_coordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [complex_lattice_vector_2, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma quadratic_phase_add_smul (v : invariant_forms_submodule g) (y η : coordinate_linear_map_2 g → ℂ) (s : ℂ) :
    invariant_form_eval v (y + s • η) = exp (2 * Real.pi * I *
      ((linear_coordinates y ⬝ᵥ sym v *ᵥ linear_coordinates y / 2 + linear_coordinates y ⬝ᵥ dual_coordinates y / 2) +
        s * (linear_coordinates η ⬝ᵥ sym v *ᵥ linear_coordinates y +
          (linear_coordinates η ⬝ᵥ dual_coordinates y + linear_coordinates y ⬝ᵥ dual_coordinates η) / 2) +
        s ^ 2 * (linear_coordinates η ⬝ᵥ sym v *ᵥ linear_coordinates η / 2 + linear_coordinates η ⬝ᵥ dual_coordinates η / 2))) := by
  have h1 : linear_coordinates (y + s • η) = linear_coordinates y + s • linear_coordinates η := by
    ext j; simp only [linear_coordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : dual_coordinates (y + s • η) = dual_coordinates y + s • dual_coordinates η := by
    ext j; simp only [dual_coordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := dot_mul_vec_comm_of_symm (sym_is_symmetric_1 v) (linear_coordinates y) (linear_coordinates η)
  rw [invariant_form_eval, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma symplectic_pairing_eq_dot_sub (η X : coordinate_linear_map_2 g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma theta_summand_eq_mul_exp (v : invariant_forms_submodule g) (y : coordinate_linear_map_2 g → ℂ) (n : Fin g → ℤ) :
    lattice_theta_summand (sym v) y n = invariant_form_eval v y * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) := by
  have hs := sym_is_symmetric_1 v
  have e1 : linear_coordinates y = fun j => -y (.inr j) := rfl
  have e2 : dual_coordinates y = fun j => y (.inl j) := rfl
  have spe_100 : indexed_coordinate_vector n = fun j => (n j : ℂ) := rfl
  simp only [lattice_theta_summand, invariant_form_eval, torsion_coordinate_value_eq, complex_lattice_vector_2, ex, e1, e2, spe_100]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma complex_transform_eq_exp_series (v : invariant_forms_submodule g) (y : coordinate_linear_map_2 g → ℂ) :
    period_point_functional (sym v) y = invariant_form_eval v y * ∑' n, exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) := by
  simp only [period_point_functional, theta_summand_eq_mul_exp, tsum_mul_left]

private lemma torsion_coordinate_exp_bound {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖indexed_coordinate_vector n‖) * Real.exp ((torsion_coordinate_value n (v, z)).re + r * ‖torsion_coordinate_value n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ exi_130 g := wed_100
  obtain ⟨m, hm, h_loc_22842⟩ := exists_pos_mul_norm_sq_le hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have h_loc_21209 : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((summable_lattice_prod_1 (fun x => (Real.exp_pos _).le)
    (summable_exp_neg_abs hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have lie_103 : 0 ≤ ‖indexed_coordinate_vector n‖ := norm_nonneg _
  have hnorm := theta_exponent_norm_le n
  have twisted_real_part_cosine_bound := theta_exponent_re_le h_loc_22842 n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖indexed_coordinate_vector n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖indexed_coordinate_vector n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖indexed_coordinate_vector n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖indexed_coordinate_vector n j‖ := by simp [indexed_coordinate_vector]
            rw [hj]
            exact norm_le_pi_norm (indexed_coordinate_vector n) j
        _ = g * ‖indexed_coordinate_vector n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg lie_103]
  have height_bound_prod : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [height_bound_prod, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖indexed_coordinate_vector n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖indexed_coordinate_vector n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖indexed_coordinate_vector n‖ ^ 2 + (D + 2) * ‖indexed_coordinate_vector n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖indexed_coordinate_vector n‖ ^ 2 + (D + 2) * ‖indexed_coordinate_vector n‖) =
        (Real.pi * m * ‖indexed_coordinate_vector n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖indexed_coordinate_vector n‖) * Real.exp ((torsion_coordinate_value n (v, z)).re + r * ‖torsion_coordinate_value n‖)
      ≤ Real.exp ‖indexed_coordinate_vector n‖ * Real.exp ((torsion_coordinate_value n (v, z)).re + r * ‖torsion_coordinate_value n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖indexed_coordinate_vector n‖]
    _ = Real.exp (‖indexed_coordinate_vector n‖ + ((torsion_coordinate_value n (v, z)).re + r * ‖torsion_coordinate_value n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma summable_exp_of_mem_ball {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma complex_coordinate_eq_theta_series (v : invariant_forms_submodule g) (y : coordinate_linear_map_2 g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)))
    (h2 : Summable fun n => indexed_coordinate_vector n j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y))) :
    lifted_complex_coordinate (sym v) y j = invariant_form_eval v y * (∑' n, indexed_coordinate_vector n j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) +
      linear_coordinates y j * ∑' n, exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y))) := by
  have h_loc_5629 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * lattice_theta_summand (sym v) y n =
      invariant_form_eval v y * (indexed_coordinate_vector n j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) +
        linear_coordinates y j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y))) := by
    intro n
    rw [theta_summand_eq_mul_exp]
    simp only [indexed_coordinate_vector, linear_coordinates]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * lattice_theta_summand (sym v) y n = _
  simp_rw [h_loc_5629]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma real_transform_eq_complex (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℚ) : exists_rational_intertwiner_of_weight_vanishing τ y = period_point_functional τ fun i => (y i : ℂ) := by
  simp only [exists_rational_intertwiner_of_weight_vanishing, period_point_functional, lattice_theta_summand]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma analytic_at_sym_transform (hM : analytic_independence_condition) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (y : coordinate_linear_map_2 g → ℂ) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => period_point_functional (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := torsion_coordinate_exp_bound wed_100 (complex_lattice_vector_2 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((torsion_coordinate_value n (v, complex_lattice_vector_2 v y)).re + r * ‖torsion_coordinate_value n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (indexed_coordinate_vector n)]
  have hG := (hM (invariant_forms_submodule g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) torsion_coordinate_value
    (v, complex_lattice_vector_2 v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => (p.1, complex_lattice_vector_2 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analytic_at_lattice_vector _)
  refine ((analytic_at_form_pair (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show invariant_form_eval p.1 p.2 * ∑' n, 1 * exp (torsion_coordinate_value n (p.1, complex_lattice_vector_2 p.1 p.2)) =
    period_point_functional (sym p.1) p.2
  rw [complex_transform_eq_exp_series]
  simp only [one_mul]

private lemma differentiable_at_lifted_coordinate (hM : analytic_independence_condition) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (y : coordinate_linear_map_2 g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => lifted_complex_coordinate (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := torsion_coordinate_exp_bound wed_100 (complex_lattice_vector_2 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((torsion_coordinate_value n (v, complex_lattice_vector_2 v y)).re + r * ‖torsion_coordinate_value n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (indexed_coordinate_vector n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖indexed_coordinate_vector n j‖ * Real.exp ((torsion_coordinate_value n (v, complex_lattice_vector_2 v y)).re + r * ‖torsion_coordinate_value n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (indexed_coordinate_vector n) j]
  have hG := (hM (invariant_forms_submodule g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) torsion_coordinate_value
    (v, complex_lattice_vector_2 v y) r hr hs1).1
  have hH := (hM (invariant_forms_submodule g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => indexed_coordinate_vector n j) torsion_coordinate_value
    (v, complex_lattice_vector_2 v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => (p.1, complex_lattice_vector_2 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analytic_at_lattice_vector _)
  have hu : AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => linear_coordinates p.2 j) (v, y) :=
    (analytic_at_snd_coord _ (v, y)).neg
  refine ((analytic_at_form_pair (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, complex_lattice_vector_2 p.1 p.2) ∈ Metric.ball (v, complex_lattice_vector_2 v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [complex_coordinate_eq_theta_series p.1 p.2 j (by simpa using summable_exp_of_mem_ball hs1 hp) (summable_exp_of_mem_ball hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma lifted_symplectic_derivative (hM : analytic_independence_condition) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (y : coordinate_linear_map_2 g → ℂ) (η : coordinate_linear_map_2 g → ℂ) :
    fderiv ℂ (period_point_functional (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ lifted_complex_coordinate (sym v) y + (period_point_functional (sym v) y / 2) • y)) := by
  have hτ := sym_is_symmetric_1 v
  obtain ⟨r, hr, hs⟩ := torsion_coordinate_exp_bound wed_100 (complex_lattice_vector_2 v y)
  set e0 : invariant_forms_submodule g × (Fin g → ℂ) := (v, complex_lattice_vector_2 v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((torsion_coordinate_value n e0).re + r * ‖torsion_coordinate_value n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (indexed_coordinate_vector n)]
  obtain ⟨hA, hD⟩ := hM (invariant_forms_submodule g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) torsion_coordinate_value e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : invariant_forms_submodule g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (torsion_coordinate_value n e) with hG
  have hsj : ∀ j, Summable fun n => indexed_coordinate_vector n j * exp (torsion_coordinate_value n e0) := fun j =>
    summable_exp_of_mem_ball (c := fun n => indexed_coordinate_vector n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (indexed_coordinate_vector n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (torsion_coordinate_value n e0) := by
    simpa using summable_exp_of_mem_ball hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, indexed_coordinate_vector n j * exp (torsion_coordinate_value n e0) with hS
  set P := invariant_form_eval v y with hP
  have hW : lifted_complex_coordinate (sym v) y = P • (S + G e0 • linear_coordinates y) := by
    ext j
    rw [complex_coordinate_eq_theta_series v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : period_point_functional (sym v) y = P * G e0 := complex_transform_eq_exp_series v y
  set w : invariant_forms_submodule g × (Fin g → ℂ) := (0, complex_lattice_vector_2 v η) with hw
  have h_le_1648 : fderiv ℂ G e0 w = 2 * Real.pi * I * (complex_lattice_vector_2 v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (complex_lattice_vector_2 v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [torsion_coordinate_value_eq, hw, sym_zero_2, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indexed_coordinate_vector]
    ring
  have hdiff : DifferentiableAt ℂ (period_point_functional (sym v)) y := by
    have h := (analytic_at_sym_transform hM wed_100 y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : coordinate_linear_map_2 g → ℂ => ((v, y') : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have h_loc_17868 : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => period_point_functional (sym v) (y + s • η)) (fderiv ℂ (period_point_functional (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_loc_17868 (by simp)
  set entry_condition := linear_coordinates y ⬝ᵥ sym v *ᵥ linear_coordinates y / 2 + linear_coordinates y ⬝ᵥ dual_coordinates y / 2 with h_ne_zero_368
  set has_maximal_galois_displacement := linear_coordinates η ⬝ᵥ sym v *ᵥ linear_coordinates y +
    (linear_coordinates η ⬝ᵥ dual_coordinates y + linear_coordinates y ⬝ᵥ dual_coordinates η) / 2 with h_loc_3705
  set weighted_value_condition := linear_coordinates η ⬝ᵥ sym v *ᵥ linear_coordinates η / 2 + linear_coordinates η ⬝ᵥ dual_coordinates η / 2 with h_le_3344
  have h_loc_24996 : (fun s : ℂ => period_point_functional (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (entry_condition + s * has_maximal_galois_displacement + s ^ 2 * weighted_value_condition)) * G (e0 + s • w) := by
    funext s
    rw [complex_transform_eq_exp_series, quadratic_phase_add_smul, lattice_vector_add_smul]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (entry_condition + s * has_maximal_galois_displacement + s ^ 2 * weighted_value_condition)))
      (exp (2 * Real.pi * I * entry_condition) * (2 * Real.pi * I * has_maximal_galois_displacement)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (entry_condition + s * has_maximal_galois_displacement + s ^ 2 * weighted_value_condition))
        (2 * Real.pi * I * has_maximal_galois_displacement) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const has_maximal_galois_displacement).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const weighted_value_condition)).const_add entry_condition).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have h_loc_3716 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have h_loc_20603 : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_loc_3716 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (entry_condition + s * has_maximal_galois_displacement + s ^ 2 * weighted_value_condition)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * entry_condition) * (2 * Real.pi * I * has_maximal_galois_displacement) * G e0 +
        exp (2 * Real.pi * I * entry_condition) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul h_loc_20603 using 1
    simp
  rw [← h_loc_24996] at h2
  rw [h1.unique h2, h_le_1648, hW, hT]
  have hPQ : exp (2 * Real.pi * I * entry_condition) = P := rfl
  rw [hPQ, symplectic_pairing_eq_dot_sub]
  have e1 : (fun j => η (Sum.inr j)) = -linear_coordinates η := by ext j; simp [linear_coordinates]
  have e2 : (fun j => η (Sum.inl j)) = dual_coordinates η := rfl
  have spe_100 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • dual_coordinates y := by
    intro V c; ext j; simp [fromRows_mulVec, dual_coordinates]
  have finite_prime_condition_of_max_valuation_diff : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • linear_coordinates y := by
    intro V c; ext j; simp [fromRows_mulVec, linear_coordinates, sub_eq_add_neg]
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_3705]
  have shifted_commutator_sandwich_eq_zero : (sym v *ᵥ linear_coordinates η) ⬝ᵥ S = linear_coordinates η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, dot_mul_vec_comm_of_symm hτ]
  have mul_106 : linear_coordinates y ⬝ᵥ dual_coordinates η = dual_coordinates η ⬝ᵥ linear_coordinates y := dotProduct_comm _ _
  simp only [complex_lattice_vector_2, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, shifted_commutator_sandwich_eq_zero, mul_106]
  ring

private lemma lifted_coordinate_scale {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (y : coordinate_linear_map_2 g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      lifted_complex_coordinate (sym v) (y + fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ t) = κ • (lifted_complex_coordinate (sym v) y - period_point_functional (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := torsion_coordinate_exp_bound wed_100 (complex_lattice_vector_2 v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖indexed_coordinate_vector n‖) →
      Summable fun n => c n * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) := fun c hc =>
    summable_exp_of_mem_ball (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => indexed_coordinate_vector n j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) := fun j =>
    hle (fun n => indexed_coordinate_vector n j) (fun n => (norm_le_pi_norm (indexed_coordinate_vector n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => lattice_theta_summand (sym v) y n := by
    simp_rw [theta_summand_eq_mul_exp]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * lattice_theta_summand (sym v) y n := by
    intro j
    have h_loc_5629 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * lattice_theta_summand (sym v) y n =
        invariant_form_eval v y * (indexed_coordinate_vector n j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y)) +
          linear_coordinates y j * exp (torsion_coordinate_value n (v, complex_lattice_vector_2 v y))) := by
      intro n
      rw [theta_summand_eq_mul_exp]
      simp only [indexed_coordinate_vector, linear_coordinates]
      ring
    simp_rw [h_loc_5629]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : WittCoordinateLift g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (sym_is_symmetric_1 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, lattice_theta_summand τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * lattice_theta_summand τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [lattice_theta_summand, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * lattice_theta_summand τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * lattice_theta_summand τ y n - t j * lattice_theta_summand τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * lattice_theta_summand τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lifted_complex_coordinate, period_point_functional]
  ring

theorem analytic_differential_independence : analytic_independence_condition_10 := fun hM _ =>
  ⟨fun τ y => real_transform_eq_complex τ y, fun _ wed_100 y =>
    ⟨analytic_at_sym_transform hM wed_100 y, fun j => differentiable_at_lifted_coordinate hM wed_100 y j, fun η => lifted_symplectic_derivative hM wed_100 y η,
      fun t => lifted_coordinate_scale wed_100 y t⟩⟩

end SiegelGeometry.holds_for_admissible_forms
