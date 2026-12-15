import P.DeterminantProductEquationsAdd_M23005
import P.EquivariantCoordinateAlgebra_M59757

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g r : ℕ}

def eva_110 (y : power_series_order_ideal (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def siegel_lattice_integrality {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def coordinate_lift_mul_vec {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def restricted_theta_term (T : WittCoordinateLift (g + r)) (y : power_series_order_ideal (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (siegel_lattice_integrality (eva_110 y n) ⬝ᵥ T *ᵥ siegel_lattice_integrality (eva_110 y n) / 2 + ((eva_110 y n ⬝ᵥ coordinate_lift_mul_vec (y ∘ .inl) + coordinate_lift_mul_vec (y ∘ .inr) ⬝ᵥ coordinate_lift_mul_vec (y ∘ .inl) / 2 : ℝ) : ℂ))
def indexed_univariate_polynomial (y : power_series_order_ideal (g + r) → ℚ) : power_series_order_ideal g → ℚ := fun i => y (spe_100 g r (.inl i))
def map_polynomial_family_comp (y : power_series_order_ideal (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def local_number_field_estimate (y : power_series_order_ideal (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem minor_dot_product {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = siegel_lattice_integrality u ⬝ᵥ siegel_lattice_integrality v := by simp [dotProduct, siegel_lattice_integrality]

theorem lift_mul_vec {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : siegel_lattice_integrality (A *ᵥ v) = exists_nonzero_twisted_power_sum A *ᵥ siegel_lattice_integrality v := by
  ext i; simp [mulVec, dotProduct, siegel_lattice_integrality, exists_nonzero_twisted_power_sum]

theorem coordinate_lift_mul_vec_eq {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : coordinate_lift_mul_vec (A *ᵥ v) = exists_positive_trace_ratio A *ᵥ coordinate_lift_mul_vec v := by
  ext i; simp [mulVec, dotProduct, coordinate_lift_mul_vec, exists_positive_trace_ratio]

theorem rational_witness_eq_tsum (T : WittCoordinateLift (g + r)) (y : power_series_order_ideal (g + r) → ℚ) : exists_bounded_rational_witness T y = ∑' n, restricted_theta_term T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      siegel_lattice_integrality (eva_110 y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [siegel_lattice_integrality, eva_110, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inr)) := by funext j; simp [siegel_lattice_integrality, coordinate_lift_mul_vec]
  have hb : (fun j => (y (.inl j) : ℂ)) = siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inl)) := by funext j; simp [siegel_lattice_integrality, coordinate_lift_mul_vec]
  simp only []
  rw [hu, ha, hb, restricted_theta_term, ofReal_add, ofReal_div, minor_dot_product, minor_dot_product, neg_dotProduct]
  congr 1
  push_cast; ring

theorem dot_product_split {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem symmetric_lift_formula {T : WittCoordinateLift (g + r)} (hT : T.IsSymm) (y : power_series_order_ideal (g + r) → ℚ) (n : Fin g → ℤ) :
    restricted_theta_term T y n = theta_series_term_1 (local_component_lifting T) (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) (adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y))) n *
      ex (siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) + siegel_lattice_integrality (coordinate_lift_mul_vec (map_polynomial_family_comp y))) / 2) := by
  have e1 : siegel_lattice_integrality (eva_110 y n) ∘ Fin.castAdd r = exists_bounded_integer_scaling n - is_term_grouped_coefficients (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) := by
    funext i; simp only [siegel_lattice_integrality, eva_110, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : siegel_lattice_integrality (eva_110 y n) ∘ Fin.natAdd g = siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) := by funext i; simp [siegel_lattice_integrality, eva_110, coordinate_lift_mul_vec, local_number_field_estimate]
  have spe_100 : siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inr)) ∘ Fin.natAdd g = -siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) := by funext i; simp [siegel_lattice_integrality, coordinate_lift_mul_vec, local_number_field_estimate]
  have finite_prime_condition_of_max_valuation_diff : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      local_component_lifting T *ᵥ (u ∘ Fin.castAdd r) + adjoint_conjugate_bracket_coordinates T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => dot_product_split _ _
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (adjoint_conjugate_bracket_coordinates T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (dot_product_split _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [restricted_theta_term, theta_series_term_1, ← determinant_product_equations_add, ofReal_add, ofReal_div, minor_dot_product, minor_dot_product, dot_product_split, dot_product_split (siegel_lattice_integrality (eva_110 y n)),
    dot_product_split (siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inr))), finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, e1, e2, spe_100,
    show siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inl)) ∘ Fin.castAdd r = box_divisibility_of_separation (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) from rfl,
    show siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inr)) ∘ Fin.castAdd r = is_term_grouped_coefficients (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) from rfl,
    show siegel_lattice_integrality (coordinate_lift_mul_vec (y ∘ .inl)) ∘ Fin.natAdd g = siegel_lattice_integrality (coordinate_lift_mul_vec (map_polynomial_family_comp y)) from rfl]
  generalize exists_bounded_integer_scaling n - is_term_grouped_coefficients (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) = u
  generalize siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) = m
  congr 1
  have h : m ⬝ᵥ (adjoint_conjugate_bracket_coordinates T)ᵀ *ᵥ u = u ⬝ᵥ adjoint_conjugate_bracket_coordinates T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem summable_coordinate_norm {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) :
    Summable fun n => ‖restricted_theta_term T y n‖ := by
  have e : ∀ (x : power_series_order_ideal g → ℝ) z n, theta_series_term_1 (local_component_lifting T) x z n =
      number_field_prime_condition_16.term (local_component_lifting T) (Sum.elim (box_divisibility_of_separation x + z) (is_term_grouped_coefficients x)) n * ex (-(is_term_grouped_coefficients x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((exists_bounded_integer_scaling n - is_term_grouped_coefficients x) ⬝ᵥ local_component_lifting T *ᵥ (exists_bounded_integer_scaling n - is_term_grouped_coefficients x) / 2 + (exists_bounded_integer_scaling n - is_term_grouped_coefficients x) ⬝ᵥ (box_divisibility_of_separation x + z) +
      is_term_grouped_coefficients x ⬝ᵥ (box_divisibility_of_separation x + z) / 2) * _
    rw [theta_series_term_1, ← determinant_product_equations_add, dotProduct_add (is_term_grouped_coefficients x)]
    congr 1; ring
  simp only [symmetric_lift_formula hT.1, e, norm_mul]
  exact ((number_field_prime_condition_16.summable_norm_theta_term hT.2 _).mul_right _).mul_right _

theorem lattice_map_equivariant {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (m : Fin r → ℝ) : shifted_cyclic_ratio (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ m) = adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality m := by
  have hu : IsUnit ((local_component_lifting T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (shifted_ratio_real_part _ _) j).trans ?_) ((congrFun (shifted_ratio_imaginary_part _ _) j).trans ?_)
  · show ((((adjoint_conjugate_bracket_coordinates T).map re - (local_component_lifting T).map re * (((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im)) *ᵥ m) -
      (local_component_lifting T).map re *ᵥ ((-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, siegel_lattice_integrality]
  · show (-((local_component_lifting T).map im *ᵥ ((-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, siegel_lattice_integrality]

theorem theta_coordinate_expansion_1 {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) :
    exists_bounded_rational_witness T y = weight_lt_of_boundary_bound (local_component_lifting T) (coordinate_lift_mul_vec (indexed_univariate_polynomial y)) (elliptic_quotient_parameter T *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y)) *
      ex (siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) ⬝ᵥ (is_semisimple_ad_of_commuting T *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) + siegel_lattice_integrality (coordinate_lift_mul_vec (map_polynomial_family_comp y))) / 2) := by
  rw [rational_witness_eq_tsum, tsum_congr (symmetric_lift_formula hT.1 y), tsum_mul_right, symmetric_theta_factorization (τ := local_component_lifting T) hT.2.1, lattice_map_equivariant hT, mul_comm (ex _), mul_assoc,
    ← determinant_product_equations_add, show is_term_grouped_coefficients (elliptic_quotient_parameter T *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y)) = siegel_lattice_integrality ((elliptic_quotient_parameter T).toRows₂ *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y)) from rfl, lift_mul_vec, is_semisimple_ad_of_commuting]
  generalize siegel_lattice_integrality (coordinate_lift_mul_vec (local_number_field_estimate y)) = m
  generalize exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * adjoint_conjugate_bracket_coordinates T) *ᵥ m = V *ᵥ m ⬝ᵥ adjoint_conjugate_bracket_coordinates T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((adjoint_conjugate_bracket_coordinates T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ adjoint_conjugate_bracket_coordinates T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (filtered_prime_power_condition _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem analytic_matrix_evaluation (hA : holds_for_admissible_forms.analytic_independence_condition) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => exists_bounded_rational_witness (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (siegel_lattice_integrality (eva_110 y n) ⬝ᵥ Matrix.of T' *ᵥ siegel_lattice_integrality (eva_110 y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (siegel_lattice_integrality (eva_110 y n) ⬝ᵥ Matrix.of T' *ᵥ siegel_lattice_integrality (eva_110 y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((eva_110 y n ⬝ᵥ coordinate_lift_mul_vec (y ∘ .inl) + coordinate_lift_mul_vec (y ∘ .inr) ⬝ᵥ coordinate_lift_mul_vec (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, restricted_theta_term (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [restricted_theta_term, determinant_product_equations_add, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (eva_110 y n ⬝ᵥ eva_110 y n)) := fun n => by
    have h0 : 0 ≤ eva_110 y n ⬝ᵥ eva_110 y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖siegel_lattice_integrality (eva_110 y n) ⬝ᵥ Matrix.of A *ᵥ siegel_lattice_integrality (eva_110 y n)‖ ≤ (∑ a, |eva_110 y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, siegel_lattice_integrality, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, siegel_lattice_integrality, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r)) ∈ theta_coordinate_value_pow_four_transform g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [rational_witness_eq_tsum, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summable_coordinate_norm hT₁ y))).1
  rw [show restricted_theta_term (T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (eva_110 y n ⬝ᵥ eva_110 y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (siegel_lattice_integrality (eva_110 y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : WittCoordinateLift (g + r))) *ᵥ siegel_lattice_integrality (eva_110 y n)) =
      Real.pi * I * (siegel_lattice_integrality (eva_110 y n) ⬝ᵥ T *ᵥ siegel_lattice_integrality (eva_110 y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← minor_dot_product, smul_eq_mul]
    generalize eva_110 y n ⬝ᵥ eva_110 y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end is_admissible_matrix.B
