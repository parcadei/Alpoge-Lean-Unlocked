import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace Sym_100.ContinuousMatrices_1
open Matrix Complex differential_continuity_condition Sym_100.B
open scoped ComplexOrder
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system coefficientNorm_1 finite_type_of_open_fiber_point)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis)

section
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def val_166 (f : ι → X) : Prop := ∃ K, IsCompact K ∧ ∀ i, f i ∈ K
theorem val_166.map {f : ι → X} (h : val_166 f) {φ : X → Y} (c : Continuous φ) {f' : ι → Y} (e : ∀ i, f' i = φ (f i)) : val_166 f' :=
  let ⟨_, a, b⟩ := h; ⟨_, a.image c, fun i => ⟨_, b i, (e i).symm⟩⟩
theorem val_166.witt_filtration_finset_prod {f : ι → X} {f' : ι → Y} (h : val_166 f) (h' : val_166 f') : val_166 fun i => (f i, f' i) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.prod a', fun i => ⟨b i, b' i⟩⟩
theorem val_166.wei_100 {α : Type} {f : ι → α → X} (h : ∀ a, val_166 fun i => f i a) : val_166 f := by
  choose K a b using h
  exact ⟨_, isCompact_univ_pi a, fun i p _ => b p i⟩
theorem val_166.le {f : ι → ℝ} (h : val_166 f) : ∃ C, ∀ i, f i ≤ C :=
  let ⟨_, a, b⟩ := h; let ⟨C, e⟩ := a.bddAbove; ⟨C, fun i => e (b i)⟩
theorem val_166.eventually_submatrix_height_bounded {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ι → E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : val_166 f :=
  ⟨_, isCompact_closedBall 0 C, fun i => mem_closedBall_zero_iff.2 (h i)⟩
theorem val_166.valuation_condition_of_map {κ : Type} [Fintype κ] {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (j : Function.Injective φ)
    {f : ι → Fin n → ℝ} (h : val_166 fun i => φ (f i)) : val_166 f := by
  obtain ⟨l, e⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  exact h.map l.continuous_of_finiteDimensional fun i => (LinearMap.congr_fun e (f i)).symm
end

theorem derivation_coordinate_valuation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {N M : E → ℝ} (cN : Continuous N)
    (scaled_observable_family : Continuous M) (hN : ∀ (t : ℝ) w, N (t • w) = t * t * N w) (hM : ∀ (t : ℝ) w, M (t • w) = t * M w)
    (p : ∀ w ≠ 0, 0 < N w) : ∃ C, ∀ w, N w ≤ M w → ‖w‖ ≤ C := by
  have p' : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < N u := fun u h => p u (Metric.ne_of_mem_sphere h one_ne_zero)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (scaled_observable_family.continuousOn.div cN.continuousOn fun u h => (p' u h).ne')
  refine ⟨max C 0, fun w e => ?_⟩
  rcases (norm_nonneg w).eq_or_lt with z | z
  · exact z ▸ le_max_right _ _
  have s : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.ne']
  refine le_max_of_le_left (le_trans ((le_div_iff₀ (p' _ s)).2 ?_) (h ⟨_, s, rfl⟩))
  rw [hN, hM, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  exact mul_le_mul_of_nonneg_left e (inv_pos.2 z).le

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev com_124 : Matrix κ κ ℝ →+* Matrix κ κ ℂ := ofRealHom.mapMatrix
theorem conj_transpose_complexify (A : Matrix κ κ ℝ) : (com_124 A)ᴴ = com_124 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
def BoundedMatrixComparison (q : Matrix κ κ ℂ) : Prop := ∃ R : Matrix κ κ ℂ, IsUnit R.det ∧ q = Rᴴ * R

open scoped MatrixOrder in
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv {q : Matrix κ κ ℝ} (h : q.PosDef) : BoundedMatrixComparison (com_124 q) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  exact ⟨com_124 B, by rw [← RingHom.map_det]; exact hB.map _, by rw [map_mul, conj_transpose_complexify]; rfl⟩

def admissible_weight_valuation_bound_1 (q q' A : Matrix κ κ ℂ) : ℝ := (Aᴴ * (q * A * q')).trace.re

theorem weight_nonneg_and_pos {q q' : Matrix κ κ ℂ} (h : BoundedMatrixComparison q) (h' : BoundedMatrixComparison q') (A : Matrix κ κ ℂ) :
    0 ≤ admissible_weight_valuation_bound_1 q q' A ∧ (A ≠ 0 → 0 < admissible_weight_valuation_bound_1 q q' A) := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨R, r, rfl⟩ := h'
  have e : (Aᴴ * (Sᴴ * S * A * (Rᴴ * R))).trace = ((S * A * Rᴴ)ᴴ * (S * A * Rᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have p := nonneg_iff.1 (posSemidef_conjTranspose_mul_self (S * A * Rᴴ)).trace_nonneg
  rw [admissible_weight_valuation_bound_1, e]
  refine ⟨p.1, fun a => p.1.lt_of_ne fun z => a ?_⟩
  have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext z.symm p.2.symm)
  rwa [((isUnit_iff_isUnit_det _).2 (by rw [det_conjTranspose]; exact r.star)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 s).mul_right_eq_zero] at this

theorem norm_le_of_trace_bound {n : ℕ} (ρ : (Fin n → ℂ) →ₗ[ℂ] Matrix κ κ ℂ) (j : Function.Injective ρ) {q q' : Matrix κ κ ℂ} (h : BoundedMatrixComparison q)
    (h' : BoundedMatrixComparison q') (X : Matrix κ κ ℂ) : ∃ C, ∀ w, admissible_weight_valuation_bound_1 q q' (ρ w) ≤ ((ρ w)ᴴ * X).trace.re → ‖w‖ ≤ C := by
  have c := ρ.continuous_of_finiteDimensional
  refine derivation_coordinate_valuation (continuous_re.comp (c.matrix_conjTranspose.matrix_mul
    ((continuous_const.matrix_mul c).matrix_mul continuous_const)).matrix_trace)
    (continuous_re.comp (c.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace) (fun t w => ?_) (fun t w => ?_)
    fun w a => (weight_nonneg_and_pos h h' _).2 fun z => a (j (z.trans ρ.map_zero.symm))
  · simp only [admissible_weight_valuation_bound_1, LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul, mul_assoc]
  · simp only [LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul]

theorem trace_eq_nat_le_finrank {F : Type} [Field F] {e : Matrix κ κ F} (h : e * e = e) : e.trace = e.rank := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, p.trace]; rfl

theorem interpolation_bound_of_height {G : Matrix κ κ ℂ} (h : G.rank = Fintype.card κ) : G.det ≠ 0 := fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  have := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← h] at this
  exact a ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (add_eq_left.1 this)) v b)

theorem exists_admissible_scale_index {Y Y₀ A A₁ A₂ : Matrix κ κ ℂ} (s : Y * Y = -1) (s₀ : Y₀ * Y₀ = -1) (e : Y * A - A * Y = (2 : ℂ) • I • A)
    (e₁ : Y₀ * A - A * Y₀ = (2 : ℂ) • A₁) (e₂ : Y₀ * A₁ - A₁ * Y₀ = (2 : ℂ) • A₂) :
    (Y + Y₀) * A * (Y + Y₀) = (2 : ℂ) • (-A₂ - I • A₁) := by
  have a := congrArg (Y * ·) e
  have b := congrArg (· * Y) e
  have a₁ := congrArg (Y₀ * ·) e₁
  have b₁ := congrArg (· * Y₀) e₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, s, s₀, neg_mul, one_mul] at a a₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc A, s, s₀, mul_neg, mul_one] at b b₁
  have z : Y * A + A * Y = 0 := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
    show ((2 : ℂ) * I) • _ = ((2 : ℂ) * I) • _
    linear_combination (norm := module) -a - b)
  have l : Y * A = I • A := by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • z
  have r : A * Y = -(I • A) := by linear_combination (norm := module) z - l
  have y : Y * A * Y = A := by rw [eq_neg_of_add_eq_zero_left z, neg_mul, mul_assoc, s, mul_neg, mul_one, neg_neg]
  rw [add_mul, add_mul, mul_add, mul_add, y, l, mul_assoc Y₀ A Y, r, mul_neg, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) (-I) • e₁ - e₂ - (2 : ℂ)⁻¹ • a₁ + (2 : ℂ)⁻¹ • b₁

def thi_100 (D : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (-(D * D) - I • D)

variable {D K : Matrix κ κ ℂ} {d : Type} {B : Matrix κ d ℂ}
theorem mul_frame_eq_imaginary_smul (h : D ^ 3 = -D) : D * thi_100 D = I • thi_100 D := by
  rw [pow_three] at h
  simp only [thi_100, Matrix.mul_smul, mul_sub, mul_neg, h]
  match_scalars
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  · ring
theorem frame_matrix_mul (h : D * B = I • B) : thi_100 D * B = B := by
  simp only [thi_100, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem frame_matrix_intertwine (k : Dᴴ * K + K * D = 0) (h : D * B = I • B) : Bᴴ * K * thi_100 D = Bᴴ * K := by
  have e : Bᴴ * K * D = I • (Bᴴ * K) := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right k, Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
  simp only [thi_100, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem norm_entry_le_twice_frame_norm (A : Matrix κ κ ℝ) (p q : κ) : ‖A p q‖ ≤ 2 * ‖thi_100 (com_124 A) p q‖ := by
  have e : A p q = -(2 * (thi_100 (com_124 A) p q).im) := by
    rw [thi_100, ← map_mul]; generalize A * A = M; simp
  rw [e, norm_neg, norm_mul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two
end

variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem complexify_scaled_form : com_124 (scaled_mul_mem_filtration L ℝ) = scaled_mul_mem_filtration L ℂ := Matrix.ext fun _ _ => ofReal_intCast _
theorem scaled_matrix_self_adjoint : (scaled_mul_mem_filtration L ℂ)ᴴ = scaled_mul_mem_filtration L ℂ := by rw [← complexify_scaled_form, conj_transpose_complexify, scaled_mul_mem_filtration_transpose]
theorem ad_kernel_stable (x : Fin n → ℝ) : (com_124 (ad L ℝ x))ᴴ * scaled_mul_mem_filtration L ℂ + scaled_mul_mem_filtration L ℂ * com_124 (ad L ℝ x) = 0 := by
  rw [conj_transpose_complexify, ← complexify_scaled_form, ← map_mul, ← map_mul, ← map_add, ad_skew_adjoint_1, map_zero]
theorem mem_of_coordinate_extension {x : Fin n → ℝ} (h : x ∈ homogeneous_system_of_integral_extension L) : com_124 (ad L ℝ x) ^ 3 = -com_124 (ad L ℝ x) := by rw [← map_pow, h.1, map_neg]

theorem sum_100 {x : Fin n → ℝ} {B : DifferentialGeneratingSystem L J₀} (h : IntegralDifferentialBasis L J₀ x B) : ((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B).det ≠ 0 := by
  obtain ⟨R, r, e⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv (connectedComponentIn_subset _ _ h.1).2
  have h2 : com_124 (ad L ℝ x) * of B = I • of B := h.2.1
  have : scaled_mul_mem_filtration L ℂ * of B = Rᴴ * R * of B := by
    rw [← e, map_neg, map_mul, complexify_scaled_form, two_smul, map_add, map_add, map_one, map_pow, sq, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg]
    congr 1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    match_scalars
    linear_combination 2 * I_mul_I
  refine interpolation_bound_of_height ?_
  rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul,
    rank_conjTranspose_mul_self, rank_mul_eq_right_of_isUnit_det _ _ r, h.2.2, Fintype.card_fin]

theorem matrix_polynomial_estimate_3 {B : DifferentialGeneratingSystem L J₀} (h : IntegralDifferentialBasis L J₀ J₀ B) :
    thi_100 (com_124 (ad L ℝ J₀)) = of B * (((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B)⁻¹ * ((of B)ᴴ * scaled_mul_mem_filtration L ℂ)) := by
  have p := connectedComponentIn_subset _ _ h.1
  have a := frame_matrix_mul (D := com_124 _) h.2.1
  have b := frame_matrix_intertwine (ad_kernel_stable J₀) h.2.1
  have c := frame_matrix_mul (mul_frame_eq_imaginary_smul (mem_of_coordinate_extension p))
  have i := nonsing_inv_mul _ (sum_100 h).isUnit
  rw [← Matrix.mul_assoc] at i
  have t := trace_eq_nat_le_finrank (e := -(ad L ℝ J₀ * ad L ℝ J₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank ≤ (ad L ℝ J₀).rank := by rw [← mul_neg]; exact rank_mul_le_left _ _
  have sum_vanishes_iff_on_uniqueness_sets : (thi_100 (com_124 (ad L ℝ J₀))).trace.re = 2⁻¹ * (-(ad L ℝ J₀ * ad L ℝ J₀)).trace := by
    rw [thi_100, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  generalize ((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B)⁻¹ = H at *
  generalize (of B)ᴴ * scaled_mul_mem_filtration L ℂ = E at *
  have u := congrArg re (trace_eq_nat_le_finrank (e := thi_100 (com_124 (ad L ℝ J₀)) - of B * (H * E)) (by
    rw [mul_sub, sub_mul, sub_mul, c, ← Matrix.mul_assoc (thi_100 _), a, Matrix.mul_assoc, Matrix.mul_assoc, b,
      Matrix.mul_assoc, ← Matrix.mul_assoc (H * E), i, Matrix.one_mul, sub_self, sub_zero]))
  rw [trace_sub, trace_mul_comm, i, trace_one, sub_re, sum_vanishes_iff_on_uniqueness_sets, t, Fintype.card_fin, natCast_re, natCast_re] at u
  have v : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank = 2 * ((thi_100 (com_124 (ad L ℝ J₀)) - of B * (H * E)).rank + mollify_support_and_fderiv L J₀) := by
    have : ((-(ad L ℝ J₀ * ad L ℝ J₀)).rank : ℝ) = 2 * ((thi_100 (com_124 (ad L ℝ J₀)) - of B * (H * E)).rank + mollify_support_and_fderiv L J₀) := by
      linarith
    exact_mod_cast this
  have w : (thi_100 (com_124 (ad L ℝ J₀)) - of B * (H * E)).rank = 0 := by
    have : mollify_support_and_fderiv L J₀ = (ad L ℝ J₀).rank / 2 := rfl
    omega
  exact sub_eq_zero.1 (toLin'.injective ((LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 w)).trans (map_zero _).symm))

variable (c : SeparatingFormFamily L J₀ g m)

theorem ad_mem_of_subspace_bound (x : Fin n → ℝ) (w : Fin n → ℂ) :
    com_124 (c.mul_vec_mem_ideal x) * real_linear_combination ℂ c w - real_linear_combination ℂ c w * com_124 (c.mul_vec_mem_ideal x) = (2 : ℂ) • real_linear_combination ℂ c (com_124 (ad L ℝ x) *ᵥ w) := by
  have e : com_124 (c.mul_vec_mem_ideal x) = real_linear_combination ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + residue_subspace_element ℂ c fun i => c.t i := by
    rw [map_smul, translation_cocycle_identity]
    ext p q; simp [real_linear_combination, residue_subspace_element, Fintype.linearCombination_apply, Matrix.sum_apply]
  have a : com_124 (ad L ℝ x) = matrix_to_derivation_polynomial L ℂ fun i => x i := by
    ext p q; simp [← ad_eq_structure_matrix, ad, Matrix.sum_apply]
  have := mul_add_residue_expansion c ((2 : ℂ) • fun i => (x i : ℂ)) w (fun i => c.t i) 0
  rwa [map_zero, add_zero, ← e, ad_eq_structure_matrix, map_smul, smul_mulVec, map_smul, ← a] at this

theorem complexified_matrix_square_neg_one (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    BoundedMatrixComparison (-(com_124 (J _ ℝ) * com_124 (complex_of_rooted_direction_system τ))) ∧ BoundedMatrixComparison (-(com_124 (complex_of_rooted_direction_system τ) * com_124 (J _ ℝ))) ∧ com_124 (complex_of_rooted_direction_system τ) * com_124 (complex_of_rooted_direction_system τ) = -1 := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  have a := deriv_eval_eq_sum_linear_coeff_mul_deriv p
  rw [finite_type_of_open_fiber_point, map_neg, map_mul] at a
  refine ⟨a, ?_, by rw [← map_mul, s, map_neg, map_one]⟩
  obtain ⟨R, r, e⟩ := a
  refine ⟨R * com_124 (J _ ℝ), by rw [det_mul, ← RingHom.map_det]; exact r.mul ((isUnit_det_J _ _).map _), ?_⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, ← e, conj_transpose_complexify, J_transpose, map_neg, neg_mul, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc, ← map_mul com_124 (J _ ℝ), J_squared, map_neg, map_one, neg_mul, neg_mul, one_mul]

theorem addition_formula_derivatives (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {x : Fin n → ℝ} (h : c.LocalAutomorphismCompatibility τ x) {w : Fin n → ℂ} (e : com_124 (ad L ℝ x) *ᵥ w = I • w) :
    admissible_weight_valuation_bound_1 (-(com_124 (J _ ℝ) * com_124 (complex_of_rooted_direction_system c.τ₀))) (-(com_124 (complex_of_rooted_direction_system c.τ₀) * com_124 (J _ ℝ))) (real_linear_combination ℂ c w) ≤
      ((real_linear_combination ℂ c w)ᴴ * (com_124 (J _ ℝ) * (4 : ℂ) • real_linear_combination ℂ c (thi_100 (com_124 (ad L ℝ J₀)) *ᵥ w) * com_124 (J _ ℝ))).trace.re := by
  obtain ⟨a, b, s⟩ := complexified_matrix_square_neg_one l1 h.1.1
  obtain ⟨a₀, b₀, s₀⟩ := complexified_matrix_square_neg_one l1 c.mem
  have f := exists_admissible_scale_index s s₀ (A := real_linear_combination ℂ c w) (by rw [h.2, ad_mem_of_subspace_bound, e, map_smul]) (by rw [(local_automorphism_compatibility c l1).2, ad_mem_of_subspace_bound])
    (by rw [(local_automorphism_compatibility c l1).2, ad_mem_of_subspace_bound])
  have : (4 : ℂ) • real_linear_combination ℂ c (thi_100 (com_124 (ad L ℝ J₀)) *ᵥ w) = (com_124 (complex_of_rooted_direction_system τ) + com_124 (complex_of_rooted_direction_system c.τ₀)) * real_linear_combination ℂ c w * (com_124 (complex_of_rooted_direction_system τ) + com_124 (complex_of_rooted_direction_system c.τ₀)) := by
    rw [f, thi_100, smul_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, map_smul, map_sub, map_neg, map_smul]
    module
  have p1 := (weight_nonneg_and_pos a b (real_linear_combination ℂ c w)).1
  have p2 := (weight_nonneg_and_pos a₀ b (real_linear_combination ℂ c w)).1
  have projection_eq_of_bracket_eq_zero := (weight_nonneg_and_pos a b₀ (real_linear_combination ℂ c w)).1
  simp only [this, admissible_weight_valuation_bound_1, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_assoc, trace_add, add_re] at p1 p2 projection_eq_of_bracket_eq_zero ⊢
  linarith

theorem residue_bound_le_log_mean_abs (τ : WittCoordinateLift g) : 1 ≤ hom_200 τ ∧ ∀ p q, |complex_of_rooted_direction_system τ p q| ≤ hom_200 τ := by
  have e : hom_200 τ = 1 + ∑ q, ∑ p, complex_of_rooted_direction_system τ p q * complex_of_rooted_direction_system τ p q := rfl
  have z : ∀ q ∈ Finset.univ, 0 ≤ ∑ p, complex_of_rooted_direction_system τ p q * complex_of_rooted_direction_system τ p q := fun q _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨e ▸ le_add_of_nonneg_right (Finset.sum_nonneg z), fun p q => ?_⟩
  have := (Finset.single_le_sum (f := fun p => complex_of_rooted_direction_system τ p q * complex_of_rooted_direction_system τ p q) (fun p _ => mul_self_nonneg _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum z (Finset.mem_univ q))
  rw [e, abs_le]
  constructor <;> nlinarith

variable {c} {τ : WittCoordinateLift g} {x : Fin n → ℝ} {B₀ B : DifferentialGeneratingSystem L J₀}

theorem inj (l1 : coefficientNorm_1) (f : IntegralDifferentialBasis L J₀ J₀ B₀) (h : c.LocalAutomorphismCompatibility τ x) {W : Matrix (Fin n) (Fin n) ℂ}
    (e : com_124 (ad L ℝ x) * W = I • W) (z : (of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * W = 0) : W = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
  obtain ⟨a₀, b₀, -⟩ := complexified_matrix_square_neg_one l1 c.mem
  have k := addition_formula_derivatives c l1 h (w := W *ᵥ v) (by rw [mulVec_mulVec, e, smul_mulVec])
  rw [mulVec_mulVec, matrix_polynomial_estimate_3 f, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ W, z, Matrix.mul_zero, Matrix.mul_zero,
    zero_mulVec, map_zero, smul_zero, mul_zero, zero_mul, mul_zero, trace_zero, zero_re] at k
  rw [zero_mulVec, real_linear_combination_injective c ((not_not.1 fun a => k.not_gt ((weight_nonneg_and_pos a₀ b₀ _).2 a)).trans (map_zero _).symm)]

theorem exists_rescaled_parameter_bounds (l1 : coefficientNorm_1) (f₀ : IntegralDifferentialBasis L J₀ J₀ B₀) (h : c.LocalAutomorphismCompatibility τ x) (f : IntegralDifferentialBasis L J₀ x B)
    (e : (of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B = (of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀) :
    ((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B).det • thi_100 (com_124 (ad L ℝ x)) =
      of B * (adjugate ((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B) * ((of B)ᴴ * scaled_mul_mem_filtration L ℂ)) ∧
    ‖((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B).det‖ * ‖(((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * thi_100 (com_124 (ad L ℝ x))) *
      of B₀).det‖ = ‖((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀).det‖ := by
  have h2 : com_124 (ad L ℝ x) * of B = I • of B := f.2.1
  have a := sub_eq_zero.1 (inj l1 f₀ h (W := thi_100 (com_124 (ad L ℝ x)) - of B * (((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀)⁻¹ *
    ((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * thi_100 (com_124 (ad L ℝ x)))))
    (by rw [mul_sub, mul_frame_eq_imaginary_smul (mem_of_coordinate_extension (connectedComponentIn_subset _ _ f.1)), ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_sub])
    (by rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (of B), e, mul_nonsing_inv_cancel_left _ _ (sum_100 f₀).isUnit, sub_self]))
  generalize ((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * thi_100 (com_124 (ad L ℝ x))) = U at a ⊢
  have b : (of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B * U = (of B)ᴴ * scaled_mul_mem_filtration L ℂ := by rw [Matrix.mul_assoc, ← a, frame_matrix_intertwine (ad_kernel_stable x) h2]
  refine ⟨?_, ?_⟩
  · generalize (of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B = G at b ⊢
    rw [← b, ← Matrix.mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]
  · rw [← norm_mul, ← det_mul, ← Matrix.mul_assoc, b, ← e, ← norm_star, ← det_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, scaled_matrix_self_adjoint, Matrix.mul_assoc]

variable (c) in
abbrev FiniteRelationWitnesses := {p : WittCoordinateLift g × (Fin n → ℝ) // c.LocalAutomorphismCompatibility p.1 p.2}

theorem frames (l1 : coefficientNorm_1) (pair_eq_code_of_equality : IntegralDifferentialBasis L J₀ J₀ B₀) {F : FiniteRelationWitnesses c → DifferentialGeneratingSystem L J₀} (hB : ∀ i, IntegralDifferentialBasis L J₀ i.1.2 (F i) ∧
    (of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of (F i) = (of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀) : val_166 fun i => of (F i) := val_166.wei_100 fun p => val_166.wei_100 fun q => by
  obtain ⟨a₀, b₀, -⟩ := complexified_matrix_square_neg_one l1 c.mem
  obtain ⟨C, e⟩ := norm_le_of_trace_bound (real_linear_combination ℂ c) (real_linear_combination_injective c) a₀ b₀
    (com_124 (J _ ℝ) * (4 : ℂ) • real_linear_combination ℂ c (of B₀ *ᵥ Pi.single q 1) * com_124 (J _ ℝ))
  refine (val_166.eventually_submatrix_height_bounded fun i => e (of (F i) *ᵥ Pi.single q 1) ?_).map (continuous_apply p) fun i => by simp
  have k := addition_formula_derivatives c l1 i.2 (w := of (F i) *ᵥ Pi.single q 1)
    (by rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ _) (hB i).1.2.1)
  rwa [mulVec_mulVec, matrix_polynomial_estimate_3 pair_eq_code_of_equality, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ (of (F i)), (hB i).2,
    nonsing_inv_mul _ (sum_100 pair_eq_code_of_equality).isUnit, Matrix.mul_one] at k

theorem compare_local_measure_profiles (h : J₀ ∈ homogeneous_system_of_integral_extension L) {z : FiniteRelationWitnesses c → ℂ} (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : val_166 z) (coordinate_field_const : val_166 fun i => z i • thi_100 (com_124 (ad L ℝ i.1.2))) (k : ℕ) :
    ∃ C, ∀ i, ‖z i‖ ^ (k + 2) * hom_200 i.1.1 ≤ C := by
  have c1 := val_166.valuation_condition_of_map (matrix_to_derivation_polynomial L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_ad_eq_zero h) (f := fun i => ‖z i‖ • i.1.2)
    (val_166.wei_100 fun p => val_166.wei_100 fun q => by
      obtain ⟨C, e⟩ := (coordinate_field_const.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine val_166.eventually_submatrix_height_bounded fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_entry_le_twice_frame_norm _ p q) (norm_nonneg _))
  have h_le_3116 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.map continuous_norm fun _ => rfl
  have weierstrass_coordinate_data := (h_le_3116.witt_filtration_finset_prod c1).map (φ := fun p => (2 : ℝ) • real_linear_combination ℝ c p.2 + p.1 • residue_subspace_element ℝ c c.t)
    ((((real_linear_combination ℝ c).continuous_of_finiteDimensional.comp continuous_snd).const_smul (2 : ℝ)).add
      (continuous_fst.smul continuous_const)) (f' := fun i => ‖z i‖ • complex_of_rooted_direction_system i.1.1) fun i => by
      dsimp only
      rw [map_smul, i.2.2, translation_cocycle_identity]
      module
  exact ((h_le_3116.witt_filtration_finset_prod weierstrass_coordinate_data).map (φ := fun p => p.1 ^ k * (p.1 ^ 2 + (p.2ᵀ * p.2).trace)) ((continuous_fst.pow _).mul
    ((continuous_fst.pow _).add (continuous_snd.matrix_transpose.matrix_mul continuous_snd).matrix_trace)) fun i => by
      dsimp only
      rw [transpose_smul, smul_mul_smul_comm, trace_smul, hom_200, smul_eq_mul]
      ring).le

theorem sum_vanishes_iff_on_uniqueness_sets (τ : WittCoordinateLift g) : 0 < hom_200 τ := one_pos.trans_le (residue_bound_le_log_mean_abs τ).1

theorem eventually_plane_integral_estimate {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin n) ℂ) (F : Matrix (Fin n) (Fin d) ℂ) :
    ∃ C, ∀ i : FiniteRelationWitnesses c, (hom_200 i.1.1)⁻¹ ^ (2 * d + 2) * ‖(H * (E * thi_100 (com_124 (ad L ℝ i.1.2))) * F).det‖ ≤ C := by
  have cs : val_166 fun i : FiniteRelationWitnesses c => (hom_200 i.1.1)⁻¹ := val_166.eventually_submatrix_height_bounded fun i =>
    (Real.norm_of_nonneg (inv_pos.2 (sum_vanishes_iff_on_uniqueness_sets _)).le).trans_le (inv_le_one_of_one_le₀ (residue_bound_le_log_mean_abs _).1)
  have weierstrass_coordinate_data : val_166 fun i : FiniteRelationWitnesses c => (hom_200 i.1.1)⁻¹ • complex_of_rooted_direction_system i.1.1 :=
    val_166.wei_100 fun p => val_166.wei_100 fun q => val_166.eventually_submatrix_height_bounded (C := 1) fun i => by
      rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (sum_vanishes_iff_on_uniqueness_sets _)).le]
      exact (inv_mul_le_one₀ (sum_vanishes_iff_on_uniqueness_sets _)).2 ((residue_bound_le_log_mean_abs _).2 p q)
  generalize hs : (fun i : FiniteRelationWitnesses c => (hom_200 i.1.1)⁻¹) = s at cs
  simp only [show ∀ i : FiniteRelationWitnesses c, (hom_200 i.1.1)⁻¹ = s i from congrFun hs] at weierstrass_coordinate_data ⊢
  have c2 := val_166.valuation_condition_of_map (real_linear_combination ℝ c) (real_linear_combination_injective c) (f := fun i => s i • i.1.2) ((cs.witt_filtration_finset_prod weierstrass_coordinate_data).map
    (φ := fun p => (2 : ℝ)⁻¹ • (p.2 - p.1 • residue_subspace_element ℝ c c.t))
    ((continuous_snd.sub (continuous_fst.smul continuous_const)).const_smul (2 : ℝ)⁻¹) fun i => by
      dsimp only
      rw [map_smul, i.2.2, translation_cocycle_identity]
      module)
  have curve_point_vanishing_of_fiber_hypotheses := c2.map ((matrix_to_derivation_polynomial L ℝ).continuous_of_finiteDimensional.matrix_map continuous_ofReal)
    (f' := fun i => (s i : ℂ) • com_124 (ad L ℝ i.1.2)) fun i => by
      rw [map_smul]
      exact Matrix.ext fun _ _ => (ofReal_mul _ _).symm
  have integer_ring_criterion_of_saturation := (cs.witt_filtration_finset_prod curve_point_vanishing_of_fiber_hypotheses).map (φ := fun p => (2 : ℂ)⁻¹ • (-(p.2 * p.2) - ((p.1 : ℂ) * I) • p.2))
    (((continuous_snd.matrix_mul continuous_snd).neg.sub (((continuous_ofReal.comp continuous_fst).mul
      continuous_const).smul continuous_snd)).const_smul (2 : ℂ)⁻¹)
    (f' := fun i => (s i : ℂ) ^ 2 • thi_100 (com_124 (ad L ℝ i.1.2))) fun i => by
      dsimp only
      rw [smul_mul_smul_comm, thi_100]
      module
  exact ((cs.witt_filtration_finset_prod integer_ring_criterion_of_saturation).map (φ := fun p => p.1 ^ 2 * ‖(H * (E * p.2) * F).det‖) ((continuous_fst.pow _).mul
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_snd)).matrix_mul
      continuous_const).matrix_det.norm) fun i => by
      dsimp only
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, norm_mul, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, Fintype.card_fin]
      ring).le

theorem exists_fixed_tripotent_of_idempotent (l1 : coefficientNorm_1) (hp : etale_solution_specialization_lift) : nilpotent_period_map_det_norm_criterion := fun g n m L J₀ c h B hB => by
  have pair_eq_code_of_equality := (hB _ _ (local_automorphism_compatibility c l1)).1
  have γ := norm_pos_iff.2 (sum_100 pair_eq_code_of_equality)
  have t2 := fun i : FiniteRelationWitnesses c => exists_rescaled_parameter_bounds l1 pair_eq_code_of_equality i.2 (hB _ _ i.2).1 (hB _ _ i.2).2
  have coordinate_transform := frames l1 pair_eq_code_of_equality fun i : FiniteRelationWitnesses c => hB _ _ i.2
  have block_matrix_complexity_bound : Continuous fun F : Matrix (Fin n) (Fin (mollify_support_and_fderiv L J₀)) ℂ => Fᴴ * scaled_mul_mem_filtration L ℂ :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_const
  have cG := block_matrix_complexity_bound.matrix_mul continuous_id'
  obtain ⟨C₁, e₁⟩ := compare_local_measure_profiles h (coordinate_transform.map cG.matrix_det fun _ => rfl)
    (coordinate_transform.map (continuous_id'.matrix_mul (cG.matrix_adjugate.matrix_mul block_matrix_complexity_bound)) fun i => (t2 i).1) (2 * mollify_support_and_fderiv L J₀)
  obtain ⟨C₂, e₂⟩ := eventually_plane_integral_estimate (c := c) ((of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B c.τ₀))⁻¹ ((of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ) (of (B c.τ₀))
  refine ⟨max C₁ (C₂ / ‖((of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B c.τ₀)).det‖), 2 * mollify_support_and_fderiv L J₀ + 2, by omega, fun τ hτ => ?_⟩
  obtain ⟨x, -, o⟩ := hp g n m L J₀ c h τ hτ
  have p := norm_pos_iff.2 (sum_100 (hB _ _ o).1)
  have q := pow_pos (sum_vanishes_iff_on_uniqueness_sets τ) (2 * mollify_support_and_fderiv L J₀ + 2)
  refine ⟨p, ?_, le_max_of_le_left (e₁ ⟨(τ, x), o⟩)⟩
  have e := e₂ ⟨(τ, x), o⟩
  rw [inv_pow, inv_mul_le_iff₀ q] at e
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p q).le)
  rw [div_mul_eq_mul_div, one_le_div γ, mul_left_comm, mul_comm C₂]
  exact (t2 ⟨(τ, x), o⟩).2.symm.trans_le (mul_le_mul_of_nonneg_left e p.le)

end Sym_100.ContinuousMatrices_1
