import Mathlib
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex Matrix
open scoped InnerProductSpace
namespace ProjectiveVarieties_1.centralizes_rational_vector.LocalCoordinates
section pair
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem common_zero_iff_of_span_eq (X : S →L[ℂ] S) (a : Completion S) : ‖X.completion a‖ ≤ ‖X‖ * ‖a‖ := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a => simpa using X.le_opNorm a

theorem coeff_mul_sub_extremes_mem (X Y : S →L[ℂ] S) (a : Completion S) : (X * Y).completion a = X.completion (Y.completion a) := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp

theorem add_residue_representatives (X Y : S →L[ℂ] S) (a : Completion S) : (X + Y).completion a = X.completion a + Y.completion a := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [Completion.coe_add]

theorem completion_sub_sub_smul (X Y Z : S →L[ℂ] S) (a : Completion S) : (X - Y - (2 : ℂ) • Z).completion a = X.completion a - Y.completion a - (2 : ℂ) • Z.completion a := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (X.completion - Y.completion - (2 : ℂ) • Z.completion).continuous
  | ih a => simp [Completion.coe_sub, Completion.coe_smul]

theorem inner_completion_adjoint_1 {σ y y' : S →L[ℂ] S} (h : ∀ u w, ⟪y u, σ w⟫_ℂ = ⟪u, σ (y' w)⟫_ℂ) (a w : Completion S) :
    ⟪y.completion a, σ.completion w⟫_ℂ = ⟪a, σ.completion (y'.completion w)⟫_ℂ := by
  refine Completion.induction_on₂ a w (isClosed_eq (by fun_prop) (by fun_prop)) fun a w => ?_
  simpa using h a w

theorem ske_100 (σ : S →L[ℂ] S) (d : Module.End ℂ S) (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) {s s' : ℕ → S} {u a z c : Completion S}
    (h1 : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h2 : Tendsto (fun j => ((d (s j) : S) : Completion S)) atTop (𝓝 a))
    (h3 : Tendsto (fun j => (s' j : Completion S)) atTop (𝓝 z)) (h4 : Tendsto (fun j => ((d (s' j) : S) : Completion S)) atTop (𝓝 c)) :
    ⟪a, σ.completion z⟫_ℂ = -⟪u, σ.completion c⟫_ℂ := by
  refine tendsto_nhds_unique (h2.inner (𝕜 := ℂ) ((σ.completion.continuous.tendsto z).comp h3))
    ((h1.inner (𝕜 := ℂ) ((σ.completion.continuous.tendsto c).comp h4)).neg.congr fun j => ?_)
  simpa using (st (s j) (s' j)).symm

theorem ope_100 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : H →L[ℂ] H) {R : H → H → Prop} (o : ∀ u a z c, R u a → R z c → ⟪a, σ z⟫_ℂ = -⟪u, σ c⟫_ℂ)
    {a a' c z : H} (h : ∃ u, R u (a - c)) (h' : ∃ u, R u (a' - c)) (hz : R z 0) : ⟪a, σ z⟫_ℂ = ⟪a', σ z⟫_ℂ ∧ ⟪z, σ a⟫_ℂ = ⟪z, σ a'⟫_ℂ := by
  have k : ∀ a, (∃ u, R u (a - c)) → ⟪a, σ z⟫_ℂ = ⟪c, σ z⟫_ℂ ∧ ⟪z, σ a⟫_ℂ = ⟪z, σ c⟫_ℂ := fun a ⟨u, h⟩ => by
    have p := o _ _ _ _ h hz
    have q := o _ _ _ _ hz h
    rw [map_zero, inner_zero_right, neg_zero, inner_sub_left, sub_eq_zero] at p
    rw [inner_zero_left, map_sub, inner_sub_right, eq_comm, neg_eq_zero, sub_eq_zero] at q
    exact ⟨p, q⟩
  exact ⟨(k a h).1.trans (k a' h').1.symm, (k a h).2.trans (k a' h').2.symm⟩

theorem exists_quartic_duplication_matrix {B : Type} [NormedAddCommGroup B] (s : B) (σ : S →L[ℂ] S) (N X X' Y : B → S →L[ℂ] S) (hY : ∀ v, Y v = X v + X' v) (a : Completion S) (k : B → Completion S)
    (dot_product_ad_eq : ContinuousAt k s) (cont_diff_at_smul_fderiv_apply : (fun t => N t - N s - (2 : ℂ) • Y (t - s)) =o[𝓝 s] fun t => t - s) {C : ℝ} (norm_sq_mul_pow_le_sum_of_squares : ∀ v, ‖X v‖ ≤ C * ‖v‖)
    (ad : ∀ v u w, ⟪X v u, σ w⟫_ℂ = ⟪u, σ (X' v w)⟫_ℂ) : (fun t => ⟪a, σ.completion ((N t).completion (k t))⟫_ℂ - ⟪a, σ.completion ((N s).completion (k t))⟫_ℂ -
      2 * ⟪a, σ.completion ((Y (t - s)).completion (k s))⟫_ℂ) =o[𝓝 s] fun t => t - s := by
  have q : ∀ a w : Completion S, ‖⟪a, σ.completion w⟫_ℂ‖ ≤ ‖a‖ * (‖σ‖ * ‖w‖) := fun a w => (norm_inner_le_norm _ _).trans (by gcongr; exact common_zero_iff_of_span_eq σ w)
  have h1 : (fun t => ‖N t - N s - (2 : ℂ) • Y (t - s)‖ * ‖k t‖) =o[𝓝 s] fun t => t - s := by
    have := cont_diff_at_smul_fderiv_apply.norm_norm.mul_isBigO (dot_product_ad_eq.norm.tendsto.isBigO_one ℝ)
    simp only [mul_one] at this
    exact this.of_norm_right
  have h2 : (fun t => ‖t - s‖ * ‖k t - k s‖) =o[𝓝 s] fun t => t - s := by
    have := (isBigO_refl (fun t => ‖t - s‖) (𝓝 s)).mul_isLittleO ((isLittleO_one_iff ℝ).2 (tendsto_iff_norm_sub_tendsto_zero.1 dot_product_ad_eq.tendsto))
    simp only [mul_one] at this
    exact this.of_norm_right
  have x : ∀ v (w : Completion S), ‖(X v).completion w‖ ≤ C * ‖v‖ * ‖w‖ := fun v w => (common_zero_iff_of_span_eq _ _).trans (by gcongr; exact norm_sq_mul_pow_le_sum_of_squares v)
  have t1 : (fun t => ⟪a, σ.completion ((N t - N s - (2 : ℂ) • Y (t - s)).completion (k t))⟫_ℂ) =o[𝓝 s] fun t => t - s :=
    (IsBigO.of_bound (‖a‖ * ‖σ‖) (.of_forall fun t => (q _ _).trans (by
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      gcongr
      exact common_zero_iff_of_span_eq _ _))).trans_isLittleO h1
  have t2 : (fun t => ⟪a, σ.completion ((X (t - s)).completion (k t - k s))⟫_ℂ) =o[𝓝 s] fun t => t - s :=
    (IsBigO.of_bound (‖a‖ * ‖σ‖ * C) (.of_forall fun t => (q _ _).trans (by
      rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc, ← mul_assoc C]
      gcongr
      exact x _ _))).trans_isLittleO h2
  have matrix_submodule_bound_combined : (fun t => ⟪a, σ.completion ((X' (t - s)).completion (k t - k s))⟫_ℂ) =o[𝓝 s] fun t => t - s :=
    (IsBigO.of_bound (‖a‖ * ‖σ‖ * C) (.of_forall fun t => by
      rw [← inner_completion_adjoint_1 (ad _), Real.norm_of_nonneg (by positivity)]
      exact (q _ _).trans ((mul_le_mul_of_nonneg_right (x _ _) (by positivity)).trans_eq (by ring)))).trans_isLittleO h2
  refine (t1.add ((t2.add matrix_submodule_bound_combined).const_mul_left 2)).congr_left fun t => ?_
  simp only [completion_sub_sub_smul, hY, add_residue_representatives, map_sub, map_add, map_smul, inner_sub_right, inner_add_right, inner_smul_right]
  ring
end pair

section mat
variable {B : Type} [NormedAddCommGroup B] {r : ℕ} {s : B} {F : B → Matrix (Fin r) (Fin r) ℂ}

theorem analytic_bound_of_arithmetic_data (A : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, (fun t => F t i j) =o[𝓝 s] fun t => t - s) (i j : Fin r) : (fun t => (A * F t) i j) =o[𝓝 s] fun t => t - s :=
  (IsLittleO.sum (s := Finset.univ) fun k _ => (h k j).const_mul_left (A i k)).congr_left fun t => by rw [Finset.sum_apply, Matrix.mul_apply]

theorem little_o_matrix_mul_entry (A : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, (fun t => F t i j) =o[𝓝 s] fun t => t - s) (i j : Fin r) : (fun t => (F t * A) i j) =o[𝓝 s] fun t => t - s :=
  (IsLittleO.sum (s := Finset.univ) fun k _ => ((h i k).const_mul_left (A k j)).congr_left fun _ => mul_comm _ _).congr_left fun t => by rw [Finset.sum_apply, Matrix.mul_apply]

theorem little_o_of_matrix_mul {A : Matrix (Fin r) (Fin r) ℂ} (e : A * A = 1) (h : ∀ i j, (fun t => (A * F t) i j) =o[𝓝 s] fun t => t - s) (i j : Fin r) : (fun t => F t i j) =o[𝓝 s] fun t => t - s :=
  (analytic_bound_of_arithmetic_data A h i j).congr_left fun t => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]

variable [NormedSpace ℂ B]
theorem difference_eq_sum_self_pairings {g : B → ℂ} (h : (fun t => g (t - s)) =o[𝓝 s] fun t => t - s) (v : B) (hm : ∀ c : ℝ, g ((c : ℂ) • v) = c * g v) : g v = 0 := by
  have t : Tendsto (fun c : ℝ => s + (c : ℂ) • v) (𝓝[≠] 0) (𝓝 s) := by
    have : Continuous fun c : ℝ => s + (c : ℂ) • v := by fun_prop
    exact (this.tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds
  have b : ∀ ε > (0 : ℝ), ‖g v‖ ≤ ε * ‖v‖ := fun ε p => by
    obtain ⟨c, h1, h2⟩ := ((t.eventually (h.def p)).and self_mem_nhdsWithin).exists
    rw [add_sub_cancel_left, hm, norm_mul, norm_smul, mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 (ofReal_ne_zero.2 h2))
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε p => (b (ε / (‖v‖ + 1)) (by positivity)).trans ?_)
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem matrix_entry_criterion (θ : B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) {σ U U' M : Matrix (Fin r) (Fin r) ℂ} {N : B → Matrix (Fin r) (Fin r) ℂ} (hU : U' * U = 1)
    (c : ∀ᶠ t in 𝓝 s, Commute (U * M * U') (N t)) (cont_diff_at_smul_fderiv_apply : ∀ i j, (fun t => (N t - (2 : ℂ) • (U * (θ (t - s) + σ * (θ (t - s))ᴴ * σ) * U')) i j) =o[𝓝 s] fun t => t - s)
    (v : B) : Commute M (θ v) := by
  have key : ∀ X : Matrix (Fin r) (Fin r) ℂ, U' * (U * X) = X := fun X => by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have z : ∀ v, (2 : ℂ) • (M * (θ v + σ * (θ v)ᴴ * σ) - (θ v + σ * (θ v)ᴴ * σ) * M) = 0 := fun v => by
    ext i j
    refine difference_eq_sum_self_pairings (s := s) (g := fun v => ((2 : ℂ) • (M * (θ v + σ * (θ v)ᴴ * σ) - (θ v + σ * (θ v)ᴴ * σ) * M)) i j)
      (((little_o_matrix_mul_entry U (analytic_bound_of_arithmetic_data U' (little_o_matrix_mul_entry (U * M * U') cont_diff_at_smul_fderiv_apply)) i j).sub (little_o_matrix_mul_entry U (analytic_bound_of_arithmetic_data U' (analytic_bound_of_arithmetic_data (U * M * U') cont_diff_at_smul_fderiv_apply)) i j)).congr' ?_ .rfl) v fun c => ?_
    · filter_upwards [c] with t h
      rw [← Matrix.sub_apply, Matrix.sub_mul, Matrix.mul_sub (U * M * U'), h.eq]
      generalize θ (t - s) + σ * (θ (t - s))ᴴ * σ = Z
      refine congrFun (congrFun ?_ i) j
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, key, hU, Matrix.mul_one, smul_sub]
      abel
    · beta_reduce
      rw [map_smul, conjTranspose_smul, star_def, conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
      rfl
  have map_zeta_ratio_inv_action := z v
  have determinant_product_equations_of_fintype := z (I • v)
  rw [map_smul, conjTranspose_smul, star_def, conj_I, Matrix.mul_smul, Matrix.smul_mul] at determinant_product_equations_of_fintype
  generalize σ * (θ v)ᴴ * σ = W at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  refine sub_eq_zero.1 ((smul_eq_zero_iff_right (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) I_ne_zero)).1 ?_)
  linear_combination (norm := module) I • map_zeta_ratio_inv_action + determinant_product_equations_of_fintype

variable {N L Λ M σ θ U U' : Matrix (Fin r) (Fin r) ℂ}
theorem norm_pairing_le_of_orthogonal (hN : N = Nᴴ) (hΛ : Λ = Lᴴ) : star (N + I • (L - Λ)) = N + I • (L - Λ) := by
  rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, ← hN, hΛ, conjTranspose_conjTranspose, star_def, conj_I, neg_smul, ← smul_neg, neg_sub]

theorem wt {c : ℂ} (h : N * θ - θ * N = c • θ) (k : Commute M θ) : (N + I • M) * θ - θ * (N + I • M) = c • θ := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, k.eq, add_sub_add_right_eq_sub, h]

theorem exi_106 (hσ : σ = σᴴ) (is_semisimple_ad_of_commuting : σ * σ = 1) (h : σ * θ = -(θ * σ)) : θ + σ * θᴴ * σ = θ - star θ := by
  have e := congrArg conjTranspose h
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, ← hσ] at e
  rw [Matrix.mul_assoc, e, Matrix.mul_neg, ← Matrix.mul_assoc, is_semisimple_ad_of_commuting, Matrix.one_mul, sub_eq_add_neg, star_eq_conjTranspose]

theorem valuation_matrix_approximation (hU : U' * U = 1) (c : Commute N M) : Commute (U * M * U') (U * N * U') := by
  have key : ∀ X : Matrix (Fin r) (Fin r) ℂ, U' * (U * X) = X := fun X => by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  show _ * _ = _ * _
  simp only [Matrix.mul_assoc, key]
  rw [← Matrix.mul_assoc M, ← c.eq, Matrix.mul_assoc]

theorem affine_relation_arithmetic_action (is_semisimple_ad_of_commuting : σ * σ = 1) (h : σ * M * σ = N) : M = σ * N * σ := by
  rw [← h, Matrix.mul_assoc σ M, ← Matrix.mul_assoc, is_semisimple_ad_of_commuting, Matrix.one_mul, Matrix.mul_assoc, is_semisimple_ad_of_commuting, Matrix.mul_one]

theorem weighted_monomial_mem (h : U * M * U' = L) : U * (N + I • M) * U' = U * N * U' + I • L := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h]
end mat
end ProjectiveVarieties_1.centralizes_rational_vector.LocalCoordinates
