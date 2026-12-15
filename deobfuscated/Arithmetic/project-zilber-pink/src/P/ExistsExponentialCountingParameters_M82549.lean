import P.FieldRangeLeOfRatiosGenerate_M72342
import P.HomogeneousIdealVanishesSmul_M92753
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
open finite_scale_index.analytic_on_complex_ball (local_parameter)

theorem exists_valuation_extension_adjoin {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (ana_103 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (aev_100 : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((ana_103 h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((ana_103 F a v x).div ((ana_103 h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (aev_100 F a z) (pow_mem hh e)) (mul_mem a (aev_100 _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (ana_103 _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem is_analytic_matrix_inv {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : is_analytic_matrix 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : is_analytic_matrix 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.exists_spanning_families_of_power_bound.smul d
theorem differential_matrix_relation {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem annihilator_sandwich_eq_zero {D : IsHypersurfacePresentation} (ch : N.analytic_matrix_condition_17) (aut : N.zilber_pink_height_bound_13) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.exi_101 D.y₀) * D.e2 (-D.co D.y₀ y) * D.exi_101 y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ NaturalScalarFamilyCondition.base_point_mem_1).2 y hy
  have i := NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem (a1 ▸ NaturalScalarFamilyCondition.complex_structure_negative_projection D.mem _ : D.complex_structure_intertwine D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ NaturalScalarFamilyCondition.base_point_mem_1).2.1 _ a1)).2 (block_mem_lie_algebra_iff D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := NaturalScalarFamilyCondition.complex_structure_mul_projection (NaturalScalarFamilyCondition.mem_homogeneous_system_of_mem_domain hy) (Pi.single k 1)
  have z := NaturalScalarFamilyCondition.wei_121 (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ (block_mem_lie_algebra_iff y - D.e2 (D.co D.y₀ y) *ᵥ block_mem_lie_algebra_iff D.y₀)).mulVecLin) I_mul_I
    (NaturalScalarFamilyCondition.mem_of_coordinate_extension (NaturalScalarFamilyCondition.mem_homogeneous_system_of_mem_domain hy)) (NaturalScalarFamilyCondition.shift (a2.2 ▸ NaturalScalarFamilyCondition.complex_structure_mul_projection (NaturalScalarFamilyCondition.mem_homogeneous_system_of_mem_domain hy) _)) e
  rw [mulVecLin_apply, L.ad_sub_1, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, NaturalScalarFamilyCondition.projection_eq_self_of_eigenvector (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.complex_structure_intertwine y *ᵥ _ = _ from z, mulVec_mulVec _ (D.complex_structure_intertwine _), mulVec_mulVec _ (D.e2 _), IsHypersurfacePresentation.complex_structure_intertwine,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def exists_section_derivative_matrix {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem fderiv_eq_jacobian_mul_vec {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (exists_section_derivative_matrix x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → transform_compatible n ℂ)
def coordinate_transform (k : Fin N) (v : Fin N → ℂ) : transform_compatible n ℂ := ∑ p, (exists_section_derivative_matrix x v)⁻¹ p k • ((G v)⁻¹ * matrix_directional_derivative ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem coordinate_transform_chain_rule (h : IsUnit (exists_section_derivative_matrix x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    matrix_directional_derivative ℂ G v w = G v * ∑ k, (exists_section_derivative_matrix x v *ᵥ w) k • coordinate_transform x G k v := by
  simp only [coordinate_transform, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, directional_derivative_sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize exists_section_derivative_matrix x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem exists_analytic_coordinates_unit_det {s : (Fin N → ℂ) → Fin N → ℂ} {z : transform_compatible n ℂ} (derivative_transformed_section : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (exists_section_derivative_matrix x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    coordinate_transform x G k (s v) = coordinate_transform x G k v := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := h v (.inl rfl)
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := h _ (.inr rfl)
  have e2 : ∀ w, exists_section_derivative_matrix x (s v) *ᵥ fderiv ℂ s v w = exists_section_derivative_matrix x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← fderiv_eq_jacobian_mul_vec, ← fderiv_eq_jacobian_mul_vec, this.fderiv_eq, fderiv_comp v (def_100 l).differentiableAt derivative_transformed_section]
    rfl
  have spe_100 := coordinate_transform_chain_rule evr_100 blm_100 (fderiv ℂ s v ((exists_section_derivative_matrix x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← directional_derivative_comp_1 (fun i l => (par_102 i l).differentiableAt) derivative_transformed_section, directional_derivative_congr_2 (e.mono fun _ hy => hy.1), matrix_directional_derivative_const_mul _ le_one_sub_inv_mul,
    coordinate_transform_chain_rule a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at spe_100
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 blm_100).mul_left_cancel spe_100).symm
theorem analytic_derivative_subalgebra_criterion {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t directional_polynomial_function_condition : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (bracket_quadratic_form_le : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (definable_formula_exists_arrays : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (affine_combination_mem_target : ∀ k, T k ∈ 𝓠) (mG : is_analytic_matrix 𝓠 G) (dot_product_singleton_words : directional_polynomial_function_condition ∈ 𝓠) (common_divisor_coordinates : ∀ v, h v = (G v).det ^ 2 * t v * directional_polynomial_function_condition v ^ (k' + 1))
    (weighted_idempotent_presentation : ∀ v ∈ Ω, t v ≠ 0 → directional_polynomial_function_condition v = t v ^ (N + 1) * (exists_section_derivative_matrix (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (is_analytic_matrix 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, is_analytic_matrix 𝓠 (coordinate_transform (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (common_divisor_coordinates v ▸ n))
  have m1 := mG.det
  have ad_cube_apply_eq_ad_apply := definable_formula_exists_arrays t _ (mul_mem (pow_mem m1 2) (pow_mem dot_product_singleton_words (k' + 1))) fun v _ _ => by
    simp only [common_divisor_coordinates, Pi.mul_apply, Pi.pow_apply]; ring
  have number_field_polynomial_data_2 : is_analytic_matrix 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact is_analytic_matrix.smul (pow_mem ad_cube_apply_eq_ad_apply j) mG
  have core_condition_22 := is_analytic_matrix_inv number_field_polynomial_data_2 (definable_formula_exists_arrays _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem dot_product_singleton_words (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [common_divisor_coordinates, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have homogeneous_relation_matrix : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (affine_combination_mem_target k) ad_cube_apply_eq_ad_apply
  have analytic_compatibility := is_analytic_matrix_inv (f := exists_section_derivative_matrix fun k y => T k y / t y) (fun k p => bracket_quadratic_form_le _ (homogeneous_relation_matrix k) _) (definable_formula_exists_arrays _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem dot_product_singleton_words k'))) fun v wed_100 z => by
      simp only [common_divisor_coordinates, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← weighted_idempotent_presentation v wed_100 (n1 v z)]; ring)
  refine ⟨homogeneous_relation_matrix, number_field_polynomial_data_2, fun k i l => ?_⟩
  simp only [coordinate_transform, Matrix.sum_apply]
  exact sum_mem_function_space _ fun p => is_analytic_matrix.smul (analytic_compatibility p k) (core_condition_22.mul fun i l => bracket_quadratic_form_le _ (number_field_polynomial_data_2 i l) _) i l
theorem auxiliary_polynomial_cons {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (exists_section_derivative_matrix (fun k y => T k y / t y) v).det := by
  refine differential_matrix_relation _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {M : ℕ} (a : D.norm_kronecker_eq_mul M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def analytic_weight_condition_1 (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem analytic_weight_condition_1.mul (x : analytic_weight_condition_1 a 𝓗 w F) (y : analytic_weight_condition_1 a 𝓗 w' F') : analytic_weight_condition_1 a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v wed_100 => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v wed_100, y.2 γ v wed_100]; ring⟩
theorem analytic_weight_condition_1.pow (x : analytic_weight_condition_1 a 𝓗 w F) (e : ℕ) : analytic_weight_condition_1 a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v wed_100 => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v wed_100, mul_pow, pow_mul]⟩
theorem analytic_weight_condition_1.det {G : (Fin c.N → ℂ) → transform_compatible D.n ℂ} (m : is_analytic_matrix 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ w • (local_parameter D γ.1 * G v)) :
    analytic_weight_condition_1 a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v wed_100 => by
  have : (local_parameter D γ.1).det ^ 2 = 1 := by
    rw [local_parameter, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v wed_100, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem analytic_weight_condition_1.exists_exponential_counting_parameters {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : analytic_weight_condition_1 a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : analytic_weight_condition_1 a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v wed_100 => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v wed_100, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨ist_101, ite_101, ite_102⟩ := i γ v wed_100 n
      rw [← b v wed_100 n, ← b _ ist_101 ite_101, ite_102, x.2 γ v wed_100, pow_mul]
      ring⟩

theorem pre (coefficient_power_mem_range : analytic_on_complex_ball.eventually_exists_automorphic_matrix) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) (matrix_condition_of_graded_generators : analytic_regularity_3) {ρ LocalConjugateCompatibility IsTerm} (compatible_lift_of_unit_eval : cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → transform_compatible D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), matrix_analytic_on ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.exi_101 (c.pt v)) * G v * D.exi_101 D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (local_parameter D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => coordinate_transform (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q' ≠ 0 ∧
        coordinate_transform (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q * (MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, aev_100, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have elimination_ideal := fun v wed_100 => (c.bij.1 v wed_100).1
  have ana_103 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((integral_of_derivation_valuation_bounds _).1 ((hH F).1 h).1).congr c.op.1 fun v wed_100 => congrArg F (c.bij.1 v wed_100).2
  have up : ∀ φ ∈ D.affine_pullback_mem, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (mem_of_eq_on_domain h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.OrthogonalTripotentDecomposition M w φ → analytic_weight_condition_1 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v wed_100 =>
    (congrArg φ (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ wed_100)).trans (h.2 _ γ.2 _ (elimination_ideal v wed_100))⟩
  obtain ⟨k₀, com_109, full⟩ := hB.full
  have f2 : ∀ {w F}, analytic_weight_condition_1 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(compatible_lift_of_unit_eval.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v wed_100 n => ?_⟩
    rw [← is_admissible_matrix.holds_for_admissible_forms.homogeneous_ideal_vanishes_smul bracket_quadratic_form_le, ← congrArg F (c.bij.1 v wed_100).2, definable_formula_exists_arrays _ (elimination_ideal v wed_100)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have h_loc_2231 : ∀ k, D.OrthogonalTripotentDecomposition M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_mem_2287 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (h_loc_2231 k)).2
  have h_loc_22348 := fun k => (f1 (h_loc_2231 k)).1
  have eventually_eq_of_equal_invariants : ∀ γ : D.norm_kronecker_eq_mul M, ∀ v ∈ c.Ω, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ≠ 0 := fun γ v wed_100 z => hB.model.ne _ (elimination_ideal _ (h₁ γ v wed_100).1)
    (funext fun k => (h_mem_2287 k γ v wed_100).trans (by rw [z, zero_pow com_109.ne', zero_mul]; rfl))
  obtain ⟨j, extended_automorphy_subgroup, g1, g2, lift_compatibility_of_intertwining⟩ := ((tendsto_id.const_mul_atTop' com_109).eventually (coefficient_power_mem_range D M hM h3 _ (elimination_ideal _ hv1))).exists
  have level_subgroup_of_matrix_and_polynomial : ∀ γ, ∀ v ∈ c.Ω, extended_automorphy_subgroup (c.pt (a γ v)) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ (k₀ * j) • (local_parameter D γ.1 * extended_automorphy_subgroup (c.pt v)) :=
    fun γ v wed_100 => (congrArg extended_automorphy_subgroup (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ wed_100)).trans ((lift_compatibility_of_intertwining _ (elimination_ideal v wed_100)).2 _ γ.2)
  have mG : is_analytic_matrix 𝓗 fun v => extended_automorphy_subgroup (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨directional_polynomial_function_condition, witt_linear_map, weighted_idempotent_presentation⟩ : ∃ directional_polynomial_function_condition, analytic_weight_condition_1 a 𝓗 ((c.N + 1) * k₀ + 1) directional_polynomial_function_condition ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      directional_polynomial_function_condition v = θ (c.pt v) c₀ ^ (c.N + 1) * (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (matrix_condition_of_graded_generators D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_loc_2231 _), fun v wed_100 n => by
      rw [(c.bij.1 v wed_100).2]
      exact auxiliary_polynomial_cons (ana_103 _ (h_loc_22348 c₀) v wed_100) (fun k => ana_103 _ (h_loc_22348 (f k)) v wed_100) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  obtain ⟨h, w, exists_support_pairing, common_divisor_coordinates⟩ : ∃ h w, analytic_weight_condition_1 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (extended_automorphy_subgroup (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * directional_polynomial_function_condition v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (analytic_weight_condition_1 a 𝓗 · _) (by ring))
      (((analytic_weight_condition_1.det mG level_subgroup_of_matrix_and_polynomial).mul (f1 (h_loc_2231 c₀))).mul (witt_linear_map.pow (k' + 1))), fun _ => rfl⟩
  clear f1 h_loc_2231 full hH integral_of_derivation_valuation_bounds up coefficient_power_mem_range dyadic_quadratic_valuation_bound matrix_condition_of_graded_generators
  obtain ⟨𝓠, le, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_valuation_extension_adjoin c.op.1 ana_103 aev_100 exists_support_pairing.1
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := analytic_derivative_subalgebra_criterion (j := j) (G := fun v => extended_automorphy_subgroup (c.pt v)) (fun φ x => (bracket_quadratic_form_le φ x).2.1) definable_formula_exists_arrays (le (h_loc_22348 c₀))
    (fun k => le (h_loc_22348 (f k))) (fun i l => le (mG i l)) (le witt_linear_map.1) common_divisor_coordinates weighted_idempotent_presentation
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (common_divisor_coordinates v ▸ n))
  have power_growth_estimate_of_le_pow : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (extended_automorphy_subgroup (c.pt v)).det ≠ 0) ∧
      IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • extended_automorphy_subgroup (c.pt v)).det := fun v wed_100 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [common_divisor_coordinates, weighted_idempotent_presentation v wed_100 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => extended_automorphy_subgroup (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => ana_103 _ (mG i l), ana_103 _ (pow_mem (h_loc_22348 c₀) j), ana_103 _ exists_support_pairing.1,
    fun v wed_100 => ⟨(lift_compatibility_of_intertwining _ (elimination_ideal v wed_100)).1, fun γ => ⟨_, pow_ne_zero _ (eventually_eq_of_equal_invariants γ v wed_100), level_subgroup_of_matrix_and_polynomial γ v wed_100⟩⟩, fun x y => ?_, power_growth_estimate_of_le_pow, fun k i l => ?_⟩
  · rw [common_divisor_coordinates, weighted_idempotent_presentation v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, upper_half_plane_twist⟩ := bracket_quadratic_form_le _ (ad_cube_apply_eq_ad_apply k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ exists_support_pairing.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ exists_support_pairing.exists_exponential_counting_parameters mF upper_half_plane_twist fun γ v wed_100 n => by
    have n' : h (a γ v) ≠ 0 := (exists_support_pairing.2 γ v wed_100).trans_ne (mul_ne_zero (pow_ne_zero _ (eventually_eq_of_equal_invariants γ v wed_100)) n)
    have k := fun u hu z => And.intro (power_growth_estimate_of_le_pow u hu z).2.1 (And.intro (power_growth_estimate_of_le_pow u hu z).2.2
      (And.intro (fun k => (bracket_quadratic_form_le _ (m1 k)).1 u hu z) fun i l => (bracket_quadratic_form_le _ (dot_product_singleton_words i l)).1 u hu z))
    refine ⟨(h₁ γ v wed_100).1, n', congrFun (congrFun (exists_analytic_coordinates_unit_det (z := local_parameter D γ.1) (h₁ γ v wed_100).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ wed_100 n, k _ (h₁ γ v wed_100).1 n'])
      (mem_of_superset (c.op.1.mem_nhds wed_100) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (eventually_eq_of_equal_invariants γ y hy)
      beta_reduce
      rw [level_subgroup_of_matrix_and_polynomial γ y hy, h_mem_2287 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [h_mem_2287 _ γ y hy, h_mem_2287 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (eventually_eq_of_equal_invariants γ y hy))])
  refine ⟨Q, Q', fun v wed_100 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v wed_100 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v wed_100 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v wed_100 (n1 v n), mul_left_comm, ← p2 v wed_100 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← upper_half_plane_twist v wed_100 n, pow_succ, mul_assoc]

theorem continuous_symplectic_family_aux : continuous_chart_condition_2 := by
  intro _ _ n0 ch aut coefficient_power_mem_range dyadic_quadratic_valuation_bound matrix_condition_of_graded_generators exists_polynomial_relation_of_etale D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.valuation_compatibility_holds_2 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, evr_100, blm_100, def_100, par_102⟩ := pre coefficient_power_mem_range dyadic_quadratic_valuation_bound matrix_condition_of_graded_generators compatible_lift_of_unit_eval
    (fun γ v wed_100 => ⟨((h₁ v wed_100).2 γ).1, ((h₁ v wed_100).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have mem_of_differential_valuation : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v wed_100 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds wed_100)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_eq_jacobian_mul_vec (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have general_position_polynomial_transform : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v wed_100 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.ana_103 v wed_100) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => mem_of_differential_valuation v wed_100 k w))
  have al : ∀ l, has_polynomial_relation_on {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (exists_polynomial_relation_of_etale _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v wed_100 => z.2 v wed_100.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v wed_100 => ?_,
    fun v wed_100 => ?_, isOpen_iff_mem_nhds.2 fun v wed_100 => Filter.Eventually.and (U.isOpen.mem_nhds wed_100.1)
      ((a3 v (sub v wed_100.1)).continuousAt.eventually_ne wed_100.2), ⟨hv1, blm_100 (hU _ hv1).1 ((general_position_polynomial_transform _ hv1).1 inj)⟩, fun _ wed_100 => wed_100.1,
    fun v wed_100 => (general_position_polynomial_transform v wed_100.1).2 (def_100 v (sub v wed_100.1) wed_100.2).2.1, fun v wed_100 => a2 v (sub v wed_100.1),
    fun v wed_100 => (def_100 v (sub v wed_100.1) wed_100.2).1, fun k i l v wed_100 => (par_102 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v wed_100.1) wed_100.2).1, fun v wed_100 z => (coordinate_transform_chain_rule (def_100 v (sub v wed_100.1) wed_100.2).2.1 (def_100 v (sub v wed_100.1) wed_100.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (mem_of_differential_valuation v wed_100.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [act_on_analytic_coordinates_eq γ (sub v wed_100)]
    exact ((evr_100 v (sub v wed_100)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : transform_compatible D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (compatible_lift_of_unit_eval.1 γ v).2.symm)⟩
  · have e := (evr_100 v (sub v wed_100)).1
    have wed_100 := sub v wed_100
    change (1 - D.exi_101 D.y₀) * IsTerm.map (MvPolynomial.eval v) * G v * D.exi_101 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(compatible_lift_of_unit_eval.2 v).2, ← c.co wed_100, mul_assoc, e, ← mul_assoc, annihilator_sandwich_eq_zero ch aut (c.bij.1 v wed_100).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := par_102 k i l
    obtain ⟨r1, -, r2, add_le_mul_add_div, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, has_polynomial_relation_on {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v wed_100 => (congrArg _ ((hU v wed_100.1).2 k).symm).trans (z.2 v wed_100)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (add_le_mul_add_div _ (r1 _ _ Q' ar) fun v wed_100 => (p v (sub v wed_100.1) wed_100.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v wed_100 => (congrArg _ (p v (sub v wed_100.1) wed_100.2).2.2).trans (z.2 v wed_100)⟩
end finite_scale_index.holds_after_finite_extension
