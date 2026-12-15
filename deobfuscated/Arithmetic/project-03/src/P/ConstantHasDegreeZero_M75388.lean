module
public import P.LevelAlgebraicRelationCondition_M93703

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

theorem period_degree_zero (d : ℕ) : period_degree_condition d (0 : polynomial_index_space_1 g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem period_degree_condition.add {d : ℕ} {F G : polynomial_index_space_1 g} (hF : period_degree_condition d F) (hG : period_degree_condition d G) :
    period_degree_condition d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem period_degree_condition.mul {d e : ℕ} {F G : polynomial_index_space_1 g} (hF : period_degree_condition d F) (hG : period_degree_condition e G) :
    period_degree_condition (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem period_degree_condition.smul {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (c : ℂ) :
    period_degree_condition d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem constant_has_degree_zero (c : ℂ) : period_degree_condition 0 (algebraMap ℂ (polynomial_index_space_1 g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem period_degree_distinguished_index : period_degree_condition 1 (distinguished_polynomial_index g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem theta_constant_period_degree (M : ℕ) (c : Der_100 g M) : period_degree_condition 1 (theta_constant M c) := by
  refine ⟨fun τ => theta_value_at_level M τ c, fun x => ?_⟩
  rw [theta_coordinate_apply, pow_one]

theorem period_degree_of_rank_index_polynomial (M : ℕ) (E : Fin g → Der_100 g M) :
    period_degree_condition (g + 2) (rank_index_polynomial M E) := by
  exact ⟨fun τ => theta_matrix_value M τ E, theta_matrix_polynomial_eval M E⟩

private def indexed_profile_mass (κ : ℂ) : polynomial_grid g → ℂ := fun o => o.elim κ fun _ => 1

private theorem period_eval_scale {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (κ : ℂ) {z : polynomial_grid g → ℂ}
    (hz : z ∈ complex_coordinate_domain g) :
    holomorphic_subalgebra.exists_countable_compatible_extension F (indexed_profile_mass κ * z) = κ ^ d * holomorphic_subalgebra.exists_countable_compatible_extension F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : matrix_of_coordinates (indexed_profile_mass κ * z) = matrix_of_coordinates z := by
    simp [matrix_of_coordinates, indexed_profile_mass]
  have hz' : indexed_profile_mass κ * z ∈ complex_coordinate_domain g := by
    show Siegel_1 (matrix_of_coordinates (indexed_profile_mass κ * z))
    rw [hm]
    exact hz
  rw [holomorphic_subalgebra.extend_apply_coe_1 F ⟨_, hz'⟩ |>.trans (hf _), holomorphic_subalgebra.extend_apply_coe_1 F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, indexed_profile_mass, Option.elim_none, mul_pow]
  ring

private theorem period_derivation_scale {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : complex_coordinate_domain g) (hxy : ∀ o, x.1 o = indexed_profile_mass κ o * y.1 o) (t : polynomial_grid g) :
    (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F).1 x =
      κ ^ d * ((indexed_profile_mass κ t)⁻¹ * (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : indexed_profile_mass κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : polynomial_grid g → ℂ := (indexed_profile_mass κ t)⁻¹ • Pi.single t 1 with h_arg_12360
  have h_loc_17868 : ∀ u : ℂ, x.1 + u • Pi.single t 1 = indexed_profile_mass κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, h_arg_12360, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (holomorphic_subalgebra.exists_countable_compatible_extension F) (fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (holomorphic_subalgebra.differentiable_at_extension F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (complex_coordinate_domain g : Set (polynomial_grid g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (complex_coordinate_domain g).isOpen.mem_nhds y.2
  refine holomorphic_subalgebra.period_derivation_eq _ F (F := holomorphic_subalgebra.exists_countable_compatible_extension F)
    (fun z => (holomorphic_subalgebra.extend_apply_coe_1 F z).symm) x ?_
  rw [holomorphic_subalgebra.period_derivation_eq_coordinate]
  have com_102 : fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension F) y.1 v =
      (indexed_profile_mass κ t)⁻¹ * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension F) y.1 (Pi.single t 1) := by
    rw [h_arg_12360, map_smul, smul_eq_mul]
  rw [← com_102]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [h_loc_17868 u, period_eval_scale hF κ hu]

private theorem complement_jacobian_scale {F : polynomial_grid g → polynomial_index_space_1 g} {d : polynomial_grid g → ℕ}
    (h : ∀ s, period_degree_condition (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : complex_coordinate_domain g)
    (hxy : ∀ o, x.1 o = indexed_profile_mass κ o * y.1 o) :
    (holomorphic_subalgebra.complement_jacobian F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (holomorphic_subalgebra.complement_jacobian F).1 y := by
  have com_102 : ∀ z : complex_coordinate_domain g, (holomorphic_subalgebra.complement_jacobian F).1 z =
      (Matrix.of fun s t => (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (holomorphic_subalgebra.value_1 z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (indexed_profile_mass κ t)⁻¹ *
        (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, period_derivation_scale (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (indexed_profile_mass κ t)⁻¹)
    (Matrix.of fun s t => (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [com_102, com_102, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [indexed_profile_mass]
  ring

theorem period_degree_combine {F : polynomial_grid g → polynomial_index_space_1 g} {d : polynomial_grid g → ℕ}
    (h : ∀ s, period_degree_condition (d s) (F s)) : period_degree_condition (∑ s, d s + 2 * g + 2) (combine_polynomial_indices F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (upper_triangular_indices g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : complex_coordinate_domain g, matrix_of_coordinates y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (upper_triangular_indices g))⁻¹ * (holomorphic_subalgebra.complement_jacobian F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  have wed_100 : ∀ G : polynomial_index_space_1 g, G.1 x = holomorphic_subalgebra.value_1 x G := fun _ => rfl
  have hκ : holomorphic_subalgebra.value_1 x (distinguished_polynomial_index g) = x.1 none := rfl
  rw [wed_100, combine_polynomial_indices, map_smul, map_mul, map_pow, hκ, ← wed_100, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : complex_coordinate_domain g, matrix_of_coordinates y.1 = matrix_of_coordinates x.1 ∧ y.1 none = 1 := exists_siegel_lift_with_value hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [complement_jacobian_scale h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, indexed_profile_mass]
  | some p =>
    have := congrFun (symmetric_matrix_of_upper_injective hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem homogeneous_components_eq_zero {D : ℕ} {G : ℕ → polynomial_index_space_1 g} (h : ∀ d, period_degree_condition d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (matrix_of_coordinates x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, h_arg_14344⟩ := exists_siegel_lift_with_value hx κ
    have log_height_le_of_size_bound := congrArg (fun F : polynomial_index_space_1 g => holomorphic_subalgebra.value_1 z F) hs
    simp only [map_sum, map_zero] at log_height_le_of_size_bound
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← log_height_le_of_size_bound]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, h_arg_14344]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end w_arith.AbelianHeights_1
