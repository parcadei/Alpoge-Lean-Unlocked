import P.ExistsCommonValuationDenominator_M37873
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

theorem homogeneous_ideal_vanishes_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

section
variable {X κ n : Type} (𝒜 : Subalgebra ℂ (X → ℂ))
theorem eval_mem_of_coordinates_mem (Φ : MvPolynomial κ ℂ) {f : X → κ → ℂ} (h : ∀ i, (fun x => f x i) ∈ 𝒜) :
    (fun x => eval (f x) Φ) ∈ 𝒜 := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact 𝒜.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact 𝒜.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact 𝒜.mul_mem hp (h i)
theorem det_and_mul_adjugate_mem [Fintype n] [DecidableEq n] {M N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => M x i j) ∈ 𝒜)
    (h' : ∀ i j, (fun x => N x i j) ∈ 𝒜) :
    (fun x => (N x).det) ∈ 𝒜 ∧ ∀ i j, (fun x => (M x * (N x).adjugate) i j) ∈ 𝒜 := by
  let M' : Matrix n n 𝒜 := of fun i j => ⟨_, h i j⟩
  let N' : Matrix n n 𝒜 := of fun i j => ⟨_, h' i j⟩
  let φ : X → 𝒜 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒜.val.toRingHom
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert ((M' * N'.adjugate) i j).2 using 1
    refine funext fun x => ?_
    have e := map_mul (φ x).mapMatrix M' N'.adjugate
    rw [(φ x).map_adjugate] at e
    exact (congrFun (congrFun e i) j).symm
end

def analytic_germ_subalgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def line_analytic_subalgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x z : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | DifferentiableAt ℂ f x ∧ fderiv ℂ f x z = 0}
  mul_mem' h h' := ⟨h.1.mul h'.1, by rw [fderiv_mul h.1 h'.1]; simp [h.2, h'.2]⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [fderiv_add h.1 h'.1]; simp [h.2, h'.2]⟩
  algebraMap_mem' a := ⟨differentiableAt_const a, by
    change fderiv ℂ (fun _ : E => a) x z = 0
    simp⟩
theorem exponential_growth_on_strip {f : ℂ → ℂ} (h : entire_function_condition f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖f u‖ ≤ C * Real.exp (C * u.im) :=
  let ⟨C, hC⟩ := h
  ⟨C, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC I (by simp) (by simp))) (Real.exp_pos _), hC⟩
def growth_function_subalgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | entire_function_condition f}
  mul_mem' h h' := by
    obtain ⟨C, c0, h⟩ := exponential_growth_on_strip h
    obtain ⟨D, d0, h'⟩ := exponential_growth_on_strip h'
    refine ⟨C * D + C + D, fun u h1 h2 => ?_⟩
    have h3 : 0 ≤ C * D := mul_nonneg c0 d0
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (h u h1 h2) (h' u h1 h2) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  add_mem' h h' := by
    obtain ⟨C, c0, h⟩ := exponential_growth_on_strip h
    obtain ⟨D, d0, h'⟩ := exponential_growth_on_strip h'
    refine ⟨C + D, fun u h1 h2 => (norm_add_le _ _).trans ?_⟩
    rw [add_mul C D (Real.exp _)]
    exact add_le_add ((h u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) c0))
      ((h' u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) d0))
  algebraMap_mem' a := ⟨‖a‖, fun u _ h2 => le_mul_of_one_le_right (norm_nonneg a)
    (Real.one_le_exp (mul_nonneg (norm_nonneg a) (by linarith)))⟩

theorem analytic_derivative_estimate_4 : orbit_closure_condition := by
  intro u1 n0 analytic_continuity_13 analytic_invariant_function_property G d _ h S Γ extended_automorphy_subgroup s exists_congruent_lift_of_small_coordinates a local_orbit_comparison conn hG hE hs hg ha dif_105 hS matrix_condition_of_eq_one k Φ hΦ hinv
  obtain ⟨F, hF⟩ : ∃ F : conjugate_point_condition G d (coordinate_linear_map_2 G × coordinate_linear_map_2 G) → ℂ, F = fun p =>
    eval (fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => ((of fun i j => p.2.2 (i, j)) * (extended_automorphy_subgroup p.2.1).adjugate : upper_half_plane_relation G ℂ) x.1 x.2) Φ := ⟨_, rfl⟩
  have ana_103 : ∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ (fun p : conjugate_point_condition G d (coordinate_linear_map_2 G × coordinate_linear_map_2 G) => (extended_automorphy_subgroup p.2.1).det) p := by
    intro p hp
    have h1 := det_and_mul_adjugate_mem (analytic_germ_subalgebra p) (M := fun p => of fun i j => p.2.2 (i, j)) (N := fun p => extended_automorphy_subgroup p.2.1)
      (fun i j => analyticAt_pi_iff.1 (analyticAt_snd.comp analyticAt_snd) (i, j))
      fun i j => ((hG p hp).1 i j _ rfl).comp (f := fun p : conjugate_point_condition G d (coordinate_linear_map_2 G × coordinate_linear_map_2 G) => p.2.1)
        (analyticAt_fst.comp analyticAt_snd)
    exact ⟨hF ▸ eval_mem_of_coordinates_mem (analytic_germ_subalgebra p) Φ fun x => h1.2 x.1 x.2, h1.1⟩
  have ex : ∀ β, Lift h S β → entire_function_condition (fun u => F (β u)) ∧ entire_function_condition fun u => (extended_automorphy_subgroup (β u).2.1).det ^ 2 := by
    intro β hβ
    have h1 := det_and_mul_adjugate_mem growth_function_subalgebra (M := fun u => of fun i j => (β u).2.2 (i, j)) (N := fun u => extended_automorphy_subgroup (β u).2.1)
      (fun i j => (hE β hβ i j).2) fun i j => (hE β hβ i j).1
    exact ⟨hF ▸ eval_mem_of_coordinates_mem growth_function_subalgebra Φ fun x => h1.2 x.1 x.2, growth_function_subalgebra.pow_mem h1.1 2⟩
  have exists_uniform_adjoint_residual_bound : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, exists_rational_matrix_polynomials γ p.2) = F p ∧ (extended_automorphy_subgroup (exists_rational_matrix_polynomials γ p.2).1).det ^ 2 = (extended_automorphy_subgroup p.2.1).det ^ 2 := by
    intro γ hγ p hp
    obtain ⟨ε, e1, e2⟩ := (hG p hp).2 γ hγ
    have d1 : (integral_matrix_over_ring ℂ γ).det ^ 2 = 1 := by
      have h1 := congrArg (Int.castRingHom ℂ) (Int.isUnit_sq (SymplecticGroup.symplectic_det γ.2))
      rwa [map_pow, map_one, RingHom.map_det] at h1
    have d2 : (integral_matrix_over_ring ℂ γ).adjugate = (integral_matrix_over_ring ℂ γ).det • integral_matrix_over_ring ℂ γ⁻¹ := by
      rw [← Matrix.mul_one (adjugate _), ← integral_matrix_one, ← mul_inv_cancel γ, integral_matrix_mul, ← Matrix.mul_assoc, adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    refine ⟨?_, by
      rw [exists_rational_matrix_polynomials, e2, det_smul, det_mul, mul_pow, mul_pow, pow_right_comm, e1, d1, one_pow, one_mul, one_mul]⟩
    rw [hF]
    simp only [exists_rational_matrix_polynomials, e2, adjugate_smul, adjugate_mul_distrib, d2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc]
    rw [homogeneous_ideal_vanishes_smul hΦ, homogeneous_ideal_vanishes_smul hΦ, pow_right_comm, pow_mul, pow_mul, e1, d1, one_pow, one_pow, one_mul, one_mul]
    exact hinv _ ⟨p, hp, rfl⟩ _ (Γ.inv_mem hγ)
  obtain ⟨P, hP, hP'⟩ := analytic_invariant_function_property G d _ h S Γ local_orbit_comparison F (fun p hp => (ana_103 p hp).1) (fun γ hγ p hp => (exists_uniform_adjoint_residual_bound γ hγ p hp).1)
    fun β hβ => (ex β hβ).1
  obtain ⟨Q, hQ, hQ'⟩ := analytic_invariant_function_property G d _ h S Γ local_orbit_comparison (fun p => (extended_automorphy_subgroup p.2.1).det ^ 2) (fun p hp => (ana_103 p hp).2.pow 2)
    (fun γ hγ p hp => (exists_uniform_adjoint_residual_bound γ hγ p hp).2) fun β hβ => (ex β hβ).2
  have g1 : matrix_analytic_on ℂ (fun w => extended_automorphy_subgroup (s w)) {a} := by
    intro i j x hx
    rw [hx]
    exact AnalyticAt.comp (g := fun v => extended_automorphy_subgroup v i j) (f := s) ((hG _ hS.self_of_nhds).1 i j (s a) rfl) hs
  obtain ⟨g2, -, lift_compatibility_of_intertwining⟩ := (u1 ℂ _ {a}).2.2 _ _ g1
  have level_subgroup_of_matrix_and_polynomial := ((u1 ℂ _ {a}).1 _ _ _ _ _ hg (lift_compatibility_of_intertwining (by rintro _ rfl; rwa [← ha]))).1
  have hD := hS.and ((g2 a rfl).continuousAt.eventually_ne (by rwa [← ha]))
  have e : ∀ w, eval (fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => (exists_congruent_lift_of_small_coordinates w * (extended_automorphy_subgroup (s w))⁻¹ : upper_half_plane_relation G ℂ) x.1 x.2) Φ =
      F (w, s w, fun x => exists_congruent_lift_of_small_coordinates w x.1 x.2) * ((extended_automorphy_subgroup (s w)).det ^ 2)⁻¹ ^ k := fun w => by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [homogeneous_ideal_vanishes_smul hΦ, hF, mul_comm, pow_mul, inv_pow]
    rfl
  have key := matrix_condition_of_eq_one (fun w => eval (fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => (exists_congruent_lift_of_small_coordinates w * (extended_automorphy_subgroup (s w))⁻¹ : upper_half_plane_relation G ℂ) x.1 x.2) Φ)
    (eval_mem_of_coordinates_mem (analytic_germ_subalgebra a) Φ fun x => level_subgroup_of_matrix_and_polynomial x.1 x.2 a rfl) ⟨_, hD, by
      obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, mul_106, -⟩ := n0 (d → ℂ) d
        {w | (w, s w, fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => exists_congruent_lift_of_small_coordinates w x.1 x.2) ∈ S ∧ (extended_automorphy_subgroup (s w)).det ≠ 0} id
      have a2 := mul_106 (fun w => (extended_automorphy_subgroup (s w)).det ^ 2)
        ⟨Q, hQ, fun w hw => hQ' (w, s w, fun x => exists_congruent_lift_of_small_coordinates w x.1 x.2) hw.1⟩ fun w hw => pow_ne_zero 2 hw.2
      have h1 := shifted_commutator_sandwich_eq_zero Bool (fun w b => cond b (F (w, s w, fun x => exists_congruent_lift_of_small_coordinates w x.1 x.2)) ((extended_automorphy_subgroup (s w)).det ^ 2)⁻¹)
        (MvPolynomial.X true * MvPolynomial.X false ^ k) (by
          rintro (_ | _)
          · simp only [cond_false]; exact a2
          · simp only [cond_true]; exact ⟨P, hP, fun w hw => hP' (w, s w, fun x => exists_congruent_lift_of_small_coordinates w x.1 x.2) hw.1⟩)
      simp only [map_mul, map_pow, MvPolynomial.eval_X, cond_true, cond_false, ← e] at h1
      exact h1⟩
    ((eventually_all.2 fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => (level_subgroup_of_matrix_and_polynomial x.1 x.2 a rfl).eventually_analyticAt).mono fun w hw z hz =>
      (eval_mem_of_coordinates_mem (line_analytic_subalgebra w z) Φ fun x => ⟨(hw x).differentiableAt, congrFun (congrFun hz x.1) x.2⟩).2)
  rintro _ ⟨p, hp, rfl⟩
  refine sub_eq_zero.1 ((congrArg (· - _) (congrFun hF p).symm).trans (analytic_continuity_13 G d _ h S Γ local_orbit_comparison conn
    (fun p => F p - (extended_automorphy_subgroup p.2.1).det ^ (2 * k) * eval (fun x => (1 : upper_half_plane_relation G ℂ) x.1 x.2) Φ)
    (fun p hp => ((ana_103 p hp).1.sub (((ana_103 p hp).2.pow _).mul analyticAt_const)).restrictScalars)
    ⟨a, fun w => (s w, fun x => exists_congruent_lift_of_small_coordinates w x.1 x.2),
      hs.continuousAt.prodMk (continuousAt_pi.2 fun x => (hg x.1 x.2 a rfl).continuousAt),
      (hD.and key).mono fun w hw => ⟨hw.1.1, ?_⟩⟩ p hp))
  have h1 := hw.2
  beta_reduce at h1 ⊢
  rw [e, ← ha, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105)] at h1
  rw [← h1, pow_mul, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hw.1.2), one_pow, mul_one, sub_self]

def principal_block_linear_map (g r : ℕ) : upper_half_plane_relation (g + r) ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ where
  toFun := algebraic_descent_of_valuation_tests
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem descent_one_1 : algebraic_descent_of_valuation_tests (1 : upper_half_plane_relation (g + r) ℂ) = 1 :=
  submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)

theorem analytic_continuity_7 : lie_action_condition := by
  intro u1 mem_subfield_of_algebraic_sequence m1 g r d _ _ 𝔫 c a hc h1 hU A hA
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (upper_half_plane_relation (g + r) ℂ), ∀ A, A ∈ W ↔ PlaceSpecialization A ∧ (∀ j, A *ᵥ low ℂ g j = 0) ∧
      (∀ z : upper_half_plane_relation g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → algebraic_descent_of_valuation_tests A ∈ exists_common_valuation_denominator (is_admissible_matrix.toC z)) ∧
      ∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, algebraic_descent_of_valuation_tests A * b - b * algebraic_descent_of_valuation_tests A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 :=
    ⟨matrix_subspace_2 _ ℂ ⊓ ((⨅ j, LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) ⊓
      ((⨅ (z : upper_half_plane_relation g ℚ) (_ : ∀ b ∈ 𝔫, z * b = b * z), exists_common_valuation_denominator (is_admissible_matrix.toC z)) ⊓
        ⨅ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫).comap (LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b)).comap (principal_block_linear_map g r)),
      fun A => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; rfl⟩
  have transfer_definable_iff_from_distinguished_model : ∀ {m n : Type} {f : (d → ℂ) → Matrix m n ℂ}, matrix_analytic_on ℂ f {a} → ∀ i j, DifferentiableAt ℂ (fun y => f y i j) a :=
    fun h i j => (h i j a rfl).differentiableAt
  have ac : ∀ {m n : Type} (x : Matrix m n ℂ), matrix_analytic_on ℂ (fun _ : d → ℂ => x) {a} := fun _ _ _ => analyticOnNhd_const
  have bounded_polynomial_projection : ∀ {m n : Type} (x : Matrix m n ℂ) z, matrix_directional_derivative ℂ (fun _ : d → ℂ => x) a z = 0 := fun x z => by
    ext i j; simp [matrix_directional_derivative]
  have hD : ∀ z, matrix_directional_derivative ℂ c a z ∈ W := fun z => by
    refine (hW _).2 ⟨?_, fun j => ?_, fun y hy => ?_, fun b hb => ?_⟩
    · have t1 : matrix_analytic_on ℂ (fun y => (c y)ᵀ) {a} := fun i j => hc j i
      obtain ⟨t2, matrix_submodule_bound_combined⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac (J (Fin (g + r)) ℂ))
      obtain ⟨integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 hc
      have polynomial_criterion_of_valuation_reduction := directional_derivative_mem_subspace ⊥ (transfer_definable_iff_from_distinguished_model integral_base_of_positive_level) (J (Fin (g + r)) ℂ)
        (hU.mono fun w hw => sub_eq_zero.2 (SymplecticGroup.mem_iff'.1 hw.1)) z
      rw [valuation_of_lie_reduction_1 a rfl, matrix_submodule_bound_combined a rfl, bounded_polynomial_projection, h1, Matrix.mul_zero, add_zero, Matrix.mul_one, transpose_one, Matrix.one_mul] at polynomial_criterion_of_valuation_reduction
      exact polynomial_criterion_of_valuation_reduction
    · have t1 : ∀ᶠ w in 𝓝 a, c w (.inl (Fin.natAdd g j)) (.inl (Fin.natAdd g j)) ≠ -1 :=
        (hc _ _ a rfl).continuousAt.eventually_ne (by rw [h1, one_apply_eq]; norm_num)
      refine directional_derivative_mem_subspace (LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) (transfer_definable_iff_from_distinguished_model hc) 1 ((hU.and t1).mono fun w hw => ?_) z
      change (c w - 1) *ᵥ low ℂ g j = 0
      rw [sub_mulVec, one_mulVec, sub_eq_zero]
      refine (hw.1.2.1 j).resolve_right fun h => hw.2 ?_
      simpa [low] using congrFun h (.inl (Fin.natAdd g j))
    · exact directional_derivative_mem_subspace ((exists_common_valuation_denominator (is_admissible_matrix.toC y)).comap (principal_block_linear_map g r)) (transfer_definable_iff_from_distinguished_model hc) 0 (hU.mono fun w hw => by
        rw [sub_zero]; exact mem_matrix_centralizer_iff.2 (hw.2.2.1 y hy).symm) z
    · have t0 : algebraic_descent_of_valuation_tests (c a) = 1 := by rw [h1, descent_one_1]
      have t1 : matrix_analytic_on ℂ (fun y => algebraic_descent_of_valuation_tests (c y)) {a} := fun i j => hc _ _
      have prime_condition_of_torsion_uniformization : (algebraic_descent_of_valuation_tests (c a)).det ≠ 0 := by rw [t0, det_one]; exact one_ne_zero
      obtain ⟨t2, matrix_submodule_bound_combined⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac b)
      obtain ⟨integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 (((u1 ℂ _ {a}).2.2 _ _ t1).2.2 (by rintro _ rfl; exact prime_condition_of_torsion_uniformization))
      have polynomial_criterion_of_valuation_reduction := directional_derivative_mem_subspace (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫) (transfer_definable_iff_from_distinguished_model integral_base_of_positive_level) 0 (hU.mono fun w hw => by rw [sub_zero]; exact hw.2.2.2 b hb) z
      rw [valuation_of_lie_reduction_1 a rfl, matrix_submodule_bound_combined a rfl, (mem_subfield_of_algebraic_sequence ℂ _ _ _ a z t1 prime_condition_of_torsion_uniformization).1, bounded_polynomial_projection, t0, inv_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul,  Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg] at polynomial_criterion_of_valuation_reduction
      exact polynomial_criterion_of_valuation_reduction
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (hW A).1 ((Submodule.span_le (p := W)).2 (by
    rintro _ ⟨i, rfl⟩
    simpa only [exists_integral_adjoint_separator, h1, inv_one, Matrix.mul_one, SetLike.mem_coe] using hD (Pi.single i 1)) hA)
  obtain ⟨x, v, S, s1, s2, rfl⟩ := ((m1 g r).2.1 ℂ A 0).1 ⟨shifted_commutator_sandwich_eq_zero, fun j => by rw [mul_106, neg_zero, zero_smul]⟩
  rw [recover_common_denominator_parameter m1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  exact ⟨x, v, S, s1, s2, rfl, fun z hz => (mem_matrix_centralizer_iff.1 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection z hz)).symm, scaled_product_le_scaled_sq⟩

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
