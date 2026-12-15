import P.HomogeneousRelationOfDenseMultiples_M55648
import P.ExistsGaloisExtensionFinrankLeFactoria_M62099
import P.NumberFieldChartComparison_M28293

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Eff_100 Module

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem exists_separating_vector_over_base {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (finite_place_sum.K.obs_100.annihilator_condition_iff i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem projective_matrix_descent {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => ComplexArithmetic.K.mem_range_of_fixed_by_aut_1 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => exists_separating_vector_over_base i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem exists_linear_polynomial_dot (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace AbelianUniformizationData

variable (X : AbelianUniformizationData A σ g k N m)

private def exists_geometric_bound_of_generators : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) :=
  let c := X.exists_curve_derivation_bound
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem exists_commuting_lattice_unit {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.exists_curve_derivation_bound.represents_in_ratio_cover P y) {x}
    (e : (X.exp (X.linear *ᵥ eve_101 X.Ω x)).derivation_compatibility_of_realizations = specMap_1 ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map X.exists_geometric_bound_of_generators ψ h)).1 (e ▸ X.exists_derivation_test_family x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem exp_lattice_multiple_eq_zero (l) : X.exp (X.linear *ᵥ eve_101 X.Ω ((k : ℝ) • exists_kernel_vector_or_bounded_multiplier l)) = 0 := by
  rw [scale_estimate_real_smul, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem weighted_frame_of_homogeneous (l) : Wei_100 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.analytic_ball_subalgebra l, fun v => X.periodic l _ (by
    rw [← X.exp_lattice_multiple_eq_zero (2 • v)]
    congr 3
    ext <;> simp [exists_kernel_vector_or_bounded_multiplier] <;> ring)⟩

omit [NumberField K] in
private theorem weighted_frame_linear_combination_1 (w : Fin m → ℂ) : Wei_100 (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := exists_linear_polynomial_dot w
  simpa only [e, one_mul] using Wei_100.eval_binary_form X.weighted_frame_of_homogeneous hQ

omit [NumberField K] in
private theorem exists_exp_preimage (Q : WittCoordinateLift A σ) : ∃ x, X.exp (X.linear *ᵥ eve_101 X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.exp_parameter_spec.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem hom_103 {P : WittCoordinateLift A (RingHom.id K)} (dense : witt_lift_compatibility P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ eve_101 X.Ω (n • a))).derivation_compatibility_of_realizations = specMap_1 σ ≫ (n • P).derivation_compatibility_of_realizations) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.analytic_ball_subalgebra
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (eve_101 X.Ω x))) :=
    ⟨_, ex_ne_zero_2 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.exists_curve_derivation_bound.represents_in_ratio_cover (X.exp v).derivation_compatibility_of_realizations fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := value x
    exact (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators (X.exists_derivation_test_family x)).2 ⟨(Units.mk0 κ infinite_place_bounds_1)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, eval_smul_of_homogeneous_ternary hQ]
  refine mul_eq_zero_of_right _ (number_field_chart_comparison (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.exp_parameter_spec.1, X.exp_parameter_spec.2, X.exp_parameter_spec.3, X.exp_parameter_spec.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (eve_101 X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators (co v)).1 (p ▸ is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map X.exists_geometric_bound_of_generators (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, infinite_place_bounds_1, q⟩ := value (n • a)
    have := zero n
    rw [q, eval_smul_of_homogeneous_ternary hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinite_place_bounds_1)

end AbelianUniformizationData

theorem AbelianUniformizationData.exists_number_field_for_ratio_cover (X : AbelianUniformizationData A σ g k N m) (N₀ : N ≠ 0) (h_loc_9582 : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : WittCoordinateLift A (RingHom.id K)} (dense : witt_lift_compatibility P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.exists_curve_derivation_bound.represents_in_ratio_cover (j • P).derivation_compatibility_of_realizations (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : PeriodFormData K L g k N m),
      finrank ℚ L ≤ polynomial_complexity_bound_10 g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* ℂ, e.comp (algebraMap K Alg_100) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let j : V (Fin g) →+ finite_place_sum.ControlledFiberMap.BoundedCoefficientFamily (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ eve_101 X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • exists_kernel_vector_or_bounded_multiplier l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.exp_lattice_multiple_eq_zero l
  obtain ⟨L, _, _, le, deg, fix⟩ := exists_galois_extension_finrank_le (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (j := j) ⟨X.dim_eq, X.exi_130, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact DualLieFrames.T.mem_lattice_iff_exists_embedding.2 ⟨_, R.injective (by rw [hR, finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (DualLieFrames.T.mem_lattice_iff_exists_embedding.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.exp_parameter_spec.1, X.exp_parameter_spec.2, X.exp_parameter_spec.3, X.exp_parameter_spec.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ h_loc_9582
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L Alg_100)
  obtain ⟨a, ha⟩ := X.exists_exp_preimage (WittCoordinateLift.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ eve_101 X.Ω (n • a))).derivation_compatibility_of_realizations = specMap_1 (e.comp (algebraMap K Alg_100)) ≫ (n • P).derivation_compatibility_of_realizations := by
    rw [← hj, map_nsmul, hj]
    exact congrArg Eff_100.WittCoordinateLift.derivation_compatibility_of_realizations ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ infinite_place_bounds_1 hκ using fun n => X.exists_commuting_lattice_unit _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.integral_solution_of_inverse_matrices b)
  replace hC (x) : of C *ᵥ (X.form · x) = exi_109 N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := projective_matrix_descent i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => normalized_point_ne_zero X.exi_130 hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := Wei_100.projective_torus_dependence (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.exi_130 (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.weighted_frame_linear_combination_1 _) (fun b => X.weighted_frame_linear_combination_1 _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (normalized_point_ne_zero X.exi_130 hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.exists_exp_preimage (finite_place_sum.ControlledFiberMap.exists_alg_equiv_of_fixed_values (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.exists_commuting_lattice_unit (τ.symm : ℂ →+* ℂ) (X.exists_derivation_test_family x) (x := y)
            ((congrArg Eff_100.WittCoordinateLift.derivation_compatibility_of_realizations hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (infinite_place_bounds_1 n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.exi_130,
    X.ne_zero, X.weighted_frame_of_homogeneous, fun n => ⟨_, infinite_place_bounds_1 n, hκ n⟩, fun x b => ?_, fun Q n => X.hom_103 dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := exists_linear_polynomial_dot (C b - f • i ∘ M b)
  have := X.hom_103 dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end NumberFieldEmbeddings_1
