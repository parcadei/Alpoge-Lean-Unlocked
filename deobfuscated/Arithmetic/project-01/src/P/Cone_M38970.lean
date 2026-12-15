import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.ideal_class_condition

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem scale_map_surjective (X : ComplexTorusAction g k Γ) (z : Fin g → ℂ) : ∃ x, eve_101 X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem period_scale_sub (X : ComplexTorusAction g k Γ) (x y : V (Fin g)) : eve_101 X.Ω (x - y) = eve_101 X.Ω x - eve_101 X.Ω y := by
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  rw [← hR, map_sub]

theorem matrix_product_fixes_values (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := scale_map_surjective X z
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ infinite_place_bounds_1 this).symm

theorem lattice_translation_eigenvalue (q : ℕ) {l : auxiliary_index_type (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, period_function_condition_1 X.Ω X.lattice q F → F (x + chain_of_injective_reindexing l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (chain_of_injective_reindexing l) x))⁻¹, inv_ne_zero (ex_ne_zero_2 _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [trdeg_of_independent_coordinate_polynomials] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (ex_ne_zero_2 _), one_mul]

omit [Fintype ι] in
theorem galois_period_polynomial_compatibility (hψ' : ∀ j, period_function_condition_1 X.Ω X.lattice q (ψ' j))
    (h_loc_12373 : ∀ j, galois_period_compatibility σ.1 (X.action σ) (ψ j) (ψ' j)) (h_analytic_55 : ∀ i, period_function_condition_1 X.Ω X.lattice q' (Φ' i))
    (h_loc_22668 : ∀ i, galois_period_compatibility σ.1 (X.action σ) (Φ i) (Φ' i)) (a : auxiliary_index_type (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (chain_of_injective_reindexing a)) = ψ' j (chain_of_injective_reindexing a')) ∧ ∀ i, σ.1 (Φ i (chain_of_injective_reindexing a)) = Φ' i (chain_of_injective_reindexing a') := by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_bounded_closure a
  obtain ⟨a', h⟩ := X.exists_finite_congruence_representatives_1 σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => action_apply_reindexed (hψ' j) (h_loc_12373 j) n₀ ha h, fun i => action_apply_reindexed (h_analytic_55 i) (h_loc_22668 i) n₀ ha h⟩

omit [Fintype ι] in
theorem projective_torus_dependence (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (h_loc_15386 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 X.Ω a)) * φ i (eve_101 X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (eve_101 X.Ω x)) p.1 * φ p.2 (eve_101 X.Ω x) := by
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (complex_of_rooted_direction_system x.1 ⬝ᵥ eve_101 X.Ω x)), mul_ne_zero infinite_place_bounds_1 (ex_ne_zero_2 _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (eve_101 X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, h_loc_15386, smul_eq_mul]
  ring

theorem con_100 (E : Pro_100 f Λ) (hΛ : ∀ a, eve_101 X.Ω a ∈ Λ ↔ a ∈ X.period_subgroup_locus)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, period_function_condition_1 X.Ω X.lattice q (ψ' j)) (h_analytic_55 : ∀ i, period_function_condition_1 X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (h_loc_15386 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 X.Ω a)) * φ i (eve_101 X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  have dependent_pair_germ_bound (z : Fin g → ℂ) : eve_101 X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have lie_filtration_condition := matrix_product_fixes_values hκ hD hC
  let BoundedTranscendenceData : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let SubspaceDivisorData : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have h_loc_7506 (v) : BoundedTranscendenceData v = D *ᵥ v := by simp [BoundedTranscendenceData]
  have h_loc_22091 (v) : SubspaceDivisorData v = C *ᵥ v := by simp [SubspaceDivisorData]
  have h_loc_20032 (u) : HasFDerivAt (fun z => D *ᵥ f z) (BoundedTranscendenceData.comp (fderiv ℂ f u)) u := by
    have := BoundedTranscendenceData.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, h_loc_7506] using this
  have FieldPredicateClosure : Differentiable ℂ fun z => D *ᵥ f z := fun u => (h_loc_20032 u).differentiableAt
  have pri_104 : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 FieldPredicateClosure p.1).mul (hφ p.2)
  have h_loc_190 (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← lie_filtration_condition z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [h_loc_15386, dependent_pair_germ_bound, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable_on_1 isOpen_univ pri_104.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (h_loc_190 z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.period_subgroup_locus := (hΛ _).1 (by rwa [period_scale_sub, dependent_pair_germ_bound, dependent_pair_germ_bound])
    obtain ⟨l, hl, el⟩ := ComplexTorusAction.mem_period_lattice_iff.1 mem
    have specialize_integer_variables : R.symm z = R.symm w + chain_of_injective_reindexing l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := lattice_translation_eigenvalue q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := lattice_translation_eigenvalue q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := projective_torus_dependence hκ hD h_loc_15386 (R.symm z)
    obtain ⟨t, -, ht⟩ := projective_torus_dependence hκ hD h_loc_15386 (R.symm w)
    rw [dependent_pair_germ_bound] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [specialize_integer_variables, h₁ _ (hψ' _), h₂ _ (h_analytic_55 _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (pri_104 u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (h_loc_20032 u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, h_loc_7506, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (SubspaceDivisorData.comp (BoundedTranscendenceData.comp (fderiv ℂ f u))) u := by
      have := SubspaceDivisorData.hasFDerivAt.comp u (h_loc_20032 u)
      simpa only [Function.comp_def, h_loc_22091, lie_filtration_condition] using this
    refine E.projective_derivative_injective u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, h_loc_22091, h_loc_7506, e, mulVec_smul, lie_filtration_condition]

theorem cone_condition_of_prime_windows (E : Pro_100 f Λ) (hΛ : ∀ a, eve_101 X.Ω a ∈ Λ ↔ a ∈ X.period_subgroup_locus)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, period_function_condition_1 X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, period_function_condition_1 X.Ω X.lattice q (ψ' j))
    (h_loc_12373 : ∀ j, galois_period_compatibility σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, period_function_condition_1 X.Ω X.lattice q' (Φ i)) (h_analytic_55 : ∀ i, period_function_condition_1 X.Ω X.lattice q' (Φ' i))
    (h_loc_22668 : ∀ i, galois_period_compatibility σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ h_loc_15386 using fun i => (h_analytic_55 i).1
  have K := con_100 E hΛ hκ hD hC hψ' h_analytic_55 ne' hφ h_loc_15386
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.analytic_immersion_algebraic_dependence v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.continuous_of_power_perturbation_bound.mul (hΦ p.2).1.continuous_of_power_perturbation_bound)
    have H₀ : H = 0 := Hc.ext_on dense_rat continuous_zero fun x hx => (exists_preimage_of_nsmul_kernel hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := galois_period_polynomial_compatibility hψ' h_loc_12373 h_analytic_55 h_loc_22668 b
      obtain ⟨s, -, hs⟩ := projective_torus_dependence hκ hD h_loc_15386 (chain_of_injective_reindexing b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (chain_of_injective_reindexing b) * Φ p.2 (chain_of_injective_reindexing b))) =
          s • fun p => (D *ᵥ f (eve_101 X.Ω (chain_of_injective_reindexing b'))) p.1 * φ p.2 (eve_101 X.Ω (chain_of_injective_reindexing b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := scale_map_surjective X z
  obtain ⟨s, s₀, hs⟩ := projective_torus_dependence hκ hD h_loc_15386 u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem projective_period_change_of_basis (E : Pro_100 f Λ) (hΛ : ∀ a, eve_101 X.Ω a ∈ Λ ↔ a ∈ X.period_subgroup_locus)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.period_subgroup_locus := by
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, matrix_product_fixes_values hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [period_scale_sub]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ infinite_place_bounds_1), one_smul]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.ideal_class_condition
