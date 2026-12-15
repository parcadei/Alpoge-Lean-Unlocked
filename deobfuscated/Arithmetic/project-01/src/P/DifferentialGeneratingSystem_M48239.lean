import P.WittCoordinateLift_M29234
import P.EvalAddEqMul_M02929
import P.IntegerBoxCard_M20704
import P.ExistsContinuousPolynomialDividedDiffe_M08910
import P.EventuallyPlaneIntegralEstimate_M21546

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelGeometry.Count_1.OrthogonalTripotentDecomposition

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticCoordinateCharts AnalyticFieldExtensions_1.F.MetricLimit AnalyticFieldExtensions_1.GL.AnalyticContinuity_1

def complex_linear_map_of_rational {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rational_linear_map_apply {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    complex_linear_map_of_rational κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem specialization_growth_affine {N ℓ : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization N ℓ} (hT : Tendsto T IrreducibleChartCriterion atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : specialization_growth_condition_2 T S (fun m y => a m + L m y.1) := by
  classical
  refine specialization_growth_add analytic_polynomial_holds hT (specialization_growth_const_1 analytic_extension_polynomial_condition_holds finite_parameter_condition_holds hT a) ?_
  refine specialization_growth_congr (specialization_growth_finset_sum_1 analytic_polynomial_holds analytic_extension_polynomial_condition_holds finite_parameter_condition_holds hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => specialization_growth_mul_const analytic_extension_polynomial_condition_holds hT _ (specialization_growth_coordinate finite_parameter_condition_holds hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem specialization_analytic_comp {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) {S : UltrafilterSpecialization N ℓ} (hB : Base T S)
    (h_loc_1633 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => eval_product_coeff_relation (h_loc_1633 m j)) IrreducibleChartCriterion (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      power_series_evaluation_condition S (fun m x => RationalMatrixFamilyBounds T m < ((h_loc_1633 m + (L x.1 + complex_linear_map_of_rational κ' x.2)) j).im)) :
    specialization_growth_condition_2 T S (fun m x => φ (matrix_intertwines_complexification (h_loc_1633 m + (L x.1 + complex_linear_map_of_rational κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : HomogeneousEliminationData ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else eval_product_coeff_relation (h_loc_1633 m j) - qs j
      c := fun m i => eval_product_coeff_relation (h_loc_1633 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      map_c_four_cube_ne_c_six_sq := fun _ _ => Complex.exp_ne_zero _
      tendsto_lambda_at_top := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * eval_product_coeff_relation (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, h_arg_3574⟩ := hB
    have exh_100 : Tendsto (fun m => Real.log (T m)) IrreducibleChartCriterion atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_arg_3574, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      exh_100.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m weight_le hIm h_loc_4295
    intro x hx
    have pol_110 : 1 ≤ T m := hT.2 m
    have h_loc_18580 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_loc_18580.le _)]
    intro i
    show ‖eval_product_coeff_relation (h_loc_1633 m (e.symm i).1) * eval_product_coeff_relation (complex_linear_map_of_rational κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← eval_add_eq_mul, norm_q_param_1, Real.rpow_def_of_pos h_loc_18580, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (weight_le x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by linarith))
    have h_le_7039 : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_loc_23475 := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, RationalMatrixFamilyBounds] at h_loc_23475
    exact finite_product_perturbation_bound _ _ _ _ _ _ (norm_nonneg _) h_le_7039 h_loc_4295 (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, product_coefficient_zero]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (linear_coeff_relation ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact analytic_coordinate_projection _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (analytic_first_coordinate _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show eval_product_coeff_relation (h_loc_1633 m j + (L y.1 j + complex_linear_map_of_rational κ' y.2 j)) =
      (if h : P j then π.exists_fixed_tripotent_of_idempotent m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * eval_product_coeff_relation (L y.1 j)
    rw [eval_add_eq_mul, eval_add_eq_mul]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, π, Equiv.symm_apply_apply, rational_linear_map_apply]
      ring
    · rw [dif_neg h]
      simp [π, h, rational_linear_map_apply, (h1 j h).1, product_coefficient_zero]

structure ConvexCoordinateChart (M : ProjectiveImageCriterion) (β L : Type) where
  T : ℕ → ℝ
  g : projective_image_data M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  LieRepresentationData : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace ConvexCoordinateChart

variable {M : ProjectiveImageCriterion} {β L : Type} [Fintype β] [Fintype L] (cd : ConvexCoordinateChart M β L) (x0 : ℕ → X M.K 0)

abbrev FiniteRelationWitnesses : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def GeometricallyPrimeLinearPresentation : ℕ := Fintype.card cd.FiniteRelationWitnesses

def variable_degree_and_coeff_le : cd.FiniteRelationWitnesses ≃ Fin cd.GeometricallyPrimeLinearPresentation := Fintype.equivFin _

def normalized_coordinate_ratio : cd.FiniteRelationWitnesses → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => complex_linear_map_of_rational cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (complex_linear_map_of_rational cd.μ' x.1) l

def exists_map_of_aeval_eq_zero_iff (m : ℕ) (x : X M.K 0) : X cd.GeometricallyPrimeLinearPresentation cd.ℓ :=
  (fun q => cd.normalized_coordinate_ratio (cd.variable_degree_and_coeff_le.symm q) m x - cd.normalized_coordinate_ratio (cd.variable_degree_and_coeff_le.symm q) m (x0 m), complex_linear_map_of_rational cd.μ' x.1)

def det_rename_update_eq_update_row : (Fin cd.GeometricallyPrimeLinearPresentation → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.variable_degree_and_coeff_le (Sum.inr (Sum.inl i))

def zero_free_polydisc_iff_ring_bifiltration : (Fin cd.GeometricallyPrimeLinearPresentation → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.variable_degree_and_coeff_le (Sum.inr (Sum.inr i))

def analytic_section_coefficient (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.variable_degree_and_coeff_le (Sum.inl e))

def complex_sequence_coord (m : ℕ) : Fin M.K → ℂ := complex_linear_map_of_rational cd.κ (complex_linear_map_of_rational cd.μ (x0 m).1)

def residue_subspace_element : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((complex_linear_map_of_rational cd.κ).comp cd.det_rename_update_eq_update_row).comp (LinearMap.fst ℂ _ _) + (complex_linear_map_of_rational cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : Fin M.K → ℂ :=
  cd.complex_sequence_coord x0 m + (complex_linear_map_of_rational cd.κ (cd.det_rename_update_eq_update_row y.1) + complex_linear_map_of_rational cd.κ' y.2)

def coefficient_linear_map_3 (m : ℕ) : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.zero_free_polydisc_iff_ring_bifiltration.comp (LinearMap.fst ℂ _ _)

def lie_residual_commutes (m : ℕ) : Fin cd.r → ℂ := cd.B m (complex_linear_map_of_rational cd.μ' (x0 m).1)

def presentation_coordinate (m : ℕ) (t : Fin cd.GeometricallyPrimeLinearPresentation → ℂ) : Fin M.K → ℂ :=
  cd.complex_sequence_coord x0 m + complex_linear_map_of_rational cd.κ' (cd.ρ m (cd.lie_residual_commutes x0 m)) +
    (complex_linear_map_of_rational cd.κ (cd.det_rename_update_eq_update_row t) + complex_linear_map_of_rational cd.κ' (cd.ρ m (cd.zero_free_polydisc_iff_ring_bifiltration t)))

def evaluate_relation_family : M.ι ⊕ β ⊕ L → ℕ → X cd.GeometricallyPrimeLinearPresentation cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.analytic_section_coefficient x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.analytic_section_coefficient x0 m y) (cd.presentation_coordinate x0 m y.1)) (cd.LieRepresentationData m l)

def DifferentialGeneratingSystem : EmbeddingParameters M where
  GeometricallyPrimeLinearPresentation := cd.GeometricallyPrimeLinearPresentation
  ℓ := cd.ℓ
  order_1 := cd.r
  nonarchimedean_sum_le_one_mul := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.exists_map_of_aeval_eq_zero_iff x0
  quartic_coordinate := cd.analytic_section_coefficient x0
  zeta := cd.zeta x0
  f := fun q => cd.evaluate_relation_family x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.coefficient_linear_map_3
  eg := fun e => cd.variable_degree_and_coeff_le (Sum.inl e)
  symmetric_shear_conjugation := fun m => cd.g m (x0 m)
  ThetaOrbitSeparation := cd.μ'

omit [Fintype β] [Fintype L]

theorem coefficient_linear_map_apply (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) : cd.coefficient_linear_map_3 m y = cd.B m y.2 - cd.zero_free_polydisc_iff_ring_bifiltration y.1 := rfl

theorem analytic_section_coefficient_initial (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.analytic_section_coefficient x0 m (cd.exists_map_of_aeval_eq_zero_iff x0 m x) = nat_matrix_cast (cd.g m x) := by
  funext e
  have adj_101 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [analytic_section_coefficient, exists_map_of_aeval_eq_zero_iff, Equiv.symm_apply_apply, normalized_coordinate_ratio, nat_matrix_cast]
  field_simp
  ring

theorem centered_linear_map_apply (m : ℕ) (x : X M.K 0) :
    cd.det_rename_update_eq_update_row (cd.exists_map_of_aeval_eq_zero_iff x0 m x).1 = complex_linear_map_of_rational cd.μ x.1 - complex_linear_map_of_rational cd.μ (x0 m).1 := by
  funext i
  simp [det_rename_update_eq_update_row, exists_map_of_aeval_eq_zero_iff, normalized_coordinate_ratio, LinearMap.funLeft_apply]

theorem transformed_residual_apply (m : ℕ) (x : X M.K 0) :
    cd.zero_free_polydisc_iff_ring_bifiltration (cd.exists_map_of_aeval_eq_zero_iff x0 m x).1 = cd.B m (complex_linear_map_of_rational cd.μ' x.1) - cd.lie_residual_commutes x0 m := by
  funext i
  simp [zero_free_polydisc_iff_ring_bifiltration, exists_map_of_aeval_eq_zero_iff, normalized_coordinate_ratio, lie_residual_commutes, LinearMap.funLeft_apply]

theorem zeta_initial_term (h_mem_1416 : ∀ z, complex_linear_map_of_rational cd.κ (complex_linear_map_of_rational cd.μ z) + complex_linear_map_of_rational cd.κ' (complex_linear_map_of_rational cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.exists_map_of_aeval_eq_zero_iff x0 m x) = x.1 := by
  rw [zeta, centered_linear_map_apply, complex_sequence_coord, map_sub]
  conv_rhs => rw [← h_mem_1416 x.1]
  show _ + (_ + complex_linear_map_of_rational cd.κ' (complex_linear_map_of_rational cd.μ' x.1)) = _
  abel

theorem coefficient_linear_map_initial (m : ℕ) (x : X M.K 0) : cd.coefficient_linear_map_3 m (cd.exists_map_of_aeval_eq_zero_iff x0 m x) = cd.lie_residual_commutes x0 m := by
  rw [coefficient_linear_map_apply, transformed_residual_apply]
  show cd.B m (complex_linear_map_of_rational cd.μ' x.1) - _ = _
  abel

theorem analytic_coordinate_decomposition (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (hh : cd.coefficient_linear_map_3 m y = cd.lie_residual_commutes x0 m) :
    cd.zeta x0 m y = cd.presentation_coordinate x0 m y.1 + complex_linear_map_of_rational cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [presentation_coordinate, zeta, ← hh, coefficient_linear_map_apply]
  simp only [map_sub]
  abel

theorem initial_term_left_inverse (h_mem_1416 : ∀ z, complex_linear_map_of_rational cd.κ (complex_linear_map_of_rational cd.μ z) + complex_linear_map_of_rational cd.κ' (complex_linear_map_of_rational cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.presentation_coordinate x0 m (cd.exists_map_of_aeval_eq_zero_iff x0 m x).1 = x.1 + complex_linear_map_of_rational cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.analytic_coordinate_decomposition x0 m _ (cd.coefficient_linear_map_initial x0 m x)
  rw [cd.zeta_initial_term x0 h_mem_1416] at e1
  generalize cd.exists_map_of_aeval_eq_zero_iff x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem analytic_section_growth (hT : Tendsto cd.T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization cd.GeometricallyPrimeLinearPresentation cd.ℓ) (e : M.ι) :
    specialization_growth_condition_2 cd.T S (fun m y => cd.analytic_section_coefficient x0 m y e) :=
  specialization_growth_add analytic_polynomial_holds hT (specialization_growth_const_1 analytic_extension_polynomial_condition_holds finite_parameter_condition_holds hT _)
    (specialization_growth_mul_const analytic_extension_polynomial_condition_holds hT _ (specialization_growth_coordinate finite_parameter_condition_holds hT _))

theorem specialization_growth_residual (hT : Tendsto cd.T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization cd.GeometricallyPrimeLinearPresentation cd.ℓ) (j : Fin M.K) :
    specialization_growth_condition_2 cd.T S (fun m y => cd.presentation_coordinate x0 m y.1 j) := by
  refine specialization_growth_congr (specialization_growth_affine hT (fun m => (cd.complex_sequence_coord x0 m + complex_linear_map_of_rational cd.κ' (cd.ρ m (cd.lie_residual_commutes x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((complex_linear_map_of_rational cd.κ).comp cd.det_rename_update_eq_update_row + ((complex_linear_map_of_rational cd.κ').comp (cd.ρ m)).comp cd.zero_free_polydisc_iff_ring_bifiltration))) ?_
  funext m y
  simp only [presentation_coordinate, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem specialization_growth_relation (hT : Tendsto cd.T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization cd.GeometricallyPrimeLinearPresentation cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.LieRepresentationData m l).totalDegree ≤ δ) (l : L) :
    specialization_growth_condition_2 cd.T S (cd.evaluate_relation_family x0 (Sum.inr (Sum.inr l))) := by
  refine specialization_growth_congr (specialization_growth_polynomial analytic_polynomial_holds analytic_field_extension_property_3 analytic_extension_polynomial_condition_holds finite_parameter_condition_holds hT
    (fun k m y => Sum.elim (cd.analytic_section_coefficient x0 m y) (cd.presentation_coordinate x0 m y.1) k) ?_ (fun m => cd.LieRepresentationData m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.analytic_section_growth x0 hT S e
  · exact cd.specialization_growth_residual x0 hT S j

theorem vanishing_of_homogeneous_saturation (hT : Tendsto cd.T IrreducibleChartCriterion atTop) : ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin M.K → ℂ)
    (to_laurent_series : X cd.GeometricallyPrimeLinearPresentation cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = h_loc_1633 + to_laurent_series x) ∧
      ∀ x, ‖to_laurent_series x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.residue_subspace_element‖] with m hm
  refine ⟨cd.complex_sequence_coord x0 m, cd.residue_subspace_element, fun x => by simp [zeta, residue_subspace_element], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.residue_subspace_element).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem eq_of_coefficient_map_eq (pol_110 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', complex_linear_map_of_rational cd.κ u + complex_linear_map_of_rational cd.κ' E = complex_linear_map_of_rational cd.κ u' + complex_linear_map_of_rational cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) (hh : cd.coefficient_linear_map_3 m y = cd.coefficient_linear_map_3 m y₀)
    (hg : cd.analytic_section_coefficient x0 m y = cd.analytic_section_coefficient x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have adj_101 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := pol_110 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.variable_degree_and_coeff_le.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold analytic_section_coefficient at this
    exact mul_left_cancel₀ adj_101 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.coefficient_linear_map_apply, cd.coefficient_linear_map_apply, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.coefficient_linear_map_3 m y - cd.coefficient_linear_map_3 m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.zero_free_polydisc_iff_ring_bifiltration (y.1 - y'.1) + (cd.coefficient_linear_map_3 m y - cd.coefficient_linear_map_3 m y') := by
    rw [cd.coefficient_linear_map_apply, cd.coefficient_linear_map_apply, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem snd_eq_projection_zeta (h_loc_16134 : ∀ u E, complex_linear_map_of_rational cd.μ' (complex_linear_map_of_rational cd.κ u + complex_linear_map_of_rational cd.κ' E) = E) (m : ℕ) (y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ) :
    y.2 = complex_linear_map_of_rational cd.μ' (cd.zeta x0 m y) := by
  have := h_loc_16134 (complex_linear_map_of_rational cd.μ (x0 m).1 + cd.det_rename_update_eq_update_row y.1) y.2
  rw [map_add (complex_linear_map_of_rational cd.κ), add_assoc] at this
  exact this.symm

theorem analytic_family_specialization_2 (h_loc_10516 : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield cd.T) (h_mem_1416 : ∀ z, complex_linear_map_of_rational cd.κ (complex_linear_map_of_rational cd.μ z) + complex_linear_map_of_rational cd.κ' (complex_linear_map_of_rational cd.μ' z) = z)
    (S : UltrafilterSpecialization cd.GeometricallyPrimeLinearPresentation cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (h_arg_12677 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (h_mem_2127 : ∀ᶠ m in IrreducibleChartCriterion, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in IrreducibleChartCriterion, RationalMatrixFamilyBounds cd.T m < ((x0 m).1 j).im) ∧
      power_series_evaluation_condition S (fun m y => RationalMatrixFamilyBounds cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), AnalyticAt ℂ φ q) :
    specialization_growth_condition_2 cd.T S (fun m y => φ (matrix_intertwines_complexification (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => matrix_intertwines_complexification (x0 m).1) IrreducibleChartCriterion (𝓝 qs) := by
    have exi_115 : ∀ᶠ m in IrreducibleChartCriterion, matrix_intertwines_complexification (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [h_mem_2127] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖eval_product_coeff_relation ((x0 m).1 j)‖ ≤ 1
      rw [norm_q_param_1, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (h_arg_12677 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => matrix_intertwines_complexification (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr exi_115))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (matrix_intertwines_complexification '' 𝔉) :=
    mem_closure_of_tendsto hqs (h_mem_2127.mono fun m hm => ⟨_, hm, rfl⟩)
  refine specialization_analytic_comp h_loc_10516 hbase (cd.complex_sequence_coord x0) ((complex_linear_map_of_rational cd.κ).comp cd.det_rename_update_eq_update_row) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (h_mem_1416 (x0 m).1) j
    rw [Pi.add_apply, rational_linear_map_apply cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show eval_product_coeff_relation ((x0 m).1 j) = eval_product_coeff_relation (complex_linear_map_of_rational cd.κ (complex_linear_map_of_rational cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have exh_100 : Tendsto (fun m => RationalMatrixFamilyBounds cd.T m) IrreducibleChartCriterion atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp h_loc_10516.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp exh_100)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖eval_product_coeff_relation ((x0 m).1 j)‖ ≤ Real.exp (-RationalMatrixFamilyBounds cd.T m)
    rw [norm_q_param_1, Real.exp_le_exp]
    nlinarith [rational_matrix_bound_nonneg cd.T m, Real.pi_gt_three]

end ConvexCoordinateChart

theorem exists_eventual_local_bound {K : ℕ} {T : ℕ → ℝ} (pol_110 : ∀ m, 1 ≤ T m) {S : UltrafilterSpecialization K 0} {c : ℝ}
    (twisted_real_part_cosine_bound : power_series_evaluation_condition S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ AnalyticFieldExtensions_1.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have h_le_209 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (pol_110 m) hη.le
  have hL : μ ∈ AnalyticFieldExtensions_1.GL.rational_specialization_set T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, twisted_real_part_cosine_bound] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have twisted_real_part_cosine_bound : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have has_fderiv_at_im_of_has_deriv_at : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_le_209 m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := h_le_209 m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem exists_compatible_specialization {K : ℕ} {T : ℕ → ℝ} (hT : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T) {S : UltrafilterSpecialization K 0} (contains_special_linear_2 : ContainsSpecialLinear_1 T S)
    (hMax : AnalyticFieldExtensions_1.GL.analytic_scale_condition T S) (has_fderiv_at_im_of_has_deriv_at : power_series_evaluation_condition S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : UltrafilterSpecialization K 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ AnalyticFieldExtensions_1.GL.Loc T S →
        power_series_evaluation_condition S' (fun m x => RationalMatrixFamilyBounds T m < (x.1 j).im) := by
  classical
  let exists_bounded_span_witness : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (RationalMatrixFamilyBounds T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_polynomial_regularity_holds (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => exists_bounded_span_witness m x = P)) contains_special_linear_2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, exists_bounded_span_witness m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ AnalyticFieldExtensions_1.GL.rational_specialization_set T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [has_fderiv_at_im_of_has_deriv_at] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ RationalMatrixFamilyBounds T m := by simpa [exists_bounded_span_witness] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_sq_le_rpow_2 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [exists_bounded_span_witness] using hP

def specialization_criterion {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : UltrafilterSpecialization K 0) (LieRepresentationData : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, complex_linear_map_of_rational κ (complex_linear_map_of_rational μ z) + complex_linear_map_of_rational κ' (complex_linear_map_of_rational μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c0, ∀ x ∈ S m, ‖complex_linear_map_of_rational μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in IrreducibleChartCriterion, ∃ c0, ∀ x ∈ S m, ‖B m (complex_linear_map_of_rational μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in IrreducibleChartCriterion, ∀ d ζ E, Bou_100 (LieRepresentationData m) d ζ → Bou_100 (LieRepresentationData m) d (ζ + complex_linear_map_of_rational κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem ultrafilter_specialization_estimate (M : ProjectiveImageCriterion) (T : ℕ → ℝ) (S : UltrafilterSpecialization M.K 0) (g : projective_image_data M) (h_loc_10516 : AnalyticFieldExtensions_1.GL.cross_ratios_in_subfield T)
    (contains_special_linear_2 : ContainsSpecialLinear_1 T S) (hMax : AnalyticFieldExtensions_1.GL.analytic_scale_condition T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (LieRepresentationData : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (coordinate_derivations : ℕ)
    (h_arg_12677 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (h_loc_23105 : ∀ m l, (LieRepresentationData m l).totalDegree ≤ coordinate_derivations)
    (h_loc_10868 : ∀ m d ζ, M.CanonicalAnticommutationRelations m d ζ ↔ BlockNormalFormConditions F (a m) ζ ∧ Bou_100 (LieRepresentationData m) d ζ)
    (hS : power_series_evaluation_condition S (fun m x => x.1 ∈ 𝔉 ∧ M.CanonicalAnticommutationRelations m (nat_matrix_cast (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (h_mem_2460 : specialization_criterion T S LieRepresentationData Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (exists_weighted_homogeneous_monic_relation : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (h_loc_542 : ∀ e, power_series_evaluation_condition S (fun m x => MvPolynomial.eval (nat_matrix_cast (g m x)) (Pm e m) = 0)) :
    ∃ (S' : UltrafilterSpecialization M.K 0) (DifferentialGeneratingSystem : EmbeddingParameters M), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
      D.SpecializationEmbeddingConditions DifferentialGeneratingSystem T S' g (AnalyticFieldExtensions_1.GL.Loc T S) Pm ∧
      (Q → DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ x x' : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖DifferentialGeneratingSystem.h m x - DifferentialGeneratingSystem.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', exists_bounded_automorphy_factor_1, hli, commuting_matrix_polynomial_relation, h_arg_12353, h_le_4696, hcomp, h_inj_63⟩ :=
    AnalyticFieldExtensions_1.GL.AbsoluteValueBasis.continuous_linear_approximation_holds M.K (AnalyticFieldExtensions_1.GL.Loc T S)
  have pol_110 : ∀ m, 1 ≤ T m := h_loc_10516.2
  have h_loc_10696 : Tendsto T IrreducibleChartCriterion atTop := h_loc_10516.1
  have hμ : ∀ i, μ i ∈ AnalyticFieldExtensions_1.GL.Loc T S := fun i => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_1416 : ∀ z, complex_linear_map_of_rational κ (complex_linear_map_of_rational μ z) + complex_linear_map_of_rational κ' (complex_linear_map_of_rational μ' z) = z := fun z =>
    funext fun j => coordinate_reconstruction_sum μ μ' κ κ' h_arg_12353 z j
  have hinj : ∀ u E u' E', complex_linear_map_of_rational κ u + complex_linear_map_of_rational κ' E = complex_linear_map_of_rational κ u' + complex_linear_map_of_rational κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @h_inj_63 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [rational_linear_map_apply] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have h_loc_16134 : ∀ u E, complex_linear_map_of_rational μ' (complex_linear_map_of_rational κ u + complex_linear_map_of_rational κ' E) = E := fun u E => (hinj _ _ _ _ (h_mem_1416 _)).2
  have twisted_real_part_cosine_bound : power_series_evaluation_condition S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    power_series_evaluation_condition_mono hS fun m x h j => (h_arg_12677 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, h_loc_7283, hinv, hQ⟩ := h_mem_2460 s' ℓ μ μ' κ κ' h_mem_1416 (by
    choose C hC using fun i => exists_eventual_local_bound pol_110 twisted_real_part_cosine_bound (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have adj_101 : 0 ≤ T m := by linarith [pol_110 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) adj_101)
  obtain ⟨S1, hs1, hb1, h_loc_21703⟩ := exists_compatible_specialization h_loc_10516 contains_special_linear_2 hMax (power_series_evaluation_condition_mono hS fun m x h j => (h_arg_12677 _ h.1 j).1)
  let cd : ConvexCoordinateChart M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (matrix_intertwines_complexification ζ), LieRepresentationData, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', h_subset_40, h_loc_13464, complex_coordinates, hx0, hcb⟩ := AnalyticFieldExtensions_1.GL.AbsoluteValueBasis.general_linear_finite_bound
    AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_polynomial_regularity_holds AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_extension_finset_condition (X M.K 0) T h_loc_10516 S1 cd.GeometricallyPrimeLinearPresentation
    (fun q => cd.normalized_coordinate_ratio (cd.variable_degree_and_coeff_le.symm q)) (by
      intro q η hη
      have h_le_209 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (pol_110 m) hη.le
      generalize cd.variable_degree_and_coeff_le.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have h_mem_894 : 0 < T m := by linarith [pol_110 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h_mem_894]
        exact ((div_le_one h_mem_894).2 hb).trans (h_le_209 m)
      · obtain ⟨C, hC⟩ := exists_eventual_local_bound pol_110 twisted_real_part_cosine_bound (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, h_loc_7283.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (complex_linear_map_of_rational μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (h_le_209 m))
    hb1
  have hsub : presentation_transform_compatible S' S := fun m => (h_subset_40 m).trans (hs1 m)
  have hS' := power_series_condition_restrict hS hsub
  have h_loc_14715 : ∀ {m : ℕ} {y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ}, y ∈ (cd.DifferentialGeneratingSystem x0).induced_specialization S' m ↔ ∃ x ∈ S' m, cd.exists_map_of_aeval_eq_zero_iff x0 m x = y :=
    fun {m y} => AnalyticFieldExtensions_1.AnalyticFamilies.AnalyticContinuation.mem_specialization_iff_1 (DifferentialGeneratingSystem := cd.DifferentialGeneratingSystem x0)
  have h_loc_22209 : ∀ {P : ℕ → X cd.GeometricallyPrimeLinearPresentation cd.ℓ → Prop}, power_series_evaluation_condition S' (fun m x => P m (cd.exists_map_of_aeval_eq_zero_iff x0 m x)) →
      power_series_evaluation_condition ((cd.DifferentialGeneratingSystem x0).induced_specialization S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := h_loc_14715.1 hy
    exact hm x hx
  have hbase : Base T ((cd.DifferentialGeneratingSystem x0).induced_specialization S') := by
    refine ⟨η', complex_coordinates, h_loc_22209 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [pol_110 m]) _)).2
      fun q => hm q x hx
  have h_mem_2127 : ∀ᶠ m in IrreducibleChartCriterion, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have estimate_of_bounded_index : ∀ G, specialization_growth_condition_2 T ((cd.DifferentialGeneratingSystem x0).induced_specialization S') (cd.evaluate_relation_family x0 G) := by
    rintro (e | k | l)
    · exact specialization_growth_polynomial analytic_polynomial_holds analytic_field_extension_property_3 analytic_extension_polynomial_condition_holds finite_parameter_condition_holds h_loc_10696 _ (cd.analytic_section_growth x0 h_loc_10696 _) (Pm e) δ
        (exists_weighted_homogeneous_monic_relation e)
    · refine specialization_growth_finset_sum_1 analytic_polynomial_holds analytic_extension_polynomial_condition_holds finite_parameter_condition_holds h_loc_10696 Finset.univ
        (fun i m y => a m k i * F i (matrix_intertwines_complexification (cd.zeta x0 m y)))
        fun i _ => specialization_growth_mul_const analytic_extension_polynomial_condition_holds h_loc_10696 (fun m => a m k i) ?_
      refine cd.analytic_family_specialization_2 x0 h_loc_10516 h_mem_1416 _ hbase 𝔉 (fun ζ h j => (h_arg_12677 ζ h j).1) h_mem_2127
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ AnalyticFieldExtensions_1.GL.Loc T S)
        (fun j hj => (h_le_4696 j).1 (not_not.1 hj)) (fun j hj => ⟨?_, h_loc_22209 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, h_loc_21703 j hj] with m h1 h2 using h2 _ (h_subset_40 m h1)
      · filter_upwards [h_loc_21703 j hj] with m hm x hx
        rw [cd.zeta_initial_term x0 h_mem_1416]
        exact hm x (h_subset_40 m hx)
    · exact cd.specialization_growth_relation x0 h_loc_10696 _ coordinate_derivations h_loc_23105 l
  have irreducibility_scalar : ∀ G, power_series_evaluation_condition S' (fun m x => cd.evaluate_relation_family x0 G m (cd.exists_map_of_aeval_eq_zero_iff x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 h_loc_542, hinv] with m h1 h2 h3 x hx
    have h4 := (h_loc_10868 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.analytic_section_coefficient x0 m _) _ = 0
      rw [cd.analytic_section_coefficient_initial x0 pol_110]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.zeta_initial_term x0 h_mem_1416]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.analytic_section_coefficient x0 m _) (cd.presentation_coordinate x0 m _)) (LieRepresentationData m l) = 0
      obtain ⟨E, e2⟩ := cd.initial_term_left_inverse x0 h_mem_1416 m x
      rw [cd.analytic_section_coefficient_initial x0 pol_110, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.GeometricallyPrimeLinearPresentation cd.ℓ}, (∀ i, (cd.DifferentialGeneratingSystem x0).f i m y = 0) →
      ∀ G, cd.evaluate_relation_family x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [ConvexCoordinateChart.DifferentialGeneratingSystem] using this
  refine ⟨S', cd.DifferentialGeneratingSystem x0, hsub, h_loc_13464, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.exists_map_of_aeval_eq_zero_iff x0 m x = cd.exists_map_of_aeval_eq_zero_iff x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.zeta_initial_term x0 h_mem_1416 m x, ← cd.zeta_initial_term x0 h_mem_1416 m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      analytic_generator_condition_1 := fun q => estimate_of_bounded_index _
      zero_locus_evaluation := fun q => h_loc_22209 (irreducibility_scalar _)
      exists_generator_eval_eq := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.evaluate_relation_family x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      embedding_eval_eq := fun m x _ => cd.analytic_section_coefficient_initial x0 pol_110 m x
      zeta_emb_eq_fst := fun m x _ => cd.zeta_initial_term x0 h_mem_1416 m x
      generator_injective := fun e e' h => Sum.inl_injective (cd.variable_degree_and_coeff_le.injective h)
      coordinate_eq_affine := fun m x e => rfl
      eventually_exists_chart := cd.vanishing_of_homogeneous_saturation x0 h_loc_10696
      coeff_derivative_recurrence := fun m x => cd.snd_eq_projection_zeta x0 h_loc_16134 m x
      chain_eq_of_comparable_steps := by
        show ℓ + Module.finrank ℚ (AnalyticFieldExtensions_1.GL.Loc T S) = M.K
        rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      rational_sum_not_mem_lattice := fun h_ne_zero_319 hκ hm => hκ (hcomp h_ne_zero_319 hm)
      length_lower_bound := hr
      eventually_constant_on := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := h_loc_14715.1 hy
        obtain ⟨x', -, rfl⟩ := h_loc_14715.1 hy'
        exact (cd.coefficient_linear_map_initial x0 m x).trans (cd.coefficient_linear_map_initial x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 frame_residual hy0
        obtain ⟨x, -, rfl⟩ := h_loc_14715.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.coefficient_linear_map_3 m y = cd.lie_residual_commutes x0 m := hh.trans (cd.coefficient_linear_map_initial x0 m x)
        refine (h_loc_10868 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show Bou_100 (LieRepresentationData m) (cd.analytic_section_coefficient x0 m y) (cd.zeta x0 m y)
        rw [cd.analytic_coordinate_decomposition x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      eq_of_coefficient_map_eq := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.eq_of_coefficient_map_eq x0 pol_110 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [pol_110 m]) _)

end

end SiegelGeometry.Count_1.OrthogonalTripotentDecomposition
