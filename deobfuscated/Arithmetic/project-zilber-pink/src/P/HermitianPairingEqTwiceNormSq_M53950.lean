import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F

namespace bounded_embedding_agreement

noncomputable section

open Filter Topology
open scoped ContDiff

theorem analytic_at_argument {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold HomogeneousEliminationData.arg HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent eval_product_coeff_relation
  have h_loc_18213 : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (h_loc_18213 i)

theorem differentiable_at_argument {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (analytic_at_argument π m y).differentiableAt

def hermitian_pairing_eq_twice_norm_sq {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem fderiv_argument {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.exists_fixed_tripotent_of_idempotent m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.exists_fixed_tripotent_of_idempotent m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have coefficient_linear_map_3 : ∀ u : ℂ, π.exists_fixed_tripotent_of_idempotent m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, eval_product_coeff_relation, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall coefficient_linear_map_3)
    simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, eval_product_coeff_relation]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem directional_derivative_argument {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = hermitian_pairing_eq_twice_norm_sq π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (differentiable_at_argument π m y)
  have h_loc_17868 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_loc_17868 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (fderiv_argument π m y v) (by simp)
  exact h1.unique h2

theorem pairing_horizontal_eq_derivative {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    hermitian_pairing_eq_twice_norm_sq π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold hermitian_pairing_eq_twice_norm_sq
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem analytic_at_directional_pairing {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (hermitian_pairing_eq_twice_norm_sq π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem eventually_argument_mem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (hB : Base T S) (hA : SmallRangeSequence T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    power_series_evaluation_condition S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, h_arg_3574⟩ := hB
  have pol_110 : Tendsto (fun m => T m ^ (-η)) IrreducibleChartCriterion (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have polynomial_relation_iff : Tendsto (fun m => T m ^ (-(1 : ℝ))) IrreducibleChartCriterion (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [h_arg_3574, hA 1, π.tendsto_lambda_at_top (Metric.ball_mem_nhds 0 hε), pol_110 (Iio_mem_nhds hε),
    polynomial_relation_iff (Iio_mem_nhds hε)] with m hm1 par_101 thr_100 h_le_1907 h_loc_9908 x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using thr_100
  have h4 : T m ^ (-η) < ε := h_le_1907
  have h5 : T m ^ (-(1 : ℝ)) < ε := h_loc_9908
  apply hball
  rw [mem_ball_zero_iff]
  simp only [HomogeneousEliminationData.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((par_101 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem derivative_of_local_projection {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h_linIndep_45 : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (exists_zero_free_specialization_1 j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (period_pairing_sequence N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (period_pairing_sequence N k)) with wed_100
  have h_loc_17868 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_loc_17868 (by simp)
  have hlo_102 : ∀ u : ℂ, exists_zero_free_specialization_1 j (A (w + u • v).2.2) = exists_zero_free_specialization_1 j (A w.2.2) := by
    intro u
    funext i
    simp only [exists_zero_free_specialization_1, wed_100, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, period_pairing_sequence, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using h_loc_17868.continuousAt.tendsto
  have exi_115 : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually h_linIndep_45] with u hu
    rw [hu, hlo_102 u, h_linIndep_45.self_of_nhds]
    simp [wed_100]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq exi_115
  exact h1.unique h2

theorem projected_family_derivative {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (h_linIndep_45 : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (exists_zero_free_specialization_1 (j : ℕ) (A w'.2.2)))) :
    elimination_value π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (period_pairing_sequence N j)) := by
  have h_loc_576 : ∀ j k : Fin s, fderiv ℂ (homogeneous_component_function π P m j) x (linear_equiv_coordinate A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (period_pairing_sequence N k)) := by
    intro j k
    rw [show homogeneous_component_function π P m j = fun y => P j (π.arg m y) from rfl, directional_derivative_argument π m (P j) x _ (hd j)]
    exact pairing_horizontal_eq_derivative π (P j) _ _
  unfold elimination_value
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, h_loc_576]
  · intro j k hkj
    simp only [Matrix.of_apply, h_loc_576]
    exact derivative_of_local_projection A j k (by simpa using hkj) (P j) _ (h_linIndep_45 j) (hd j)

def analytic_coordinate_map {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (analytic_index_type N s ℓ → ℂ) where
  toFun := transformed_coordinates A s
  map_add' z z' := by funext i; cases i <;> simp [transformed_coordinates]
  map_smul' c z := by funext i; cases i <;> simp [transformed_coordinates]

theorem coordinate_map_eq_transformed_coordinates {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    analytic_coordinate_map A s z = transformed_coordinates A s z := rfl

theorem transformed_coordinates_sub {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    transformed_coordinates A s (z - z') = transformed_coordinates A s z - transformed_coordinates A s z' :=
  map_sub (analytic_coordinate_map A s) z z'

theorem transformed_coordinates_basis {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : analytic_index_type N s ℓ) :
    transformed_coordinates A s (analytic_index_vector A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [transformed_coordinates, analytic_index_vector, Sum.elim_inl, LinearEquiv.apply_symm_apply, period_pairing_sequence, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [transformed_coordinates, analytic_index_vector]
  | inr l =>
    cases i' with
    | inl k' => simp [transformed_coordinates, analytic_index_vector]
    | inr l' => simp [transformed_coordinates, analytic_index_vector, period_pairing_sequence, Pi.single_apply, Fin.ext_iff]

theorem exists_sum_variables_mul {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : transformed_coordinates A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • linear_equiv_coordinate (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [transformed_coordinates, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, linear_equiv_coordinate, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, period_pairing_sequence, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, linear_equiv_coordinate, Prod.snd_sum]

theorem augmented_matrix_determinant {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (wed_100 : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [wed_100, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have h_loc_3537 : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, h_loc_3537]

theorem elimination_at_common_zero {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (int_109 : ∀ j, P j (π.arg m x) = 0)
    (blo_104 : elimination_value π A P m x ≠ 0) :
    ∃ Ψ : (analytic_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ integral_matrix_candidates π P m ∧ transformed_coordinates A s (Ψ y) = transformed_coordinates A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : analytic_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * elimination_value π A P m (Ψ y) =
            analytic_functional_value π A P h m i (Ψ y) := by
  classical
  have h_loc_19477 : ∀ j, AnalyticAt ℂ (homogeneous_component_function π P m j) x := fun j => (hP j).comp (analytic_at_argument π m x)
  let bounded_constant : X N ℓ →L[ℂ] (analytic_index_type N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (analytic_coordinate_map A s)
  have h_mem_1359 : ∀ z, bounded_constant z = transformed_coordinates A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ) := fun z => (fun j => homogeneous_component_function π P m j z, bounded_constant z)
  have h_loc_13165 : ∀ z, F z = (fun j => homogeneous_component_function π P m j z, transformed_coordinates A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi h_loc_19477).prod (bounded_constant.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (homogeneous_component_function π P m j) x).prod bounded_constant
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (h_loc_19477 j).differentiableAt.hasFDerivAt).prodMk bounded_constant.hasFDerivAt
  have h_le_3085 : ∀ v : X N ℓ, transformed_coordinates A s v = 0 → (∀ j, fderiv ℂ (homogeneous_component_function π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := exists_sum_variables_mul hs A v hb
    have h_cont_63 : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (homogeneous_component_function π P m j) x (linear_equiv_coordinate A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero blo_104 h_cont_63
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v wed_100
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at wed_100
    exact h_le_3085 v wed_100.2 fun j => congrFun wed_100.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have h_monic_44 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (analytic_index_type N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse h_monic_44 hn
  have h_le_2568 : AnalyticAt ℂ G (F x) := (hFc.to_localInverse h_monic_44 hn).analyticAt
  have h_ne_zero_1114 : G (F x) = x := hFc.localInverse_apply_image h_monic_44 hn
  have h_mem_2016 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' h_monic_44 hn).eventually_right_inverse
  let Ψ : (analytic_index_type N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have h_ne_zero_818 : F x = ((0 : Fin s → ℂ), transformed_coordinates A s x) := by
    rw [h_loc_13165]
    congr 1
    funext j
    exact int_109 j
  have h_loc_11649 : Tendsto (fun y : analytic_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : analytic_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have h_analytic_54 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : analytic_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq h_le_2568 hc (by simp)
  have h_loc_9102 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : analytic_index_type N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact h_ne_zero_1114
  have h_loc_3876 : ∀ᶠ y in 𝓝 (0 : analytic_index_type N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), transformed_coordinates A s x + y) := by
    filter_upwards [h_loc_11649.eventually h_mem_2016] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, h_ne_zero_818]
    simp
  have h_mem_281 : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (homogeneous_component_function π P m j) z :=
    eventually_all.2 fun j => (h_loc_19477 j).eventually_analyticAt
  have h_loc_22902 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := h_analytic_54.continuousAt.tendsto
    rwa [h_loc_9102] at this
  have has_deriv_at_radial_eval : ∀ᶠ y in 𝓝 (0 : analytic_index_type N s ℓ → ℂ), ∀ v, transformed_coordinates A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (homogeneous_component_function π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [h_loc_3876.eventually_nhds, h_analytic_54.eventually_analyticAt, h_loc_22902.eventually h_mem_281]
      with y hy hya definable_irreducible_chart_criterion v
    have h_loc_14963 := hya.differentiableAt
    constructor
    · have h1 : (fun y' => bounded_constant (Ψ y')) =ᶠ[𝓝 y] fun y' => transformed_coordinates A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [h_loc_13165] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => bounded_constant (Ψ y')) (bounded_constant.comp (fderiv ℂ Ψ y)) y :=
        bounded_constant.hasFDerivAt.comp y h_loc_14963.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [h_mem_1359] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => homogeneous_component_function π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [h_loc_13165] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => homogeneous_component_function π P m j (Ψ y'))
          ((fderiv ℂ (homogeneous_component_function π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (definable_irreducible_chart_criterion j).differentiableAt.hasFDerivAt.comp y h_loc_14963.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, h_analytic_54, h_loc_9102, ?_, ?_, ?_⟩
  · intro v v' h_loc_23247
    have h1 := (has_deriv_at_radial_eval.self_of_nhds v).1
    have h2 := (has_deriv_at_radial_eval.self_of_nhds v').1
    rw [← h1, ← h2, h_loc_23247]
  · filter_upwards [h_loc_3876] with y hy
    rw [h_loc_13165] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [has_deriv_at_radial_eval, h_analytic_54.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := exists_sum_variables_mul hs A (fderiv ℂ Ψ y (Pi.single i 1) - analytic_index_vector A s i)
      (by rw [transformed_coordinates_sub, hb, transformed_coordinates_basis, sub_self])
    rw [hL]
    exact (augmented_matrix_determinant h (fun j => (fderiv ℂ (homogeneous_component_function π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => linear_equiv_coordinate A k) (analytic_index_vector A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end bounded_embedding_agreement

open Filter Topology

theorem analytic_coordinate_extension : analytic_polynomial_vanishing_2 := by
  intro N ℓ s T hT S π A P hB h_loc_15221
  obtain ⟨hs, h_loc_5708, hP⟩ := h_loc_15221
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (exists_zero_free_specialization_1 (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have h_mem_1067 := bounded_embedding_agreement.eventually_argument_mem T hT S π hB h_loc_5708 hU
  have integral_base_eq : power_series_evaluation_condition S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (period_pairing_sequence N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [h_mem_1067, integral_base_eq] with m hm1 par_101 x hx
  have hlo_168 := hm1 x hx
  have blo_104 : elimination_value π A P m x ≠ 0 := by
    rw [bounded_embedding_agreement.projected_family_derivative π A P m x (fun j => (hlo_168 j).1.differentiableAt) (fun j => (hlo_168 j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (par_101 x hx j).2
  exact ⟨blo_104, bounded_embedding_agreement.elimination_at_common_zero π A P hs m x (fun j => (hlo_168 j).1) (fun j => (par_101 x hx j).1) blo_104⟩

namespace bounded_embedding_agreement

noncomputable section

def extend_elimination_data {ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0)) :
    HomogeneousEliminationData ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  map_c_four_cube_ne_c_six_sq := π.map_c_four_cube_ne_c_six_sq
  tendsto_lambda_at_top := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.tendsto_lambda_at_top q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def analytic_coordinate_transform {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : analytic_index_type N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (analytic_index_vector A s i) fun k => linear_equiv_coordinate A k

def elimination_coordinate {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : analytic_index_type N s ℓ) (family_projection_1 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + family_projection_1 b) fun j =>
      hermitian_pairing_eq_twice_norm_sq π (P j) (analytic_coordinate_transform A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem analytic_at_det_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (wei_121 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) wei_121) :
    AnalyticAt ℂ (fun w => (M w).det) wei_121 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem analytic_at_elimination_matrix {N ℓ s : ℕ} (π : HomogeneousEliminationData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : analytic_index_type N s ℓ) (family_projection_1 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (elimination_coordinate π A P i family_projection_1) 0 := by
  classical
  have h_loc_10773 : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold elimination_coordinate
  refine analytic_at_det_1 _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (analytic_at_directional_pairing π (P j) (analytic_coordinate_transform A i b) (hP j)) h_loc_10773 rfl

theorem exists_limit_of_parameter {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ family_projection_1, Tendsto ρ IrreducibleChartCriterion (𝓝 family_projection_1) := by
  obtain ⟨family_projection_1, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨family_projection_1, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end bounded_embedding_agreement

theorem finite_index_extension : analytic_polynomial_elimination := by
  intro N ℓ s T hT S π A P hB h_loc_15221 h i
  classical
  obtain ⟨hs, h_loc_5708, hP⟩ := h_loc_15221
  obtain ⟨γ, h_ne_zero_669, ρ, hρ, h_loc_21028⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (bounded_embedding_agreement.analytic_coordinate_transform A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (bounded_embedding_agreement.analytic_coordinate_transform A i b)
    have eva_108 : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), eva_108,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (eva_108 m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨family_projection_1, h_loc_15463⟩ := bounded_embedding_agreement.exists_limit_of_parameter ρ h_loc_21028
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - family_projection_1 (finSuccEquiv s q)
  have hμ : Tendsto μ IrreducibleChartCriterion (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 h_loc_15463 (finSuccEquiv s q)).sub_const (family_projection_1 (finSuccEquiv s q))
    simpa using this
  let h_loc_9111 := bounded_embedding_agreement.extend_elimination_data π (s + 1) μ hμ
  refine ⟨h_loc_9111, bounded_embedding_agreement.elimination_coordinate π A P i family_projection_1, h_loc_5708,
    bounded_embedding_agreement.analytic_at_elimination_matrix π A P i family_projection_1 (fun j => (hP j).1), γ, h_ne_zero_669, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [bounded_embedding_agreement.eventually_argument_mem T hT S π hB h_loc_5708 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (bounded_embedding_agreement.analytic_at_argument π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let h_loc_15937 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => bounded_embedding_agreement.hermitian_pairing_eq_twice_norm_sq π (P j) (bounded_embedding_agreement.analytic_coordinate_transform A i b) (π.arg m y)
  have hΦ : bounded_embedding_agreement.elimination_coordinate π A P i family_projection_1 (h_loc_9111.arg m y) = h_loc_15937.det := by
    rw [show h_loc_9111.arg m y = (Fin.append (π.lam m) (μ m), π.exists_fixed_tripotent_of_idempotent m y.2, y.1) from rfl]
    unfold bounded_embedding_agreement.elimination_coordinate
    congr 1
    ext a b
    cases a with
    | none => simp [h_loc_15937, μ]
    | some j => simp [h_loc_15937, HomogeneousEliminationData.arg]
  have hD : analytic_functional_value π A P (h m) m i y = (h_loc_15937.updateRow none (γ m • h_loc_15937 none)).det := by
    unfold analytic_functional_value
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, h_loc_15937]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, h_loc_15937]
      exact bounded_embedding_agreement.directional_derivative_argument π m (P j) y (bounded_embedding_agreement.analytic_coordinate_transform A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end AnalyticFieldExtensions_1.F
