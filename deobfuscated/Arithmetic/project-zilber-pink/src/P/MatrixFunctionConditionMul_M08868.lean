import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def complex_matrix_function_condition_1 {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, analytic_on_domain D fun w => M w i j

private theorem analytic_on_domain_add_1 (h0 : is_compatible_lie_extension) {φ ψ : (d → ℂ) → ℂ} (hφ : analytic_on_domain D φ) (hψ : analytic_on_domain D ψ) :
    analytic_on_domain D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem analytic_on_domain_mul (h0 : is_compatible_lie_extension) {φ ψ : (d → ℂ) → ℂ} (hφ : analytic_on_domain D φ) (hψ : analytic_on_domain D ψ) :
    analytic_on_domain D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem analytic_on_const (h0 : is_compatible_lie_extension) (z : ℂ) : analytic_on_domain D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem analytic_on_domain_sum (h0 : is_compatible_lie_extension) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, analytic_on_domain D (f k)) : analytic_on_domain D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact analytic_on_domain_add_1 h0 (hf k) ih

private theorem det_adjugate_eq_eval {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem matrix_function_condition_mul (h0 : is_compatible_lie_extension) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : complex_matrix_function_condition_1 D A) (hB : complex_matrix_function_condition_1 D B) :
    complex_matrix_function_condition_1 D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact analytic_on_domain_sum h0 _ fun k => analytic_on_domain_mul h0 (hA i k) (hB k j)

private theorem matrix_function_sub (h0 : is_compatible_lie_extension) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : complex_matrix_function_condition_1 D A) (hB : complex_matrix_function_condition_1 D B) : complex_matrix_function_condition_1 D fun w => A w - B w := by
  intro i j
  have h := analytic_on_domain_add_1 h0 (hA i j) (analytic_on_domain_mul h0 (analytic_on_const h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem matrix_function_sum_smul (h0 : is_compatible_lie_extension) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, analytic_on_domain D (φ k)) (hB : ∀ k, complex_matrix_function_condition_1 D (B k)) :
    complex_matrix_function_condition_1 D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact analytic_on_domain_sum h0 _ fun k => analytic_on_domain_mul h0 (hφ k) (hB k i j)

private theorem matrix_function_inv (h0 : is_compatible_lie_extension) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : complex_matrix_function_condition_1 D A) (dif_105 : ∀ w ∈ D, (A w).det ≠ 0) :
    complex_matrix_function_condition_1 D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, analytic_on_domain D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : analytic_on_domain D fun w => (A w).det := by
    simp only [fun w => (det_adjugate_eq_eval (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : analytic_on_domain D fun w => (A w).adjugate i j := by
    simp only [fun w => (det_adjugate_eq_eval (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd dif_105
  have h := analytic_on_domain_mul h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section AnalyticLocalSection
variable {g : TranslatedThresholdFamily} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : siegel_uniformization_1 g m} {v1 : invariant_forms_submodule g}
  {C : LocalSiegelChart U v1} {α : ℂ → invariant_forms_submodule g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem analytic_and_det_ne_zero :
    matrix_analytic_on ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v wed_100 => ?_, fun v wed_100 => ?_⟩
  · have h := ((C.analytic_on_nhd v wed_100).inv (C.ne v wed_100).1).mul (C.analytic_domain i j v (C.sub wed_100))
    exact h
  · simp [LocalSiegelChart.G, (C.ne v wed_100).1, (C.ne v wed_100).2]

private theorem analytic_section_matrix_det_ne_zero (X : AnalyticLocalSection C α ρ a) :
    matrix_analytic_on ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => analytic_and_det_ne_zero.2 _ (X.eventually_forall_mem_valuation_ring w hw).1⟩
  exact (analytic_and_det_ne_zero.1 i j _ (X.eventually_forall_mem_valuation_ring w hw).1).comp (X.effective_nullstellensatz_int w hw)

private theorem pullback_matrix_derivative (X : AnalyticLocalSection C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    matrix_directional_derivative ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have h_ne_zero_245 := (X.eventually_forall_mem_valuation_ring w hw).1
  have hchain : matrix_directional_derivative ℂ (fun y => C.G (X.s y)) w v = matrix_directional_derivative ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (analytic_and_det_ne_zero.1 i j _ h_ne_zero_245).differentiableAt
    have hs := (X.effective_nullstellensatz_int w hw).differentiableAt
    simp only [matrix_directional_derivative, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ h_ne_zero_245 _

private theorem coordinate_derivative_chain_rule (X : AnalyticLocalSection C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : right_index_finset g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have h_ne_zero_245 := (X.eventually_forall_mem_valuation_ring w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.ana_103 _ (C.sub h_ne_zero_245)) (C.f k)).differentiableAt
  have hs := (X.effective_nullstellensatz_int w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw) fun y hy => (X.eventually_forall_mem_valuation_ring y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem section_matrix_deriv_commutator (h1 : dedekind_valuation_condition_1) (h2 : matrix_inv_and_det_derivative_formulas) [DecidableEq d1] [DecidableEq d2] (X : AnalyticLocalSection C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    exists_integral_adjoint_separator X.c i w = matrix_directional_derivative ℂ X.exists_congruent_lift_of_small_coordinates w (Pi.single i 1) * (X.exists_congruent_lift_of_small_coordinates w)⁻¹ - X.exists_congruent_lift_of_small_coordinates w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.exists_congruent_lift_of_small_coordinates w)⁻¹ := by
  obtain ⟨hK, h_ne_zero_118⟩ := analytic_section_matrix_det_ne_zero X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (h_ne_zero_118 w hw)
  have h_loc_1694 : matrix_analytic_on ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 h_ne_zero_118
  have height_bound_prod := ((h1 ℂ _ X.D).1 _ _ _ X.exists_congruent_lift_of_small_coordinates _ X.cyclic_subspace_estimate h_loc_1694).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (h_ne_zero_118 w hw)).1
  have hlo_120 : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold exists_integral_adjoint_separator AnalyticLocalSection.c
  rw [height_bound_prod, hinv, pullback_matrix_derivative X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hlo_120, Matrix.one_mul, sub_eq_add_neg]

private theorem analytic_section_coordinates (X : AnalyticLocalSection C α ρ a) :
    (∀ j, analytic_on_domain X.D fun w => X.ξ w j) ∧ complex_matrix_function_condition_1 X.D X.exists_congruent_lift_of_small_coordinates := by
  have eva_108 : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), eva_108 _, fun w hw => (X.exists_polynomial_relations_of_integral w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), eva_108 _, fun w hw => (X.exists_polynomial_relations_of_integral w hw).2 (.inr (p, q))⟩⟩

private theorem matrix_function_comp_section (h_loc_13632 : polynomial_relation_on_analytic_image) (h2b : analytic_coordinates_of_polynomial_relation) (X : AnalyticLocalSection C α ρ a) (k : right_index_finset g) :
    complex_matrix_function_condition_1 X.D fun w => C.B k (X.s w) := by
  intro i j
  have h_analytic_50 : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v wed_100 =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.ana_103 v (C.sub wed_100)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.eventually_forall_mem_valuation_ring w hw).1
  have h_ne_zero_192 : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.analytic_at_orbit_coordinates.ne
    exact ⟨_, _, X.analytic_at_orbit_coordinates.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨wei_121, hw0, rfl⟩, hlo_118⟩, hRT⟩ := h_loc_13632 (right_index_finset g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen h_analytic_50 C.exists_chart_for_parameter_fiber
    (C.analytic_matrix_family k i j).continuousOn (C.entry_polynomial_condition k i j) hT h_ne_zero_192
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventually_forall_mem_valuation_ring w hw).2.2 p
  have h_loc_24600 := (analytic_section_coordinates X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (right_index_finset g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.analytic_at_orbit_coordinates.is_open_1 X.analytic_at_orbit_coordinates.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.analytic_xi (C.f p), h_loc_24600 (C.f p)⟩) ⟨wei_121, hw0, ?_⟩ ?_
  · rw [← hx wei_121 hw0]
    exact hlo_118
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show residue_weighted_subobject R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end AnalyticLocalSection

theorem analytic_local_condition_holds : analytic_local_condition := by
  intro h1 h2 h0 h_loc_13632 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, h_ne_zero_118⟩ := analytic_section_matrix_det_ne_zero X
  have h_ne_zero_251 : ∀ w ∈ X.D, (X.exists_congruent_lift_of_small_coordinates w).det ≠ 0 := fun w hw => (X.eventually_forall_mem_valuation_ring w hw).2.1
  have h_loc_1694 : matrix_analytic_on ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 h_ne_zero_118
  obtain ⟨h_loc_24600, h_arg_3805⟩ := analytic_section_coordinates X
  have hopen : IsOpen X.D := X.analytic_at_orbit_coordinates.is_open_1
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.exists_congruent_lift_of_small_coordinates _ X.cyclic_subspace_estimate h_loc_1694).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [AnalyticLocalSection.c, h_ne_zero_251 w hw, h_ne_zero_118 w hw]
  · intro u hu
    have hmem := X.analytic_at_orbit_coordinates.maps hu
    have dif_105 := h_ne_zero_118 _ hmem
    rw [X.derivation_bound_of_polynomial_system u hu] at dif_105
    simp only [AnalyticLocalSection.c, (X.val u hu).2.2, X.derivation_bound_of_polynomial_system u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dif_105)
  · intro i p q
    have h_loc_17125 : complex_matrix_function_condition_1 X.D fun w => matrix_directional_derivative ℂ X.exists_congruent_lift_of_small_coordinates w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.exists_congruent_lift_of_small_coordinates w p q) _ hopen (X.cyclic_subspace_estimate p q) (h_arg_3805 p q)
    have h_mem_1699 : ∀ k, analytic_on_domain X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.analytic_xi _)
        (h_loc_24600 _)
    have key := matrix_function_sub h0 (matrix_function_condition_mul h0 h_loc_17125 (matrix_function_inv h0 h_arg_3805 h_ne_zero_251))
      (matrix_function_condition_mul h0 (matrix_function_condition_mul h0 h_arg_3805
        (matrix_function_sum_smul h0 h_mem_1699 fun k => matrix_function_comp_section h_loc_13632 h2b X k))
        (matrix_function_inv h0 h_arg_3805 h_ne_zero_251))
    obtain ⟨P, hP, h_loc_22298⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := section_matrix_deriv_commutator h1 h2 X w hw i
    simp only [coordinate_derivative_chain_rule X w hw] at h
    show residue_weighted_subobject P (id w) (exists_integral_adjoint_separator X.c i w p q) = 0
    rw [h]
    exact h_loc_22298 w hw
  · intro w hw i hi
    rw [section_matrix_deriv_commutator h1 h2 X w hw i, hi]
    simp

end finite_scale_index.holds_after_finite_extension
