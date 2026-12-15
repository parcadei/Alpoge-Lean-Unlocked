import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : siegel_uniformization_1 g m} {f : right_index_finset g → m} {𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ)}

theorem SiegelDifferentialAlgebra.field (h : SiegelDifferentialAlgebra U f 𝓜) {X : invariant_forms_submodule g → invariant_forms_submodule g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : invariant_forms_submodule g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact sum_mem_function_space _ fun q => 𝓜.mul_mem (hX q) (h.aev_100 φ hφ _)

theorem analytic_matrix_germ_relation (analytic_criterion : analytic_coordinate_action_laws) {k l n : Type} [Fintype k] {F : invariant_forms_submodule g → Matrix k n ℂ} {F' : invariant_forms_submodule g → Matrix l n ℂ}
    (hF : matrix_analytic_on ℂ F U.Ω) (hF' : matrix_analytic_on ℂ F' U.Ω) {γ : GermExpressionBound g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (act_on_analytic_coordinates γ v) = A * F v) {v : invariant_forms_submodule g} (wed_100 : v ∈ U.Ω) (z : invariant_forms_submodule g) :
    matrix_directional_derivative ℂ F' (act_on_analytic_coordinates γ v) (fderiv ℂ (act_on_analytic_coordinates γ) v z) = A * matrix_directional_derivative ℂ F v z := by
  rw [← directional_derivative_comp_1 (fun i j => (hF' i j _ (U.der_100 γ hγ v wed_100).1).differentiableAt)
    ((analytic_criterion g v).2 γ (U.valuation_compatibility_holds_2 γ hγ v wed_100)).1.differentiableAt,
    directional_derivative_congr_2 (Filter.mem_of_superset (U.isOpen.mem_nhds wed_100) h), matrix_directional_derivative_const_mul _ fun i j => hF i j v wed_100]

theorem polynomial_family_independence : analytic_rank_condition_1 := by
  intro _ _ analytic_criterion h_arg_14525 g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd h_le_5710 h_loc_11455
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : invariant_forms_submodule g → WittCoordinateLift g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : is_analytic_matrix 𝓜 W' := (is_analytic_matrix.exists_spanning_families_of_power_bound hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (is_analytic_matrix.det hW) n))
  have h_loc_295 : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : WittCoordinateLift g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : invariant_forms_submodule g → invariant_forms_submodule g →ₗ[ℂ] invariant_forms_submodule g := fun v =>
    coordinates_to_invariant_forms ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ invariant_form_coordinates_1
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    sym_of_symmetric (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, symmetrization_symmetric, transpose_transpose, Matrix.mul_assoc])
  let X : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.trdeg_of_independent_coordinate_polynomials.mul (is_analytic_matrix.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : is_analytic_matrix 𝓜 (sym (g := g)) := fun i j => by
    simp only [sym_apply_2]
    exact (hM.co _).1
  let auxiliary_coefficient_polynomial : invariant_forms_submodule g → Matrix (coordinate_linear_map_2 g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have h_loc_19122 : is_analytic_matrix 𝓜 auxiliary_coefficient_polynomial := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (act_on_analytic_coordinates γ) v (X p v) = X p (act_on_analytic_coordinates γ v) := by
    intro γ hγ v wed_100 p
    obtain ⟨ε, hε, hl⟩ := h_loc_11455 γ hγ
    obtain ⟨h1, h2⟩ := hl v wed_100
    have hj := U.valuation_compatibility_holds_2 γ hγ v wed_100
    set j := den γ.1 (sym v) with h_loc_2026
    have h3 : W' (act_on_analytic_coordinates γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (act_on_analytic_coordinates γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (act_on_analytic_coordinates γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (act_on_analytic_coordinates γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := h_arg_14525 g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact sym_injective_1 (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_le_5710 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_loc_295 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => matrix_directional_derivative ℂ auxiliary_coefficient_polynomial v (X ⟨(a, a), le_rfl⟩ v) i a) (auxiliary_coefficient_polynomial v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (h_loc_19122 i a), h_loc_19122 i a]
  · obtain ⟨ε, hε, hl⟩ := h_loc_11455 γ hγ
    have h1 : ∀ v ∈ U.Ω, auxiliary_coefficient_polynomial (act_on_analytic_coordinates γ v) = (ε • integral_matrix_over_ring ℂ γ) * auxiliary_coefficient_polynomial v := fun v wed_100 => by
      have h2 : ∀ y, auxiliary_coefficient_polynomial y = fromRows (sym y) (1 : WittCoordinateLift g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v wed_100).1, Matrix.smul_mul, ← Matrix.mul_assoc (integral_matrix_over_ring ℂ γ),
        ((analytic_criterion g v).2 γ (U.valuation_compatibility_holds_2 γ hγ v wed_100)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : matrix_analytic_on ℂ auxiliary_coefficient_polynomial U.Ω := fun i j => hM.ana_103 _ (h_loc_19122 i j)
    refine ⟨ε, hε, fun v wed_100 => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v wed_100]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v wed_100, analytic_matrix_germ_relation analytic_criterion han han hγ _ h1 wed_100]
    rfl
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (right_index_finset g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact sym_injective_1 (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => matrix_directional_derivative ℂ auxiliary_coefficient_polynomial v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (auxiliary_coefficient_polynomial v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => matrix_directional_derivative ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show matrix_directional_derivative ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [matrix_directional_derivative_mul (f := sym) (analytic_at_sym_entry analyticAt_id) (fun i j => hM.ana_103 _ (hW i j) v1 hv1)]
        have h1 := directional_derivative_sym_1 (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show matrix_directional_derivative ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, sym_single_diagonal, Matrix.mul_assoc,
          h_loc_295, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem has_polynomial_relation_on.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : has_polynomial_relation_on D a φ) (hD : D' ⊆ D) :
    has_polynomial_relation_on D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem analytic_polynomial_independence : analytic_basis_condition_1 := by
  intro _ analytic_criterion n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
  let x : invariant_forms_submodule g → right_index_finset g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v wed_100 z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.ana_103 _ (hM.co p).2 v wed_100 :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : invariant_forms_submodule g → Matrix (right_index_finset g) (right_index_finset g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : invariant_forms_submodule g → upper_half_plane_relation g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : right_index_finset g → invariant_forms_submodule g → upper_half_plane_relation g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * matrix_directional_derivative ℂ G v (X p v)
  have hG : is_analytic_matrix 𝓜 G := hF.matrix_entry_mem
  have h_loc_23822 : is_analytic_matrix 𝓜 Ξ := fun p k => hM.field (hF.mul_vec_mem_target p) (hM.co k).2
  have hN : is_analytic_matrix 𝓜 N := (hG.trdeg_of_independent_coordinate_polynomials.mul (is_analytic_matrix.const _)).mul hG
  have hY : ∀ p, is_analytic_matrix 𝓜 (Y p) := fun p =>
    (hG.trdeg_of_independent_coordinate_polynomials.mul (is_analytic_matrix.const _)).mul fun i j => hM.field (hF.mul_vec_mem_target p) (hG i j)
  have han : matrix_analytic_on ℂ G U.Ω := fun i j => hM.ana_103 _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (act_on_analytic_coordinates γ v) = Ξ v ∧ N (act_on_analytic_coordinates γ v) = N v ∧ ∀ p, Y p (act_on_analytic_coordinates γ v) = Y p v := by
    intro γ hγ v wed_100
    obtain ⟨ε, hε, hl⟩ := hF.modular_action_equivariance γ hγ
    have h1 : ∀ A B : upper_half_plane_relation g ℂ, (ε • (integral_matrix_over_ring ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (integral_matrix_over_ring ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← integral_matrix_preserves_symplectic_form_1 ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v wed_100, h1], fun p => ?_⟩
    · ext p k
      have hk : matrix_analytic_on ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.ana_103 _ (hM.co k).2
      have := analytic_matrix_germ_relation analytic_criterion hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.der_100 γ hγ y hy).2]) wed_100 (X p v)
      rw [Matrix.one_mul, hF.fderiv_action_apply γ hγ v wed_100] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.fderiv_action_apply γ hγ v wed_100, analytic_matrix_germ_relation analytic_criterion han han hγ (ε • integral_matrix_over_ring ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) wed_100, hl v wed_100, Matrix.smul_mul (a := ε) (integral_matrix_over_ring ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : right_index_finset g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v wed_100 t => by
    funext k
    rw [hx v wed_100]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (invariant_forms_submodule g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have h_loc_22970 : IsOpen W := isOpen_iff_mem_nhds.2 fun v wed_100 =>
    Filter.Eventually.and (U.isOpen.mem_nhds wed_100.1)
      (((hM.ana_103 _ h_loc_23822.det v wed_100.1).continuousAt.eventually_ne wed_100.2.1).and
        ((hM.ana_103 _ hG.det v wed_100.1).continuousAt.eventually_ne wed_100.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v wed_100 y => by
    rw [hL v wed_100.1, vecMul_vecMul, nonsing_inv_mul _ wed_100.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v wed_100 =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v wed_100 y⟩
  have h_loc_1758 : ∀ v ∈ W, (N v).det ≠ 0 := fun v wed_100 => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero wed_100.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) wed_100.2.2
  obtain ⟨-, mem_adjoint_orbit_approximation_1, h_loc_16034, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (invariant_forms_submodule g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ has_polynomial_relation_on W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (h_loc_16034 _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (h_loc_16034 _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show has_polynomial_relation_on W x fun _ => c
        simpa using mem_adjoint_orbit_approximation_1 (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : invariant_forms_submodule g → Matrix n n ℂ}, is_analytic_matrix 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (act_on_analytic_coordinates γ v) = F v) → is_analytic_matrix 𝓐 F := fun h h' i j =>
    ⟨(hM.ana_103 _ (h i j)).mono fun _ wed_100 => wed_100.1,
      (hM.alg _ (h i j) fun γ hγ v wed_100 => by simp only [h' γ hγ v wed_100]).mono fun _ wed_100 => wed_100.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v wed_100 => (h.1 v wed_100).inv (h0 v wed_100), hiv φ h.2 h0⟩
  have h_loc_21514 := hA h_loc_23822 fun γ hγ v wed_100 => (hinv γ hγ v wed_100).1
  have theta_conjugation_inverse_matrix := hA hN fun γ hγ v wed_100 => (hinv γ hγ v wed_100).2.1
  have hB : ∀ k, is_analytic_matrix 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact sum_mem_function_space _ fun p => ((theta_conjugation_inverse_matrix.exi_104 (hI _ theta_conjugation_inverse_matrix.det h_loc_1758)).mul
      (hA (hY p) fun γ hγ v wed_100 => (hinv γ hγ v wed_100).2.2 p)).smul
        (h_loc_21514.exi_104 (hI _ h_loc_21514.det fun v wed_100 => wed_100.2.1) k p) i j
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v wed_100 => ?_, hF.flag, h_loc_22970,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ wed_100 => wed_100.1, hinj, analyticOnNhd_const,
    fun v wed_100 => ⟨one_ne_zero, wed_100.2.2⟩, fun k i j => (hB k i j).1, fun v wed_100 w => ?_,
    fun j => (hM.exists_polynomial_relation_of_etale j).mono fun _ wed_100 => wed_100.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.modular_action_equivariance γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v wed_100⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (h_loc_1758 v wed_100).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = matrix_directional_derivative ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v wed_100 (hsur v wed_100 (fderiv ℂ x v w)), directional_derivative_sum_smul]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v wed_100.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]

end SiegelGeometry.holds_for_admissible_forms
