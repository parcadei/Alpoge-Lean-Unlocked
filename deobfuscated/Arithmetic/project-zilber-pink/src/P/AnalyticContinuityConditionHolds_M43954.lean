import Mathlib
import P.FinitelyGeneratedRelAlgClosedBase_M71941
import P.AnalyticMatrixGermRelation_M48577
import P.CardLeOfLocalFamilyGrowth_M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure SiegelCoordinateAlgebra {g : ℕ} {m : Type} [Fintype m] (U : siegel_uniformization_1 g m) (𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ))
    (X : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g) (G : invariant_forms_submodule g → upper_half_plane_relation g ℂ) : Prop where
  mul_vec_mem_target : ∀ p q, (fun v => X p v q) ∈ 𝓜
  matrix_entry_mem : ∀ i j, (fun v => G v i j) ∈ 𝓜
  fderiv_action_apply : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (act_on_analytic_coordinates γ) v (X p v) = X p (act_on_analytic_coordinates γ v)
  modular_action_equivariance : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (act_on_analytic_coordinates γ v) = ε • (integral_matrix_over_ring ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem analytic_uniformization_bound (analytic_criterion : analytic_coordinate_action_laws) (h_arg_14525 : analytic_independence_condition_11) {g : ℕ} {m : Type} [Fintype m] {U : siegel_uniformization_1 g m} {f : right_index_finset g → m}
    {𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ)} (hM : SiegelDifferentialAlgebra U f 𝓜) (W : invariant_forms_submodule g → WittCoordinateLift g) (ι : invariant_forms_submodule g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (h_loc_11455 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (act_on_analytic_coordinates γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (act_on_analytic_coordinates γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, SiegelCoordinateAlgebra U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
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
  refine ⟨X, fun v => fromCols (of fun i a => matrix_directional_derivative ℂ auxiliary_coefficient_polynomial v (X ⟨(a, a), le_rfl⟩ v) i a) (auxiliary_coefficient_polynomial v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd h_le_5710 => ?_⟩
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
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_le_5710 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_loc_295 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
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
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem analytic_polynomial_differentiation : analytic_differential_condition_92 := by
  intro analytic_criterion h_arg_14525 n0 g m _ U f 𝓜 hM W₀ ι n hn h_loc_19809 hι h_loc_11455
  obtain ⟨X, G, hF, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := analytic_uniformization_bound analytic_criterion h_arg_14525 hM W₀ ι n hn h_loc_19809 hι h_loc_11455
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
  have h_iff_42 : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun wed_100 => ⟨wed_100.1, mul_ne_zero wed_100.2.1 (h_loc_1758 v wed_100)⟩, fun wed_100 => ⟨wed_100.1, left_ne_zero_of_mul wed_100.2, fun h0 =>
      wed_100.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem h_loc_23822.det hN.det,
    fun γ hγ v wed_100 => by simp only [(hinv γ hγ v wed_100).1, (hinv γ hγ v wed_100).2.1],
    fun v1 hv1 hd h_le_5710 hch => ((h_iff_42 v1).1 ⟨hv1, fun h0 => ?_, (exists_ad_nilpotent_eigenvector_of_row_pairings v1 hv1 hd h_le_5710).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (exists_ad_nilpotent_eigenvector_of_row_pairings v1 hv1 hd h_le_5710).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v wed_100 => ?_, hF.flag, h_loc_22970,
    (h_iff_42 v1).2 ⟨hv1, hδ⟩, fun _ wed_100 => wed_100.1, hinj, analyticOnNhd_const,
    fun v wed_100 => ⟨one_ne_zero, wed_100.2.2⟩, fun k i j => (hB k i j).1, fun v wed_100 w => ?_,
    fun j => (hM.exists_polynomial_relation_of_etale j).mono fun _ wed_100 => wed_100.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext h_iff_42, hG,
    fun γ hγ => ⟨fun v wed_100 k => by
      simp only [(hinv γ hγ v wed_100.1).1, (hinv γ hγ v wed_100.1).2.1, (hinv γ hγ v wed_100.1).2.2], hF.modular_action_equivariance γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.modular_action_equivariance γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v wed_100⟩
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


theorem analytic_continuity_condition_holds_8 : differential_and_entire_terms_of_lift := by
  intro finite_index_condition_51 polynomial_compatibility_14 c1 analytic_map_continuity_4 analytic_continuity_13 f1 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine g m _ U P hP int_109
  set Z := MvPolynomial.zeroLocus ℂ P with h_arg_7554
  have h_mem_816 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have eva_108 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_mem_816
    exact hP.ne_top h_mem_816.symm
  obtain ⟨s, hind, halg⟩ := (finite_index_condition_51 _ m Z id).1 eva_108
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_inj_21 : analytic_coordinates_on Z fun z => z ∘ i := hind.exists_residue_linear_action e.injective
  have h_loc_1699 : ∀ j, has_polynomial_relation_on Z (fun z => z ∘ i) fun z => z j := fun j =>
    has_polynomial_relation_on.analytic_coordinates_of_reindex e.symm.injective (by simpa [i] using halg j)
  choose R hR hlo_118 using h_loc_1699
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => residue_weighted_subobject A (z ∘ i) (z j)) hc
    have h2 := hlo_118 j z hz
    simp only [residue_weighted_subobject, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_inj_21 heq
  rw [h_mem_816] at hdom
  have nonvanishing_on_closed_ball_of_frequently : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_arg_7554, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨wei_121, σ, hσ, exi_115⟩ := map_ring_bifiltration_exp_mul_exp g m _ U Q Z i nonvanishing_on_closed_ball_of_frequently int_109 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and exi_115.eventually_nhds)
  have h_loc_20222 : ∀ w ∈ ball wei_121 r, (w, σ w) ∈ local_trivialization_of_constant_fibers U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := wei_121) hr
  obtain ⟨Γ, hΓ, hcov⟩ := analytic_map_continuity_4 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (wei_121, σ wei_121) (h_loc_20222 _ h0)
  have hgr : ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball wei_121 r) := (convex_ball wei_121 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (wei_121, σ wei_121)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_loc_20222 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_mem_2487 : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_loc_20222 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121), ∀ j,
      AnalyticAt ℂ (fun q : conjugate_point_condition g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : conjugate_point_condition g (Fin s.card) Empty => q.2.1) (U.ana_103 _ (h_mem_2487 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (local_trivialization_of_constant_fibers U Q) (wei_121, σ wei_121),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_mem_2487 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact analytic_continuity_13 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨wei_121, σ, hσ.continuousAt, (hgr.and exi_115).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact analytic_continuity_13 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨wei_121, σ, hσ.continuousAt, (hgr.and exi_115).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    lie_bracket_matrix_intertwine g m U _ P i Q.h _ Γ hP h_inj_21 (fun j => ⟨R j, hR j, hlo_118 j⟩) hΓ hcov hconn.nonempty hS⟩


end is_admissible_matrix.holds_for_admissible_forms
