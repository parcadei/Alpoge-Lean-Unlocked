import P.FieldRangeLeOfRatiosGenerate_M80490

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex
open finite_scale_index.holds_after_finite_extension (exists_section_derivative_matrix)
variable {D : IsHypersurfacePresentation} {N m e e' : ℕ} {s : RationalBoxApproximation N} {ι κ : Type}

theorem complex_matrix_function_condition.aeval_preserves_congruence [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : complex_matrix_function_condition s m e A) (b : ∀ i, SubspaceDivisorData s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : SubspaceDivisorData s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .pol_100 _ l (c.trans (SubspaceDivisorData.signed_level_set_estimate _)) fun k => (a i k).mul (b k)
theorem complex_matrix_function_condition.annihilate_creation_prod_of_vanish {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : complex_matrix_function_condition s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → complex_coordinate_condition D.n ℂ}
include hn hc l
theorem analytic_adjoint_family (a : ∀ i, SubspaceDivisorData s m e (x · i)) : complex_matrix_function_condition s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (SubspaceDivisorData.pol_100 Finset.univ l (hn.trans (SubspaceDivisorData.signed_level_set_estimate _)) fun i => (a i).mul (complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem negated_matrix_parameter_bound (a : ∀ i, SubspaceDivisorData s m e (x · i)) : complex_matrix_function_condition s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ complex_matrix_function_condition s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → complex_coordinate_condition D.n ℂ, (∀ i, SubspaceDivisorData s m (e + 1) (x · i)) → complex_matrix_function_condition s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((complex_matrix_function_condition.tendsto_of_flat_valuation_transfer l).add (analytic_adjoint_family hn hc l a)).add (((analytic_adjoint_family hn hc l a).mul (analytic_adjoint_family hn hc l a) l hn).cont_diff_at_smul_fderiv_apply (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [IsHypersurfacePresentation.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).cont_diff_at_smul_fderiv_apply (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem inverse_form_analytic_matrix_bound : complex_matrix_function_condition s m 3 (fun _ => scaled_mul_mem_filtration D.L ℂ) ∧ complex_matrix_function_condition s m (s.b + 6) fun _ => (scaled_mul_mem_filtration D.L ℂ)⁻¹ := by
  have a : complex_matrix_function_condition s m 3 fun _ => scaled_mul_mem_filtration D.L ℂ := fun i j => (SubspaceDivisorData.pol_100 Finset.univ l (hn.trans (SubspaceDivisorData.signed_level_set_estimate _)) fun r =>
    (complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := (D.L.c i).map Int.cast) l (hc i)).mul (complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [scaled_mul_mem_filtration, trace, Matrix.mul_apply]
  refine ⟨a, (((a.exists_spanning_families_of_power_bound l hn).cont_diff_at_smul_fderiv_apply (c := (scaled_mul_mem_filtration D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (scaled_mul_mem_filtration D.L ℂ).det = ((scaled_mul_mem_filtration D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := killing_det_ne_zero (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem analytic_matrix_bound_of_composition {σ τ : (Fin N → ℂ) → FiniteEvaluationScheme D (Fin N)} (a : complex_matrix_function_condition s m e σ) (b : complex_matrix_function_condition s m e τ) :
    complex_matrix_function_condition s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ complex_matrix_function_condition s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : complex_matrix_function_condition s m (2 * e + 4) fun v => exists_bounded_conjugate_cocharacter (σ v) (τ v) := fun i p =>
    ((analytic_adjoint_family hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).aeval_preserves_congruence (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.exists_independent_test_columns b).mono le_rfl (by omega)).exists_independent_test_columns u, (((b.cont_diff_at_smul_fderiv_apply (by norm_num)).exists_independent_test_columns (a.cont_diff_at_smul_fderiv_apply (by norm_num))).mono le_rfl (by omega)).exists_independent_test_columns
    fun i p => u i p.swap⟩
end

theorem structure_coordinate_bound (K : analytic_matrix_data.ScaledLaurentMonomialData D) {s : RationalBoxApproximation K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : transform_compatible D.n ℂ} (h_le_3457 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, SubspaceDivisorData s 3 0 (· p)) (ht : ∀ b, SubspaceDivisorData s 3 2 (t b))
    (hd : SubspaceDivisorData s 3 (4 * s.b) fun v => (exists_section_derivative_matrix t v).det⁻¹) : complex_matrix_function_condition s 2 3 (exists_section_derivative_matrix t) ∧ complex_matrix_function_condition s 0 (300 * s.b) (local_section_compatible K t ε) ∧ complex_matrix_function_condition s 0 (300 * s.b) (stacked_differential_coordinate_matrix K t ε Ψ) ∧
      (∀ r, complex_matrix_function_condition s 0 (300 * s.b) fun v => characteristic_locus K t ε Ψ v r) ∧ complex_matrix_function_condition s 0 (300 * s.b) fun v => (local_section_compatible K t ε v)ᵀ * scaled_mul_mem_filtration D.L ℂ * local_section_compatible K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have analytic_at_of_local_condition : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := inverse_form_analytic_matrix_bound hn hc l
  have p : complex_matrix_function_condition s 1 (2 * s.b) fun _ => f670928 K := (k'.mul (complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := K.B) l fun i j => (hA i j).2
  have E := complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := ε) l fun i j => (he i j).1
  have j : complex_matrix_function_condition s 2 3 (exists_section_derivative_matrix t) := fun b q => (ht b).aev_100 q
  have derivation_coordinate_eq_sum := j.mono one_le_two le_rfl
  have j' : complex_matrix_function_condition s 1 (6 * s.b) fun v => (exists_section_derivative_matrix t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (derivation_coordinate_eq_sum.exists_spanning_families_of_power_bound l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, SubspaceDivisorData s 1 (7 * s.b) fun v => ((2 : ℂ) • commuting_span_involution_bound K t v) q := fun q => (((SubspaceDivisorData.pol_100 Finset.univ l (hN.trans (SubspaceDivisorData.signed_level_set_estimate _))
    fun i => j.aev_100 j' l n' i i q).cont_diff_at_smul_fderiv_apply (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, commuting_span_involution_bound, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := negated_matrix_parameter_bound hn hc l (x := exists_unique_adic_variable_lift K t) (p.aeval_preserves_congruence c l hN)
  obtain ⟨h3, h4⟩ := negated_matrix_parameter_bound hn hc l (x := fun v => K.B *ᵥ v) (B.aeval_preserves_congruence (fun q => (co q).mono l le_rfl) l hN)
  have g : complex_matrix_function_condition s 1 (37 * s.b) (exists_uniform_exponent_for_matrix_coefficients K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : complex_matrix_function_condition s 1 (37 * s.b) (complex_differential_matrix K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := analytic_matrix_bound_of_composition hn hc l (e := 44 * s.b) ((g.mul (p.mul derivation_coordinate_eq_sum.trdeg_of_independent_coordinate_polynomials l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : complex_matrix_function_condition s 1 (2 * (44 * s.b) + 4) (local_section_compatible K t ε) := r.exists_independent_test_columns (E.mono le_rfl (by omega))
  have G' : complex_matrix_function_condition s 0 (164 * s.b) (stacked_differential_coordinate_matrix K t ε Ψ) := fun i => i.rec (((r'.trdeg_of_independent_coordinate_polynomials.mul k l hn).mul ((g.mul (complex_matrix_function_condition.annihilate_creation_prod_of_vanish (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.aev_100 (j'.mono zero_le_one le_rfl) analytic_at_of_local_condition n' q)
    analytic_at_of_local_condition hn).mono le_rfl (by omega), ((G.trdeg_of_independent_coordinate_polynomials.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
