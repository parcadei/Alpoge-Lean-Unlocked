import P.EvalFrobeniusScaling_M04418
import P.AlgebraicNumbersCountable_M46860
import P.NormKroneckerEqMul_M77653

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialExpressionBound
open Matrix MvPolynomial Filter Topology finite_scale_index.H
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {𝒰 : Ultrafilter ℕ} {y : ℕ → complex_coordinate_condition D.n ℝ} {c₁ : Fin (C.r 3)}

theorem exists_nonvanishing_frame_point (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : ultrafilter_limit_condition Alg_100 𝒰 (fun m => exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (eq_one_iff_eventually_eq_one h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.exists_bounded_eliminant_of_invariant_family _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (dependent_finset_prod_1 h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have transfer_definable_iff_from_distinguished_model := dq _ _ D.X (C.θ 3) Alg_100 algebraic_numbers_countable_3 fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (Ari_100.zeta_mem_algebraic_numbers C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (transfer_definable_iff_from_distinguished_model k P hP v)
      rintro Q ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
      refine (h Q definable_formula_exists_arrays).2 (.of_forall fun m => ?_)
      show eval (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) Q = 0
      rw [Ari_100.div_eq_of_sub_lt_inv_sq, Ari_100.ev_algebra_map_mul bracket_quadratic_form_le, eva_104 _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [Ari_100.div_eq_of_sub_lt_inv_sq, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem exists_intertwining_equiv {M a : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : complex_coordinate_condition D.n ℝ) (i : Fin (C.r 3)) :
    weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x (.inr (0, c₁, i)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x i := by
  show exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (exists_positive_trace_ratio (𝒜 0) *ᵥ x) i = _
  rw [exists_preimage_of_mem_degree_zero, L.trace_ratio_one, one_mulVec]

theorem lift (lim : is_admissible_matrix.paired_orbit_test_and_nontriviality) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : complex_coordinate_condition D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : ultrafilter_limit_condition Alg_100 𝒰 (fun m => exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ}
    (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (lv : Sig_100 M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → complex_coordinate_condition D.n ℝ,
      ultrafilter_limit_condition Alg_100 𝒰 (fun m => weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m)) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (x m) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m) ∧ SiegelGeometry.HomogeneousEliminationData (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := norm_kronecker_eq_mul D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ Alg_100 𝒰 _ algebraic_numbers_countable_3).2 _ h).2 _ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) fun j =>
    algebraic_adjoin_embedding_bound (fun t ht => (le_sup_right : _ ≤ Alg_100 ⊔ _) (Subfield.subset_closure ht)) (exists_square_decomposition_of_quartic c₁ j p1)
  have h2 : ultrafilter_limit_condition Alg_100 𝒰 z (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) := ultrafilter_limit_precomp hz .inr
  obtain ⟨q, bracket_quadratic_form_le, -⟩ := lv.2.1
  obtain ⟨T, T1, adjoint_translation_formula⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans bracket_quadratic_form_le)).1.model.exists_bounded_eliminant_of_invariant_family p hp
  have e1 := (dependent_finset_prod_1 h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 adjoint_translation_formula i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (adjoint_chart_relation hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ p i)
  have spe_100 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ Alg_100 𝒰 _ algebraic_numbers_countable_3).2 _ h2).1, e1] with m evr_100 blm_100
    exact l1 _ (mem_algebraic_locus_iff_1.2 fun Q e => (eval_frobenius_scaling _ Q).symm.trans (evr_100 _ (is_admissible_matrix.scalar_extension_property.spec_stalk_over_iff.2 ⟨Q, rfl⟩) ((eval_frobenius_scaling _ Q).trans e))) ⟨T, T1, blm_100⟩
  obtain ⟨x, hx⟩ := spe_100.choice
  refine ⟨x, ultrafilter_limit_congr_1 h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m evr_100 blm_100 def_100
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ (x m) i).symm.trans ((congrFun evr_100.2.2 _).trans (blm_100 i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero def_100 def_100 ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨evr_100.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' def_100, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end finite_scale_index.Z.PolynomialExpressionBound
