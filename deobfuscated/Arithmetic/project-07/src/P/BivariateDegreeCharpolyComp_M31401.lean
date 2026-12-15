module
public import P.DedekindIntegralityCondition_M09629
public import P.SmulMemIntegralDifferentialSpan_M10604
public import P.FiniteDimensionalOfAlgebraicSubextensi_M48789
public import P.ExistsBoundedPrimitiveElement_M89703
public import P.FgAdjoinAndIsTranscendenceBasis_M53655

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField Module w_arith.tower_pairing_criterion.intermediate_field_polynomial_condition_54

private theorem bivariate_degree_charpoly_comp {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    bivariate_degree_bound_1 (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine bivariate_degree_det _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine bivariate_degree_bound_1.fg_adjoin_and_is_transcendence_basis ?_ ((bivariate_degree_bound_const _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((bivariate_degree_bound_const c).mul bivariate_degree_outer_variable).mono         hc
  · simpa using bivariate_degree_bound_zero (R := R) b

private theorem plane_parametrization_degree_bound (hS : valuation_absolute_value_comparison_1) (hF : reduced_period_basis_and_differential_laws) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : IsCurveFunctionField k K) (hg : prime_matrix_condition_of_siegel_geometry k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : plane_parametrization_condition k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], IntegralProjectiveFamily G t y ∧ DegreeLe_1 G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, eval2_smul_of_is_homogeneous⟩ := hS k K hK t ht
  obtain ⟨-, hlo_136, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.sta_100 = g := by rw [← hg, hgen eval2_smul_of_is_homogeneous]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ degree_le_card_standard_monomials 𝓑 l
  have hj : ∀ a : 𝓑.sta_100, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hlo_136 y hy)
  set Δ := adjoin_polynomial 𝓑 with h_loc_24320
  set M := polynomial_matrix 𝓑 (coeff_auxiliary_monomial 𝓑 c) with h_arg_5284
  set G₀ := M.charpoly.comp (C Δ * X) with h_arg_2184
  have hΔ : Δ ≠ 0 := adjoin_element_ne_zero 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, denominator_mul_sum_eq_basis_expansion, basis_expansion_mul_basis]
  have hχ := charpoly_eval_zero_of_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.pow_zero_eq] using congrFun h 0) hz
  have scaled_root_bound : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_arg_2184, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_loc_15898 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_arg_2184, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_ne_zero_34 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_loc_15898
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_ne_zero_34 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [scaled_root_bound] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_loc_15898]
    omega
  · rw [natDegree_primPart, h_loc_15898, hm]
  · rw [natDegree_primPart, h_loc_15898]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have co_mul_vec_eq_map_of_real_mul_vec : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at co_mul_vec_eq_map_of_real_mul_vec
        exact (mul_eq_zero.1 co_mul_vec_eq_map_of_real_mul_vec.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [co_mul_vec_eq_map_of_real_mul_vec, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      multiplication_matrix_entry_degree_le 𝓑 hd _ (nat_degree_auxiliary_coeff_le 𝓑 hd hj c) a b
    have h_le_6787 : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (basis_denominator_degree_le 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := bivariate_degree_charpoly_comp M Δ hM h_le_6787 i
    rwa [Fintype.card_fin] at hG

private theorem plane_parametrization_sum_mul_pow {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, plane_parametrization_condition k t (σ a)) :
    plane_parametrization_condition k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold plane_parametrization_condition
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have aeval_smul_of_homogeneous_2 : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [aeval_smul_of_homogeneous_2]
  exact Submodule.smul_mem _ _ (h a)

private theorem degree_le_mono {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : DegreeLe_1 G n)
    (hn : n ≤ n') : DegreeLe_1 G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem genus_mul_sq_le_bound {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ genus_bound_1 g := by
  unfold genus_bound_1
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem degree_expression_le_genus_bound {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ genus_bound_1 g := by
  unfold genus_bound_1
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem function_field_genus_bound : relative_degree_bound_condition := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr h_le_1234 σ hσ h_loc_23419
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := w_arith.tower_pairing_criterion.genus_bound_1 hS hF k K hC 𝓑.t s ht hs hsr h_le_1234
  have htop := w_arith.tower_pairing_criterion.curve_field_generation_holds hS hF k K hC 𝓑.t s ht hs hsr h_le_1234 σ hσ h_loc_23419
  obtain ⟨e, he, hy⟩ := w_arith.tower_pairing_criterion.exists_bounded_primitive_element_2 k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, h_loc_19712, hlo_121⟩ := plane_parametrization_degree_bound hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (plane_parametrization_sum_mul_pow σ e h_loc_23419) hy
  exact ⟨e, G, he.trans (genus_mul_sq_le_bound hm), hG,
    degree_le_mono h_loc_19712 (degree_expression_le_genus_bound hm), hlo_121⟩

end Corollaries_1.Curves_1
