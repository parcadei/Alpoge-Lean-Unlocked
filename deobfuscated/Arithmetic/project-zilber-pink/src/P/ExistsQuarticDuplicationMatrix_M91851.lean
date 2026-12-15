import Mathlib
import P.ExistsUniformNormImaginaryBounds_M35304
import P.BinaryPolynomialOfTensorLattice_M00771
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_modular_transform (h_arg_2010 : analytic_derivative_bound_4) {w z : ℂ} (hw : w ∈ matrix_point_compatibility) (hz : z ∈ matrix_point_compatibility) (h : complex_differential_factor z = complex_differential_factor w) :
    ∃ g : SL(2, ℤ), z = exists_polynomial_mobius_transform g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : modular_function τ = modular_function τ' := by
    rw [← complex_restrict_upper_half_plane, ← complex_restrict_upper_half_plane]
    exact h.symm
  obtain ⟨g, hg⟩ := h_arg_2010 τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← mobius_transform_eq_smul] at h2
  exact h2

theorem exists_quartic_duplication_matrix (h_arg_2010 : analytic_derivative_bound_4) {n : ℕ} (V : FixedPairDecomposition n) (i : Fin n) (hi : i ∈ V.S) (A B : Pol_101)
    (h_loc_9999 : polynomial_witness_bound A B) :
    ∃ (M : ℕ+) (h_arg_3475 : ℝ), 0 ≤ h_arg_3475 ∧ ∀ mixed_anticommutator_eq_scaled_delta : ℝ, h_arg_3475 ≤ mixed_anticommutator_eq_scaled_delta →
      ∀ (embed_doubled_index : ℕ) (h_inj_147 : ℂ → ℂ), DifferentiableOn ℂ h_inj_147 (ball 0 1) →
        (∃ has_normalized_inverse_data : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_inj_147 q‖ ≤ has_normalized_inverse_data) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_inj_147 q).im) →
      ∃ transpose_pair_matrix_mul_self : Finset (FinitePadicDifferentialData n),
        (∀ β ∈ transpose_pair_matrix_mul_self, β.e i = embed_doubled_index ∧ β.φ i = h_inj_147 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ matrix_point_compatibility) → complex_coordinate_transform_1 z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          fif_100 B (eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) ^ (M : ℕ)) ≠ 0 →
          complex_differential_factor (z i) = fif_100 A (eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) ^ (M : ℕ)) /
            fif_100 B (eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) ^ (M : ℕ)) →
          ∃ β ∈ transpose_pair_matrix_mul_self, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = exists_polynomial_mobius_transform g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ matrix_point_compatibility ∧ complex_differential_factor w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation (V.c k)
    exact ⟨τ, τ.im_pos, by rw [complex_restrict_upper_half_plane, hτ]⟩
  choose w hwH h_loc_4901 using hw
  set F : Fin n → Polynomial Pol_101 := fun k => induced_element_map (V.complex_polynomial_family_eq i k) A B with h_loc_13165
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => induced_map_ne_zero h_loc_9999 (V.integral_polynomial_identity_1 i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset Pol_101), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (aeval_pi_1 (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = fif_100 y s / fif_100 (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := polynomial_composition_property_1 (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose component_mul_projection_apply ad_commutes_with_local_operators hP using h2
  set bilinear_operation_bound : Fin n → Pol_101 := fun k => exists_integral_tuple_nonvanishing (component_mul_projection_apply k) (F k).leadingCoeff with h_arg_6848
  have h_loc_1268 : ∀ k ∈ V.S, bilinear_operation_bound k ≠ 0 := fun k hk =>
    integral_specialization_ne_zero _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : Pol_101), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : Pol_101),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ pol_105 : ℝ, ∀ u : ℂ, pol_105 ≤ u.im →
        fif_100 y (eval_product_coeff_relation u ^ ((f * m : ℕ+) : ℕ)) / fif_100 (bilinear_operation_bound k) (eval_product_coeff_relation u ^ ((f * m : ℕ+) : ℕ)) =
          complex_differential_factor ((e' : ℂ) * u + fif_100 φ (eval_product_coeff_relation u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := analytic_differential_estimate_4 y (bilinear_operation_bound k) (h_loc_1268 k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL h_le_4646 using h3
  have h4 : ∀ k (y : Pol_101) (m : ℕ+), ∃ (e' : ℕ) (φ : Pol_101) (pol_105 : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, pol_105 ≤ u.im →
        fif_100 y (eval_product_coeff_relation u ^ ((fL k y * m : ℕ+) : ℕ)) / fif_100 (bilinear_operation_bound k) (eval_product_coeff_relation u ^ ((fL k y * m : ℕ+) : ℕ)) =
          complex_differential_factor ((e' : ℂ) * u + fif_100 φ (eval_product_coeff_relation u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, pol_105, h2⟩ := h_le_4646 k y hk m
      exact ⟨e', φ, pol_105, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL h_loc_21634 h_arg_12786 hL using h4
  obtain ⟨FiniteEvaluationScheme, h_arg_9228⟩ : ∃ FiniteEvaluationScheme : ℕ, FiniteEvaluationScheme = (∏ k ∈ V.S, (component_mul_projection_apply k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (ad_commutes_with_local_operators k).toFinset, ((component_mul_projection_apply k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have h_loc_12930 : 0 < FiniteEvaluationScheme := by
    rw [h_arg_9228]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have h_mem_1509 : ∀ k ∈ V.S, (component_mul_projection_apply k : ℕ) ∣ FiniteEvaluationScheme := fun k hk => by
    rw [h_arg_9228]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (component_mul_projection_apply k : ℕ)) hk) _
  have h_mem_880 : ∀ k ∈ V.S, ∀ y ∈ (ad_commutes_with_local_operators k).toFinset, (component_mul_projection_apply k : ℕ) * (fL k y : ℕ) ∣ FiniteEvaluationScheme :=
    fun k hk y hy => by
      rw [h_arg_9228]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (component_mul_projection_apply k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (ad_commutes_with_local_operators k).toFinset, (component_mul_projection_apply k : ℕ) * (fL k y : ℕ)) hk)) _
  set scaled_product_le : Fin n → ℕ := fun k => FiniteEvaluationScheme / (component_mul_projection_apply k : ℕ) with h_arg_6913
  have hdk : ∀ k ∈ V.S, scaled_product_le k * (component_mul_projection_apply k : ℕ) = FiniteEvaluationScheme := fun k hk => Nat.div_mul_cancel (h_mem_1509 k hk)
  have h_ne_zero_27 : ∀ k ∈ V.S, scaled_product_le k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → Pol_101 → ℕ+ := fun k y => Nat.toPNat' (FiniteEvaluationScheme / ((component_mul_projection_apply k : ℕ) * (fL k y : ℕ)))
    with h_arg_11732
  have h_loc_2456 : ∀ k ∈ V.S, ∀ y ∈ (ad_commutes_with_local_operators k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = scaled_product_le k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := h_mem_880 k hk y hy
    have he : 0 < (component_mul_projection_apply k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : FiniteEvaluationScheme / ((component_mul_projection_apply k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : scaled_product_le k = (fL k y : ℕ) * c := by
      simp only [h_arg_6913]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [h_arg_11732, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have h_loc_24243 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (aeval_pi_1 (F k) ((q ^ scaled_product_le k) ^ (component_mul_projection_apply k : ℕ))).IsRoot x →
        ∃ y ∈ ad_commutes_with_local_operators k, x = fif_100 y (q ^ scaled_product_le k) / fif_100 (F k).leadingCoeff ((q ^ scaled_product_le k) ^ (component_mul_projection_apply k : ℕ))) ∧
      (∀ x y : ℂ, fif_100 B (q ^ FiniteEvaluationScheme) ≠ 0 → x = fif_100 A (q ^ FiniteEvaluationScheme) / fif_100 B (q ^ FiniteEvaluationScheme) →
        evalEval x y (V.complex_polynomial_family_eq i k) = 0 → (aeval_pi_1 (F k) (q ^ FiniteEvaluationScheme)).IsRoot y) ∧
      fif_100 (bilinear_operation_bound k) (q ^ scaled_product_le k) = fif_100 (F k).leadingCoeff ((q ^ scaled_product_le k) ^ (component_mul_projection_apply k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((ComplexAnalyticFunctions.tendsto_pow_punctured_zero_1 (scaled_product_le k) (h_ne_zero_27 k hk)).eventually (hP k hk)).and
      (((ComplexAnalyticFunctions.tendsto_complex_pow_zero FiniteEvaluationScheme h_loc_12930.ne').eventually (is_root_induced_map_of_eval_zero (V.complex_polynomial_family_eq i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((ComplexAnalyticFunctions.tendsto_complex_pow_zero (scaled_product_le k) (h_ne_zero_27 k hk)).eventually
      (ComplexAnalyticFunctions.eventually_eq_comp_pow (component_mul_projection_apply k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_loc_24243)
  obtain ⟨h_arg_6584, h_arg_1525, h_le_7430⟩ := product_relation_small_at_infinity hε
  have h5 : ∀ k (y : Pol_101), ∃ h_mem_2325 : ℝ, k ∈ V.S → ∀ mixed_anticommutator_eq_scaled_delta : ℝ, h_mem_2325 ≤ mixed_anticommutator_eq_scaled_delta →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 (h_loc_21634 k y (mult k y)) ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)) (ball 0 1) ∧
      (∃ has_normalized_inverse_data : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 (h_loc_21634 k y (mult k y)) ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)‖ ≤ has_normalized_inverse_data) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 (h_loc_21634 k y (mult k y)) ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨h_mem_2325, h_le_4947⟩ := exponential_scaling_identity (h_loc_21634 k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨h_mem_2325, fun _ => h_le_4947⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose distinguished_element h_exists_169 using h5
  set signed_indices : Finset Pol_101 := V.S.biUnion (fun k => (ad_commutes_with_local_operators k).toFinset) with h_arg_6181
  obtain ⟨rank_bound, h_le_854⟩ := exists_upper_bound_finset (V.S ×ˢ signed_indices)
    (fun p => max (distinguished_element p.1 p.2) (h_arg_12786 p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨FiniteEvaluationScheme, h_loc_12930⟩, max (max h_arg_6584 0) rank_bound, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro mixed_anticommutator_eq_scaled_delta hy1 embed_doubled_index h_inj_147 h_arg_9257 h_arg_14339 h_arg_14024
  have h_le_587 : h_arg_6584 ≤ mixed_anticommutator_eq_scaled_delta := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have h_le_4377 : 0 ≤ mixed_anticommutator_eq_scaled_delta := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have h_loc_7251 : ∀ k ∈ V.S, ∀ y ∈ (ad_commutes_with_local_operators k).toFinset, distinguished_element k y ≤ mixed_anticommutator_eq_scaled_delta ∧ h_arg_12786 k y (mult k y) ≤ mixed_anticommutator_eq_scaled_delta := by
    intro k hk y hy
    have h := h_le_854 (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set h_loc_7310 : ℝ := Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) with h_arg_2579
  set T : Fin n → Finset Pol_101 := fun k => if k ∈ V.S ∧ k ≠ i then (ad_commutes_with_local_operators k).toFinset else {0}
    with h_arg_14208
  set h_loc_2624 : (Fin n → Pol_101) → Fin n → ℕ := fun σ k =>
    if k = i then embed_doubled_index else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with h_arg_2160
  set h_loc_2324 : (Fin n → Pol_101) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then h_inj_147 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * mixed_anticommutator_eq_scaled_delta) + fif_100 (h_loc_21634 k (σ k) (mult k (σ k))) ((h_loc_7310 : ℂ) * q)) else fun _ => w k
    with h_arg_11407
  have h_mem_1585 : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (h_loc_2324 σ k) (ball 0 1) ∧
      (∃ has_normalized_inverse_data : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_loc_2324 σ k q‖ ≤ has_normalized_inverse_data) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_loc_2324 σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [h_arg_11407, if_pos hki]
      exact ⟨h_arg_9257, h_arg_14339, h_arg_14024⟩
    · by_cases hk : k ∈ V.S
      · have h_loc_13929 : σ k ∈ (ad_commutes_with_local_operators k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [h_arg_14208, if_pos (And.intro hk hki)] using this
        simp only [h_arg_11407, if_neg hki, if_pos hk]
        exact h_exists_169 k (σ k) hk mixed_anticommutator_eq_scaled_delta (h_loc_7251 k hk (σ k) h_loc_13929).1
      · simp only [h_arg_11407, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → Pol_101) → σ ∈ Fintype.piFinset T → FinitePadicDifferentialData n := fun σ hσ =>
    finite_differential_data (h_loc_2624 σ) (h_loc_2324 σ) (fun k => (h_mem_1585 σ hσ k).1)
      (exists_uniform_norm_imaginary_bounds _ (fun k => (h_mem_1585 σ hσ k).2.1) (fun k => (h_mem_1585 σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, finite_differential_data, h_arg_2160], by simp [mk, finite_differential_data, h_arg_11407], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, finite_differential_data, h_arg_2160, hki, hk], w k, fun q => by
      simp [mk, finite_differential_data, h_arg_11407, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) with h_arg_11127
    have tan_101 : q0 ≠ 0 := product_coefficient_factor_ne_zero _
    have h_lt_843 : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact h_le_7430 _ (by simp; linarith)
    have hE := hball h_lt_843 (Set.mem_compl_singleton_iff.mpr tan_101)
    change fif_100 B (q0 ^ FiniteEvaluationScheme) ≠ 0 at hB
    change complex_differential_factor (z i) = fif_100 A (q0 ^ FiniteEvaluationScheme) / fif_100 B (q0 ^ FiniteEvaluationScheme) at hA
    have hex : ∀ k, ∃ y : Pol_101, k ∈ V.S → k ≠ i → y ∈ ad_commutes_with_local_operators k ∧
        complex_differential_factor (z k) = fif_100 y (q0 ^ scaled_product_le k) / fif_100 (F k).leadingCoeff ((q0 ^ scaled_product_le k) ^ (component_mul_projection_apply k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have scaled_root_bound := (hE k hk).2.1 (complex_differential_factor (z i)) (complex_differential_factor (z k)) hB hA (V.integral_polynomial_compatibility i hi k hk (complex_coordinate_transform_1 z) hV)
        rw [← hdk k hk, pow_mul] at scaled_root_bound
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (complex_differential_factor (z k)) scaled_root_bound
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose h_loc_2974 h_le_6533 using hex
    set σ : Fin n → Pol_101 := fun k => if k ∈ V.S ∧ k ≠ i then h_loc_2974 k else 0 with h_arg_14565
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [h_arg_14565, h_arg_14208, if_pos h]
        exact Multiset.mem_toFinset.mpr (h_le_6533 k h.1 h.2).1
      · simp [h_arg_14565, h_arg_14208, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have h_mem_2279 : (mk σ hσ).β u k ∈ matrix_point_compatibility := beta_mem_compatible_points _ hu k
    apply exists_modular_transform h_arg_2010 h_mem_2279 (hz k)
    by_cases hk : k ∈ V.S
    · have h_loc_13929 : σ k = h_loc_2974 k := by simp [h_arg_14565, hk, hki]
      obtain ⟨hy, hx⟩ := h_le_6533 k hk hki
      have definable_irreducible_chart_criterion : h_loc_2974 k ∈ (ad_commutes_with_local_operators k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (h_loc_2974 k) (mult k (h_loc_2974 k)) hk).2 (u + Complex.I * mixed_anticommutator_eq_scaled_delta) (by
        have := (h_loc_7251 k hk (h_loc_2974 k)   definable_irreducible_chart_criterion).2
        simp
        linarith)
      rw [h_loc_2456 k hk (h_loc_2974 k) definable_irreducible_chart_criterion, ← h_arg_11127, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, finite_differential_data, FinitePadicDifferentialData.β,    h_arg_2160, h_arg_11407, if_neg hki, if_pos hk, h_loc_13929]
      rw [← eval_imaginary_shift, ← h_arg_11127]
      ring
    · rw [show complex_differential_factor (z k) = V.c k from V.const k hk (complex_coordinate_transform_1 z) hV, ← h_loc_4901 k]
      congr 1
      simp [mk, finite_differential_data, FinitePadicDifferentialData.β, h_arg_2160, h_arg_11407, hki, hk]

end

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
