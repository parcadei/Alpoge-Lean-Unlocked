import P.FgAdjoinAndIsTranscendenceBasis_M22105
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def conjugate_endomorphism (D : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem spectral_projector_idempotent (D : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    conjugate_endomorphism D * conjugate_endomorphism D = conjugate_endomorphism D ∧ D * conjugate_endomorphism D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : conjugate_endomorphism D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [conjugate_endomorphism, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [conjugate_endomorphism]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem fourth_order_operator_formula (D : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) (y : HomogeneousDerivationPolynomial g ℝ) :
    conjugate_endomorphism D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [conjugate_endomorphism, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem continuous_domain_scale {y : upper_half_plane_relation g ℝ → HomogeneousDerivationPolynomial g ℝ} (h : Continuous y) : Continuous fun a => DomainScaleBound a a (y a) := by
  have h1 : Continuous fun a : upper_half_plane_relation g ℝ => is_term_add a := (matrix_to_derivation_polynomial ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem continuous_domain_projector (y : HomogeneousDerivationPolynomial g ℝ) : Continuous fun a : upper_half_plane_relation g ℝ => conjugate_endomorphism (DomainScaleBound a a) y := by
  simp only [fourth_order_operator_formula]
  have h2 := continuous_domain_scale (continuous_domain_scale (continuous_const (y := y)))
  exact ((continuous_domain_scale (continuous_domain_scale h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem stable_span_projection_bound {n : ℕ} (x : Fin n → HomogeneousDerivationPolynomial g ℝ) (π : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), has_normalized_inverse_data μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, has_normalized_inverse_data ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def tensor_coordinate_equiv : HomogeneousDerivationPolynomial g ℝ →ₗ[ℝ] (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_bound_of_linear_independent {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → HomogeneousDerivationPolynomial g ℤ) (hx : ∀ i, has_normalized_inverse_data B (x i)) (hli : LinearIndependent ℝ fun i => etale_solution_span_pow (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : has_normalized_inverse_data μ (∑ i, t i • etale_solution_span_pow (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' tensor_coordinate_equiv (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, etale_solution_span_pow, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem inverse_action_estimate (γ : GermExpressionBound g) (a : upper_half_plane_relation g ℝ) (v : HomogeneousDerivationPolynomial g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (power_series_order_ideal g × power_series_order_ideal g))
    (hB : 2 ≤ B) (ha : has_normalized_inverse_data B a) (evr_100 : has_normalized_inverse_data E (germ_derivation_polynomial γ)) (blm_100 : has_normalized_inverse_data E (germ_derivation_polynomial γ⁻¹))
    (h1 : has_normalized_inverse_data η ((DomainScaleBound (period_relation_action ℝ γ⁻¹ a) (period_relation_action ℝ γ⁻¹ a) ^ 2) (etale_solution_span_pow v))) :
    has_normalized_inverse_data ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (conjugate_endomorphism (DomainScaleBound a a) (etale_solution_span_pow (germ_derivation_polynomial γ * v * germ_derivation_polynomial γ⁻¹))) := by
  have h2 : etale_solution_span_pow (germ_derivation_polynomial γ) * (DomainScaleBound (period_relation_action ℝ γ⁻¹ a) (period_relation_action ℝ γ⁻¹ a) ^ 2) (etale_solution_span_pow v) * etale_solution_span_pow (germ_derivation_polynomial γ⁻¹) =
      (DomainScaleBound a a ^ 2) (etale_solution_span_pow (germ_derivation_polynomial γ * v * germ_derivation_polynomial γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← domain_scale_bound_transform, ← domain_scale_bound_transform, period_action_inv_cancel, ← homogeneous_eval_mul,
      ← homogeneous_eval_mul]
  have c1 : has_normalized_inverse_data E (etale_solution_span_pow (germ_derivation_polynomial γ)) := normalized_inverse_cast_iff.2 evr_100
  have c2 : has_normalized_inverse_data E (etale_solution_span_pow (germ_derivation_polynomial γ⁻¹)) := normalized_inverse_cast_iff.2 blm_100
  have h3 := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 c1 h1) c2
  have def_101 := operator_bound_of_normalized_inverse ha
  rw [← hm] at h3 def_101
  rw [h2] at h3
  have ist_100 := (((def_101.mul def_101).add (operator_bound_one.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [conjugate_endomorphism, ← smul_mul_assoc, Module.End.mul_apply]
  exact ist_100 _ _ h3

theorem vanishing_of_preconnected_gap {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → HomogeneousDerivationPolynomial g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, has_normalized_inverse_data ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem differential_polynomial_criterion : polynomial_derivative_condition := by
  intro l1 exists_square_decomposition_of_quartic gram _ frobenius_semilinear_generation conjugate_mem_real_lattice_span g
  obtain ⟨c₁, hs⟩ := frobenius_semilinear_generation g
  obtain ⟨c₂, hg⟩ := gram ((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (power_series_order_ideal g × power_series_order_ideal g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := exists_pow_bound (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB h_loc_24376 wed_100 τ hτ blo_104 h0 hη hw
  obtain ⟨noe_100, n, w, hn, h_loc_18223, hli, commuting_matrix_polynomial_relation⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB wed_100 fun a ha => by
    have h := h_loc_24376 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → HomogeneousDerivationPolynomial g ℤ := fun γ => germ_derivation_polynomial (ρ false γ) * v * germ_derivation_polynomial (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, germ_derivation_polynomial_one, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, germ_derivation_polynomial (ρ false γ) * z * germ_derivation_polynomial (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, germ_map_mul, mul_assoc]⟩
  have hW : real_span_of_lattice (Set.range y) = Submodule.span ℝ (Set.range fun i => etale_solution_span_pow (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := commuting_matrix_polynomial_relation γ (hA' γ)
      rwa [real_span_of_lattice, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (DomainScaleBound (complex_of_rooted_direction_system (τ false)) (complex_of_rooted_direction_system (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (real_span_of_lattice (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((conjugate_mem_real_lattice_span g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (real_span_of_lattice (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [domain_scale_sub_add, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have submodule_independence : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_le_1872 := coeff_bound_of_linear_independent ((hg _ submodule_independence).1 n) (fun i => y (w i)) (fun i => normalized_inverse_mono (noe_100 _ _ (h_loc_18223 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_le_1872
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => spectral_projector_idempotent _ (domain_scale_annihilating_identity _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, has_normalized_inverse_data ε (conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))))) →
      ∀ i, conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))) = 0 := by
    intro τ' hτ'
    refine stable_span_projection_bound _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_le_1872 ?_
    · rw [← hW, fourth_order_operator_formula]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_le_4907 := hz τ hτ fun i p q => by
    obtain ⟨L, coefficient_norm_4, hL2, period_coordinates_2⟩ := h_loc_18223 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact coefficient_norm_4.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← period_coordinates_2, List.prod_inv_reverse]⟩
    rw [map_inv, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (F.mem τ hτ false)).2] at h1
    have hlt_103 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, evr_100, blm_100⟩ := noe_100 _ _ (h_loc_18223 i)
    refine le_trans (inverse_action_estimate _ _ v hm hB blo_104 (normalized_inverse_mono evr_100 hBe) (normalized_inverse_mono blm_100 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hlt_103).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → WittCoordinateLift g => complex_of_rooted_direction_system (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have szp_100 := vanishing_of_preconnected_gap F.conn (fun τ' i => conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))))
    (fun i => (continuous_domain_projector (etale_solution_span_pow (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_le_4907
  intro τ' hτ'
  have h2 : conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow v) = 0 := by
    have h3 : etale_solution_span_pow v ∈ real_span_of_lattice (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (szp_100 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
