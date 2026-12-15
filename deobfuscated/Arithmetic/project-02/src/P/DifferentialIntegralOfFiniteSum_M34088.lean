import P.ContainsSpecialLinear_M35730

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100

open Set Filter Topology Metric
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

namespace differential_integral_of_finite_sum

theorem integral_projective_family_congr {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → CyclicInvariantDivisor ℂ g n} (h : IntegralProjectiveFamily M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : IntegralProjectiveFamily M₁ N e D := by
  obtain ⟨hN, r, hr, hd, wed_100, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => wed_100 s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem effective_form_congr {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {β β' : X → ℝ}
    (h : U.EffectiveForm_1 β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.EffectiveForm_1 β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem effective_form_of_dimension_zero {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X 0} (hU : U.radial_contraction_and_connected)
    (β : X → ℝ) : U.EffectiveForm_1 β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem coordinate_factor_ext {g n : ℕ} {M M' : CyclicInvariantDivisor ℂ g n} (hg : M.card_mul_error_le = M'.card_mul_error_le)
    (he : ∀ p, M.eval2_pderiv_sum_smul_map p = M'.eval2_pderiv_sum_smul_map p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, Genus_1.FixedPairDecomposition.c] using this
  have wed_100 : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst wed_100
  rfl

theorem weight_dvd_small {g n : ℕ} (p : sta_100 n) (hp : p ∈ (bounded_standard_monomials g n).filter fun p => 0 < p.weighted_norm_mul_le) :
    p.weighted_norm_mul_le.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [bounded_standard_monomials, Finset.inl_mem_disjSum, Genus_1.bounded_standard_monomials, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl] at hw ⊢
    have exists_norm_reduction : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 exists_norm_reduction
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [bounded_standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end differential_integral_of_finite_sum

theorem differential_integral_of_finite_sum : differential_integrality_condition := by
  intro exists_bihomogeneous_coordinates finite_condition_of_radial_contraction exists_large_parameter_threshold exi_138 constant g n k S₀ X _ U M ψ hg hU hψ orbit_height complex_function_pairing h_loc_3054
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → CyclicInvariantDivisor ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have szp_100 : ∀ x, (M' x).IsForm_1 S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact complex_function_pairing x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact complex_function_pairing x₀ hx₀
  have h_loc_19431 : ∀ p, U.is_differentiable_function fun x => (M' x).eval2_pderiv_sum_smul_map p := fun p =>
    (exists_bihomogeneous_coordinates.germ_control_of_bounded_norm k X U hU.1).2.2.1 _ _ (orbit_height p) fun x hx => by simp only [hM' x hx]
  have h_exists_154 : ∀ σ, U.matrix_orbit_condition σ → ∃ N e D, IntegralProjectiveFamily (M' ∘ σ) N e D ∧ complex_pullback_growth_condition σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := h_loc_3054 σ hσ
    exact ⟨N, e, D, differential_integral_of_finite_sum.integral_projective_family_congr hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have h_loc_13786 : ∀ C : BoundaryClosedFlags X 1, C.radial_contraction_condition → (∀ f, U.is_differentiable_function f → C.is_differentiable_function f) →
      (∀ σ, C.matrix_orbit_condition σ → U.matrix_orbit_condition σ) →
        valuation_subring_derivation_family_condition C ψ (fun p x => (M' x).eval2_pderiv_sum_smul_map p) (fun p => p.weighted_norm_mul_le.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => exists_large_parameter_threshold g n S₀ X C M' ψ hg hC (fun p => hm _ (h_loc_19431 p)) szp_100
      fun σ hσ => h_exists_154 σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact differential_integral_of_finite_sum.effective_form_of_dimension_zero hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (bounded_standard_monomials g n).filter (fun p => 0 < p.weighted_norm_mul_le),
        (fun p x => (M' x).eval2_pderiv_sum_smul_map p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨wed_100, -, hn, -⟩, -⟩, hi⟩ := complex_function_pairing x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := finite_condition_of_radial_contraction.finset_integral_spec ℂ g (M x).toFixedPairDecomposition hg wed_100
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [Genus_1.standard_monomials, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl]; omega⟩)
      simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map] using this
    refine differential_integral_of_finite_sum.effective_form_congr (exi_138 k (small g) (∑ i ∈ S₀, i) X (sta_100 n) U ψ
      (fun p x => (M' x).eval2_pderiv_sum_smul_map p) (fun p => p.weighted_norm_mul_le.toNat)
      ((bounded_standard_monomials g n).filter fun p => 0 < p.weighted_norm_mul_le) hU hψ h_loc_19431 (Nat.factorial_pos _)
      differential_integral_of_finite_sum.weight_dvd_small hnz h_loc_13786 ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, CyclicInvariantDivisor.paired_integrals_eq_diagonal, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (sta_100 n) U ψ (fun p x => (M' x).eval2_pderiv_sum_smul_map p)
      (fun p => p.weighted_norm_mul_le.toNat) hU h_loc_19431 (exists_large_parameter_threshold g n S₀ X U M' ψ hg hU.1 h_loc_19431 szp_100 h_exists_154) hle
    refine ⟨M x₀, fun x hx => differential_integral_of_finite_sum.coordinate_factor_ext ?_ fun p => ?_⟩
    · exact (complex_function_pairing x hx).1.1.2.2.2.trans (complex_function_pairing x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
