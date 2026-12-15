module
public import P.GaloisApproximationFamily_M32276
public import P.NonnegativeFamilyBoundZero_M34669
public import P.FiltrationEstimateOfIndep_M42752
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.SumCharacterSplit_M03621
public import P.IndepConstOfLoc_M06101
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

theorem exists_galois_scale_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : galois_field_bound L) :
    ∃ cS : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals) (p : PadicComplexValuation L) (s : σ → ℝ)
    (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS),
    (∀ α, (S α).rooted_direction_relation (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)),
      siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple))
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal)
            (fun α => w.galois_translate scaled_pair_sum (U α) fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o)) ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := padic_valuation_uniform_estimate L hS
  refine ⟨c, ?_⟩
  intro w sc g scaled_pair_sum σ _ _ S hi q _ J p s ST h_arg_7052 hf h_le_7061 hcard hs π uniformizer_ne_zero_1 h_ne_zero_516 h_arg_4451 hπi U upper_half_plane_quadruple hU
  obtain ⟨h_loc_10146, hn', h_loc_22453, hY', hT'⟩ := ST.cubed_scale_parameters
  have h_loc_2028 : w.ball_scale_condition c ST.sc' g := ST.galois_measure_condition_3
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg adj_101.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_le_6995 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := h_loc_2028.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_loc_22088
  have h_ne_zero_861 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_loc_4302 : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_le_7061.trans h_loc_10516
  have h_loc_19394 : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact h_arg_4451.trans h_loc_10516
  have h_loc_621 : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans h_loc_10516
  have hIn : w.GeneratedFunctionAlgebra ST.sc'.ω := h_loc_2028.2.2.1.2.1
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact h_loc_2028.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hd
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.extension_set_of_finset ^ 10 := pow_lt_pow_left₀ h adj_101.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    linarith
  have h_le_5459 : w.extension_set_of_finset ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.extension_set_of_finset ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.extension_set_of_finset ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) extension_size_le 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have h_loc_11165 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans h_lt_1085) (by linarith) (by positivity) adj_101.le
    nlinarith
  have h_loc_5569 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.exponents α := by
    intro α
    have log_height_linear_family : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 ≤ w.extension_set_of_finset ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 ≤ w.extension_set_of_finset * w.extension_set_of_finset ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.extension_set_of_finset ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans h_le_5459) h_arg_4451 log_height_linear_family (by positivity)
        _ = sc.T ^ 3 := by ring
    have tan_101 : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.exponents α := ST.scaled_degree_le_tau_mul α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le adj_101 h_loc_10516) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_loc_10516 hβ.le)⟩
  obtain ⟨root_span_mod, hme_110⟩ : ∃ root_span_mod : Finset σ → ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α), root_span_mod = fun A α =>
      if α ∈ A then w.galois_translate scaled_pair_sum (U α) (fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → characteristic_locus → 𝓞 L,
      V = fun A k => k.elim (fun α => w.conjugate_integer_family 1 (root_span_mod A α)) (fun α => w.conjugate_integer_family 1 (upper_half_plane_quadruple α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixParameterBounds α).Y (root_span_mod A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.local_section_transform α).Y (upper_half_plane_quadruple α)) := ⟨_, rfl⟩
  have h_loc_8230 : ∀ A : Finset σ, siegel_uniformization_1 (fun ω α => (root_span_mod A α ω, upper_half_plane_quadruple α ω)) := by
    intro A
    let e : (∀ α, mem_of_coordinate_extension w.D (ST.exponents α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, mem_of_coordinate_extension w.D (ST.exponents α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then translate_coordinates (w.is_transcendence_basis_sum_elim scaled_pair_sum) (t α).1 (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, translate_coordinates]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, translate_coordinates] }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hme_110, e, hα, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family]
  have h_loc_7251 : ∀ A α, siegel_uniformization_1 (root_span_mod A α) ∧ siegel_uniformization_1 (upper_half_plane_quadruple α) ∧ Indep (root_span_mod A α) (upper_half_plane_quadruple α) := fun A α =>
    uniform_pair_iff.1 ((joint_iff_marginals_and_independence.1 (h_loc_8230 A)).1 α)
  have trace_bound_of_entry_bounds : ∀ A, w.galois_approximation_condition ST.sc' (galois_weight_extension scaled_pair_sum fun k : σ ⊕ σ => k.elim
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.parameter_estimate (root_span_mod A) upper_half_plane_quadruple (fun α => (h_loc_7251 A α).1) (fun α => (h_loc_7251 A α).2.1)
  have h_loc_11213 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.prime_power_approximation_1 P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let quadratic_form_eq_neg_trace : σ ⊕ σ → ℕ := fun k => k.elim ST.exponents (fun α => ST.D α * ST.h ^ 2)
    haveI h_ne_zero_1187 : ∀ k, NeZero (quadratic_form_eq_neg_trace k) := fun k => by
      cases k with
      | inl α => exact ST.value_ne_zero α
      | inr α => exact ST.mul_sq_ne_zero α
    let X : (k : σ ⊕ σ) → characteristic_locus → mem_of_coordinate_extension w.D (quadratic_form_eq_neg_trace k) := fun k => match k with
      | .inl α => root_span_mod A α
      | .inr α => upper_half_plane_quadruple α
    let e : (∀ α, mem_of_coordinate_extension w.D (ST.exponents α) × mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, mem_of_coordinate_extension w.D (quadratic_form_eq_neg_trace k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : siegel_uniformization_1 fun ω k => X k ω := by
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv (h_loc_8230 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_loc_14536 : P' ∈ w.GermExpressionBound := hIn (Finset.mem_coe.2 hP')
    have h_loc_19448 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.exists_computable_growth_exponent P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have h_mem_1528 : 0 < ST.sc'.Y := by linarith
    have h_loc_22842 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) h_loc_19448 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    have h_le_4907 : 0 < ST.sc'.τ := ST.sc'.tau_pos
    have h_loc_15676 : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (quadratic_form_eq_neg_trace k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.card_mul_pow_le_1 α
        have h2 := ST.weighted_degree_le α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.exponents α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_le_6995)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 h_le_4907.le)
      | inr α => exact ST.card_mul_pow_le_1 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with h_arg_4920
    have hB0 : 0 < B := by positivity
    have h_loc_22259 : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [h_arg_4920, le_div_iff₀ h_le_4907]
      have h_loc_13118 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (h_loc_22842.trans h_loc_22259).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ quadratic_form_eq_neg_trace k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ h_le_4907).2 (by linarith [h_loc_15676 k]))
    obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate h_loc_14536 ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have h_le_4850 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have h_ne_zero_368 : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le h_le_4850
    have hlo_101 : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ h_ne_zero_368]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [h_arg_4920]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left h_loc_22842 (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h_le_4850 (by positivity)
    unfold FlatUltrafilterModel.prime_power_approximation_1 at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have h_loc_19596 : V A k = w.conjugate_integer_family 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [h_loc_19596]
    exact (hE.2 k τ').trans hlo_101
  have key := hc w ST.sc' g h_loc_2028 scaled_pair_sum p h_loc_4302 π uniformizer_ne_zero_1 h_ne_zero_516 h_loc_19394 h_loc_621 σ h_loc_11165 S hi h_arg_7052 hf' s hs' ST.exponents
    (fun α => ST.D α * ST.h ^ 2) ST.scale_product_le_degree_mul_sq ST.weighted_degree_le h_loc_5569 ST.weighted_log_sum U upper_half_plane_quadruple hU V
    (fun A α => by
      rw [hV, hme_110]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_loc_11213 x trace_bound_of_entry_bounds
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.toExt.is_dense_of_hypotheses
  have h_loc_6104 : ∀ (t : ℝ≥0) (y : w.W.M.F), mem_polar_cone_1 y → mem_polar_cone_1 (t • y) := fun t y hy =>
    (w.toMaskedCoefficientBounds.toExt.polar_cone_smul_add).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (root_span_mod A) ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple := by
    intro A
    have hI := joint_observable_of_independent_sum (Z := root_span_mod A) (Z' := upper_half_plane_quadruple) (joint_iff_marginals_and_independence.1 (h_loc_8230 A)).2 fun α => (h_loc_7251 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixParameterBounds α).Y (root_span_mod A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.local_section_transform α).Y (upper_half_plane_quadruple α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_loc_7251 A α).1
        simp only [Sum.elim_inl]
        exact ⟨h_loc_6104 _ _ ((ST.MatrixParameterBounds α).preserved_under_nonneg_shift _ hu), (box_cone_and_is_closed_of_bounded_parameters (X := w.W.M.F) (root_span_mod A α)).1.smul _ _ ((ST.MatrixParameterBounds α).fix _ hu)⟩
      | inr α =>
        have hu := (h_loc_7251 A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨h_loc_6104 _ _ ((ST.local_section_transform α).preserved_under_nonneg_shift _ hu), (box_cone_and_is_closed_of_bounded_parameters (X := w.W.M.F) (upper_half_plane_quadruple α)).1.smul _ _ ((ST.local_section_transform α).fix _ hu)⟩
    have h_loc_16179 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_ne_zero_861.le, mul_div_cancel₀ _ h_ne_zero_861.ne']
    rw [hx]
    simp only []
    rw [sum_character_split hK hmem, smul_metric_cone_box, smul_finset_sum_character, smul_finset_sum_character]
    simp only [FlatUltrafilterModel.weighted_approximation_family, Sum.elim_inl, Sum.elim_inr, smul_smul, h_loc_16179]
  have e0 : root_span_mod ∅ = U := by
    funext α
    simp [hme_110]
  have e1 : root_span_mod Finset.univ = fun α => w.galois_translate scaled_pair_sum (U α) fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o) := by
    funext α
    simp [hme_110]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end com_125.Field.Quantitative_1
