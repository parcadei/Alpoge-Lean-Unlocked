module
public import P.Positivity_M36938
public import P.SmoothHomogeneousFamilyBound_M39302
public import P.ArithmeticParameterBound_M65291

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1 Fintype PolynomialRelations_11
open scoped Nat

public theorem arithmetic_polynomial_criterion_10 : positivity_number_field_evaluation_condition := by
  classical
  intro h_loc_3699 h_arg_7185 h_arg_2286 G G' h_le_5658 hT map_product_le_add_degree_1 g M s T R U hlo_168 hs hR hU
  obtain ⟨N, F, ι, hN₀, h_mem_1729, h_loc_9509, hrank, complex_function_pairing, hcard, h_loc_18213, ⟨hF⟩, h_arg_11916⟩ :=
    map_product_le_add_degree_1 g M s T R U hlo_168 hs hR hU
  obtain ⟨hg2, -⟩ := hlo_168
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_mem_1729 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := PolynomialRelations_11.arithmetic_parameter_bound h_le_5658 hgs h_mem_1729 h_loc_9509 hrank complex_function_pairing hN₀
  obtain ⟨b, h_arg_12842⟩ : ∃ b, b = (F.rank + 1) * (F.degree_growth_parameter_bound + 2 + (g - 1)) := ⟨_, rfl⟩
  have h_ne_zero_1195 : b ≤ (g + F.rank) * (F.degree_growth_parameter_bound + 2 + (g - 1)) := by
    rw [h_arg_12842]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (PolynomialRelations_11.homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, h_ne_zero_1195.trans hb.1, h_arg_2286 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.root_weighted_homogeneous, T.monic_1, T.prime_condition_4, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : PolynomialRelations_11.homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have h_loc_18722 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.initial_index_pos h
    have := (le_max_left T.N₀ N).trans ((le_max_right (PolynomialRelations_11.homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses) _).trans hp₁)
    omega
  have h_loc_6042 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (PolynomialRelations_11.homogeneous_family_growth_bound G s N F.reduction_of_canonical_height_hypotheses) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.separable_mod_prime p hpp h_loc_18722).map (f := algebraMap (ZMod p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_surj_33, h_ne_zero_475, h_loc_23130, h_loc_12852⟩ := PolynomialRelations_11.smooth_homogeneous_family_bound h_le_5658.1 hT T hs hN hN₀ h_mem_1729 hF h_loc_18213
    hcard p hpp hp₀ (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ω hω
  obtain ⟨𝒜, ⟨h_le_1258⟩, hcov, hreg⟩ := h_loc_3699 T.cone.generated_field_subalgebra (period_scalar_algebra g) (framed_cone_polynomial_condition T R U).E T.cone.θ g hg F ι
    ((framed_cone_polynomial_condition T R U).derivation_minor_term rfl (Ideal.Quotient.mk T.cone.I)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ρ
    ⟨hF.index_equiv_1.symm T.k₁⟩ h_arg_11916
  have hlo_133 := T.fibre p hpp h_loc_18722 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ω hω
  have h_loc_15795 : ((N : ℕ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_loc_6042
  let h_loc_4477 : T.cone.HomogeneousReductionMaps (T.cone.specialized_root_ideal T.root ω) 𝒜 :=
    { toBase := Ideal.Quotient.mk T.cone.I
      projection_map := π
      algebra_map_surjective := Ideal.Quotient.mk_surjective
      surjectivity_eq := h_surj_33
      quotient_ker_eq := Ideal.mk_ker
      nonzero_condition := h_ne_zero_475
      polynomial_witness := h_loc_23130
      exists_auxiliary_of_orbit_approximation := h_loc_12852
      index := hF.swap_index_equiv.toEmbedding.trans (Function.Embedding.subtype _)
      exists_marked_curve_family := hF.exists_marked_curve_family
      frame_eq := hF.frame_eq
      localized_derivation_coordinates := hF.localized_derivation_coordinates
      quotient_identity := by
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.swap_index_equiv.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [h_ne_zero_475]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.coordinate_ring_quotient_mk (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.exists_product_dvd_delta α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have h_loc_17229 : F.minor (hF.index_equiv_2.symm ∘ E) = T.cone.coordinate_ring_quotient_mk (T.D E) := by
          rw [hF.scaled_minor_formula]
          congr 2
          funext i
          simp
        refine hcov A x (hF.index_equiv_1.symm k') (hF.index_equiv_2.symm ∘ E) ?_ ?_
        · rw [h_loc_17229, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ρ.Red)) (N : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit h_loc_15795).map _
        · rw [h_loc_17229, h_loc_23130]
          intro h
          exact hlo_133.2.2.2.1 E hE (by rw [← h_ne_zero_475]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.exists_product_dvd_delta α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p :=
          (x : (F.nonzero_of_avoids_subgroup ρ).Red →+* Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.index_equiv_1.symm k') ?_, hF.swap_index_equiv.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_loc_15795
        · rw [show (F.nonzero_of_avoids_subgroup ρ).jacobian = F.jacobian from rfl, hF.localized_derivation_coordinates, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have h_loc_3933 : (F.nonzero_of_avoids_subgroup ρ).rank * (F.nonzero_of_avoids_subgroup ρ).constant_zero + ((F.nonzero_of_avoids_subgroup ρ).rank + 1) * (F.nonzero_of_avoids_subgroup ρ).degree_growth_parameter_bound =
      (b : ℤ) := by
    simp only [ProjectiveChartData.nonzero_of_avoids_subgroup, hF.source_eq_1, hF.target_eq_1, h_arg_12842]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := h_arg_7185 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) _ _ (F.nonzero_of_avoids_subgroup ρ) 𝒜 _ b hp2 h_le_1258 h_loc_3933
  refine ⟨F.nonzero_of_avoids_subgroup ρ, 𝒜, h_loc_4477, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.vanishing_1 = T.cone.k₁
  rw [hF.parameter_eq_1, T.k₁_eq]

end w_arith.AbelianHeights_1.GradedOperatorExpansion
