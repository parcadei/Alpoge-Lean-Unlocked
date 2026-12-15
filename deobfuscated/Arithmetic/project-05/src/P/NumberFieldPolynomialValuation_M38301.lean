module
public import P.AevalAlgHomApply_M81526
public import P.FiniteDerivationApply_M49692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial

theorem number_field_polynomial_valuation : lie_subalgebra_valuation_condition := by
  intro descends_to_subfield function_family_condition SL aeval_congruence_differentiability_condition k _ _ r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he homogeneous_pred h_loc_24662
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, h_arg_2955, h_arg_7500, hn, h_loc_25110, hψ⟩ := descends_to_subfield k r ι ρ hρ ω G nonvanishing_on_closed_ball_of_frequently E C K o ξ hξ hK hC p lam homogeneous_pred
  obtain ⟨P, hP⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, h_loc_13337⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_loc_25110.2.2
    ⟨h_arg_2955, h_loc_25110.1, by rw [h_loc_25110.2.1]; exact one_ne_zero⟩
  obtain ⟨h_loc_11509, β, hβ, h_le_1006⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ
    ((n • @id (G.FieldValuedPoint K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.FieldValuedPoint C) ψ) : G.FieldValuedPoint K) : ω.FieldValuedPoint K)
  have h_loc_15781 : ∀ a (D : Derivation k K K), ω.value_1 a h_loc_11509 β D =
      n • ω.value_1 a o ξ D - ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D := by
    intro a D
    rw [← G.sum_assignment_terms hρ a D h_le_1006 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.sum_assignment_terms hρ a D hP hξ]
    exact congrArg _ (G.sum_assignment_terms hρ a D (G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k C K) h_loc_13337)
      (subfield_derivation_condition.projective_chart_map (IsScalarTower.toAlgHom k C K) h_loc_25110))
  have h_loc_4807 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_1 a h_loc_11509 β D = 0 := by
    intro D i
    have hB : ∀ a, ω.value_1 a h_loc_11509 β D =
        n • ω.value_1 a o ξ D - ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D := fun a =>
      h_loc_15781 a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.value_1 a h_loc_11509 β D = n • ∑ a, lam i a • ω.value_1 a o ξ D -
        ∑ a, lam i a • ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨polynomial_scale_index, y_eq_b_and_c, h_loc_14410⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := C) hK
    obtain ⟨Dc, IsHypersurfacePresentation, v, h_loc_9617, hD⟩ := lie_subalgebra_valuation_condition.exists_derivations_of_transcendence_basis h_loc_14410 D
    have h_loc_3150 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.value_1 a o' z D =
        ∑ j, D (algebraMap C K (y_eq_b_and_c j)) * ∑ a, lam i a • ω.value_1 a o' z (IsHypersurfacePresentation j) +
          ∑ a, lam i a • ω.value_1 a o' z v := by
      intro z o'
      have coefficient_linear_map_3 : ∀ a, ω.value_1 a o' z D =
          ∑ j, D (algebraMap C K (y_eq_b_and_c j)) * ω.value_1 a o' z (IsHypersurfacePresentation j) + ω.value_1 a o' z v := by
        intro a
        simp only [HomogeneousCoefficientSystem.value_1]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [coefficient_linear_map_3, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_loc_13641 : ∑ a, lam i a • ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [HomogeneousCoefficientSystem.value_1, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_loc_3150, h_loc_3150, h_loc_13641, homogeneous_pred v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lie_subalgebra_valuation_condition.scalar_tower_linear_forms ω lam h_arg_2955 h_arg_7500 (Dc j) (IsHypersurfacePresentation j) (h_loc_9617 j) i, hψ (IsHypersurfacePresentation j) (Dc j) (h_loc_9617 j) i,
      mul_smul_comm]
  have h_le_2881 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value_1 a h_loc_11509 β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, wed_100⟩ := h_loc_24662 j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := h_loc_15781 a (((n : K)⁻¹ • v).restrictScalars k)
    have aev_102 : ∀ (z : Fin (r + 1) → K) o', ω.value_1 a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.value_1 a o' z v := by
      intro z o'
      simp only [HomogeneousCoefficientSystem.value_1, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h_ne_zero_999 : ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) v = 0 := by
      simp only [HomogeneousCoefficientSystem.value_1, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have form_nonneg_of_mem : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [aev_102, aev_102, h_ne_zero_999, wed_100 a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, h_loc_18639, ζ, hζ, h_mem_989, hcov⟩ := aeval_congruence_differentiability_condition k r ι ρ hρ ω G E K o ξ (P : G.FieldValuedPoint K) hξ hP hK
  obtain ⟨q, hq, exists_bounded_automorphy_factor_1⟩ := SL k r ι ρ hρ ω G commuting_matrix_polynomial_relation E K K₀ m p e lam he h_loc_11509 β hβ h_loc_4807 h_le_2881 h_loc_18639 ζ hζ h_mem_989
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.projective_chart_condition_1 h_loc_18639 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X h_loc_18639 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.value_1 a h_loc_18639 (x j) D = ω.value_1 a o ξ D := by
    intro j D hDE a
    obtain ⟨h_loc_1047, distinguished_filtration, uniform_points_of_torsion_orbit_sum, h_loc_8005⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (s j : ω.FieldValuedPoint E)
    rw [← G.sum_assignment_terms hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.sum_assignment_terms hρ a D hP hξ,
      G.sum_assignment_terms hρ a D (G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E K) h_loc_8005)
      (subfield_derivation_condition.projective_chart_map (IsScalarTower.toAlgHom k E K) uniform_points_of_torsion_orbit_sum)]
    have h0 : ω.value_1 a h_loc_1047 (fun l => (IsScalarTower.toAlgHom k E K) (distinguished_filtration l)) D = 0 := by
      simp only [HomogeneousCoefficientSystem.value_1, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.projective_chart_condition_1 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_1 a o' y D') = nn • ∑ a, lam i a • ω.value_1 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        IntegralAt_1 ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have exi_115 : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      lie_subalgebra_valuation_condition.aeval_alg_hom_apply (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨h_arg_10390, η, hη, h_mem_780, h_loc_7175⟩ := exists_bounded_automorphy_factor_1 (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [exi_115, (hx j).2.1 q' h, map_zero])
      (by rw [exi_115]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← homogeneous_pred v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, h_arg_8657, h_arg_2891⟩ := lie_subalgebra_valuation_condition.projective_addition_scalar_extension hρ G commuting_matrix_polynomial_relation function_family_condition hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => h_mem_780 O h1 h2 (by rwa [exi_115])) h_loc_7175
    refine ⟨nn, o', y, hnn, hy, fun D D' h_loc_17824 i => ?_, h_arg_2891⟩
    rw [h_arg_8657 D D' h_loc_17824 i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy h_arg_8657 h_arg_2891 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, h_arg_8657 j⟩, fun O hE h_mem_1303 => ?_⟩
  obtain ⟨j, h_loc_13692, h_mem_2459⟩ := hint O hE h_mem_1303
  exact ⟨j, h_arg_2891 j O hE h_loc_13692 h_mem_2459⟩

end Corollaries_1.LogCotangent_1
