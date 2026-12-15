module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378
public import P.ValueDerivationAdd_M94844

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.valuation_radius_bound_one_criterion
open MvPolynomial intermediate_number_field_condition_3

variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem hom_ext_of_homogeneous_generators {P : S.G.FieldValuedPoint K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_loc_17812 : P.BaseChangeCompatibility ξ)
    (h_loc_23709 : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) h_loc_17812
  have h2 := S.G.base_change_compatibility_map S.homogeneous (g.restrictScalars S.k) h_loc_17812
  rw [hfg] at h1
  obtain ⟨u, -, h_loc_24253⟩ := h2.exists_nonzero_smul_of_common_image h1
  have hu1 : u = 1 := by simpa [h_loc_23709] using (congrFun h_loc_24253 o).symm
  have h_loc_18213 : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun h_loc_24253 i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, h_loc_18213]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem exists_disjoint_reindexing (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem galois_map_point_action {P : S.G.FieldValuedPoint K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.projective_chart_condition_1 o ξ)
    (h_loc_17812 : P.BaseChangeCompatibility ξ) {b : S.G.FieldValuedPoint S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value_1 a o ξ D' = τ (S.ω.value_1 a o ξ D) := by
  have h1 := S.G.base_change_of_compatible_maps S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.point_derivation_coordinate_const D' b) a
  change S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.sum_assignment_terms S.homogeneous a (D'.restrictScalars S.k) h_loc_17812 h
  have e2 := S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) h_loc_17812 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem fixed_of_translation_on_constants {P : S.G.FieldValuedPoint K}
    (hP : S.projective_polynomial_condition P) {S₀ : AddSubgroup (S.G.FieldValuedPoint S.E)} (h_loc_5334 : S₀ ≤ S.point_subgroup P) (height_ratio_le : add_subgroup_condition S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.projective_chart_condition_1 o ξ) (h_loc_17812 : P.BaseChangeCompatibility ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      derivation_coordinate_condition_1 (fun (D : Derivation S.E K K) a => S.ω.value_1 a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.FieldValuedPoint S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := SmoothHomogeneousPresentation.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S hP h_loc_17812 h.2.1
  obtain ⟨T, hT⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hP
  obtain ⟨m, e', σ, h_arg_4216, h_arg_5641, h_arg_8962⟩ :=
    IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range (derivation_coordinates_1 (E := S.E) S.ω o ξ))
  have h_loc_10436 : ∀ (b : S.point_subgroup P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set theta_sign_exponent := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (derivation_coordinates_1 (E := S.E) S.ω o ξ),
        (fun a => theta_sign_exponent (v a)) ∈ LinearMap.range (derivation_coordinates_1 (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := exists_disjoint_reindexing S theta_sign_exponent D
      exact ⟨D', funext fun a => galois_map_point_action S h h_loc_17812 theta_sign_exponent (hT b) D D' hD' a⟩
    have h1 := h_arg_8962 _ (hV _ (h_arg_4216 s'))
    have h3 : ∀ t, theta_sign_exponent (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [h_arg_5641]
      split_ifs <;> simp
    have h4 : (∑ t, theta_sign_exponent (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have h_loc_21743 : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      derivation_coordinate_condition_1 (fun (D : Derivation S.E K K) a => S.ω.value_1 a o ξ D) D := by
    intro D hD u
    have hu := h_arg_8962 _ (LinearMap.mem_range_self (derivation_coordinates_1 (E := S.E) S.ω o ξ) u)
    have h_loc_14607 : (fun a => D (derivation_coordinates_1 S.ω o ξ u a)) = ∑ t, D (derivation_coordinates_1 S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_arg_4216 t) :
      ∑ t, D (derivation_coordinates_1 S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (derivation_coordinates_1 (E := S.E) S.ω o ξ))
    exact ⟨s₁, h_loc_14607.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_loc_5334)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have h_le_6967 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact h_loc_10436 (AddSubgroup.inclusion h_loc_5334 (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
    have hst := h_loc_21743 (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, h_le_6967 s' a⟩
    exact (hN _).1 hst f hf
  have scaled_root_bound : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let h_loc_14616 : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply h_loc_14616 f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 scaled_root_bound)
  set b₀ : S.point_subgroup P := AddSubgroup.inclusion h_loc_5334 ⟨s, hs⟩
  have h_mem_2368 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := hom_ext_of_homogeneous_generators S h_loc_17812 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := height_ratio_le.stalk_residue_of_sub_mem_maximal_ideal τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [h_mem_2368]
  exact h0

end Corollaries_1.LogCotangent_1.valuation_radius_bound_one_criterion
