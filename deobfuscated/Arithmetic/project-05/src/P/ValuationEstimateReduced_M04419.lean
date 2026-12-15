import P.ValuationEstimateReduction_M73403
import P.MemTorusApproximationIff_M49170

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries_1.LogCotangent_1 arithmetic_geometry_condition_11
  geometric_height_condition_1

namespace valuation_estimate_reduction

theorem addition_law_of_empty_dependencies {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (hΛ : ∀ b, ω.Λ b = ∅) : G.projective_addition_condition := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem exists_nsmul_mem_map_of_pow_mem {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, h_loc_10099⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), h_loc_10099, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end valuation_estimate_reduction

open valuation_estimate_reduction in
theorem valuation_estimate_reduced : valuation_estimate_reduction := by
  intro exists_curve_derivation_bound uniform_basis_bound cut presentation scaled_det_eq_of_mem_span K _ A X hX Γ Γ₀ h_arg_8977 height_ratio_le
  obtain ⟨m, ⟨c⟩⟩ := exists_curve_derivation_bound K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (local_factor_congruence c)
  obtain ⟨n', σ, h_le_7544, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  haveI : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := scaled_det_eq_of_mem_span K r (Fin n) (Fin n') ρ hρ ω G span closed (addition_law_of_empty_dependencies G hΛ) Algebraic_1
    (fun i => map (algebraMap K Algebraic_1) (σ i)) (fun i => (h_le_7544 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_map_additive_equiv f h_arg_8977)
    (exists_nsmul_mem_map_of_pow_mem f height_ratio_le)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, torus_approximation_of_linear_maps f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).power_series_evaluation_condition (fun i => map (algebraMap K Algebraic_1) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← affine_ratio_cover_compatibility hf hσ P]
    simp only [HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_torus_approximation_iff f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_torus_approximation_iff f a P).1 h⟩

namespace SemiAbelianExtension

open valuation_estimate_reduction in
theorem valuation_estimate_reduced : valuation_estimate_reduction := by
  intro ext embeds h_arg_12816 exists_curve_derivation_bound sat scaled_det_eq_of_mem_span K _ G X hX Γ Γ₀ h_arg_8977 height_ratio_le
  obtain ⟨r, n, ρ, T, E, ψ, hρ, h_loc_84, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_loc_17569, hφ, h0, hΛ, h_loc_3923⟩ := embeds K r (Fin n) ρ hρ T h_loc_84 G.t E
  obtain ⟨H, span, closed, hH⟩ := h_arg_12816 K r' (Fin n') ρ' h_loc_17569 T' o e h0 ω h hΛ h_loc_3923
  have exists_forall_of_finite_prefix : H.projective_addition_condition :=
    sat K r (Fin n) ρ hρ T h_loc_84 G.t E r' (Fin n') ρ' h_loc_17569 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.WittCoordinateLift R),
      (ψ' S (T'.map f P)).toMul.left = specMap_1 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, h_loc_11894⟩ := exists_curve_derivation_bound K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hme_113⟩ := hH Algebraic_1
  let f : Additive G.FieldValuedPoint ≃+ H.FieldValuedPoint Algebraic_1 := (ψ' Algebraic_1).symm.trans eL
  obtain ⟨n'', σ, h_le_7544, hσ⟩ := h_loc_11894 X hX
  have on : ∀ P : G.FieldValuedPoint, (f (.ofMul P)).power_series_evaluation_condition (fun i => map (algebraMap K Algebraic_1) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (hme_113 ((ψ' Algebraic_1).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic_1).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic_1).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition, aeval_map_algebraMap]
  haveI : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := scaled_det_eq_of_mem_span K r' (Fin n') (Fin n'') ρ' h_loc_17569 ω H span closed exists_forall_of_finite_prefix Algebraic_1
    (fun i => map (algebraMap K Algebraic_1) (σ i)) (fun i => (h_le_7544 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_map_additive_equiv f h_arg_8977)
    (exists_nsmul_mem_map_of_pow_mem f height_ratio_le)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, torus_approximation_of_linear_maps f a.2), fun P => ?_⟩
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_torus_approximation_iff f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_torus_approximation_iff f a P).1 h⟩

theorem projective_addition_reduction : arithmetic_reduction_condition := by
  intro scaled_det_eq_of_mem_span K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := scaled_det_eq_of_mem_span K G X hX (CommGroup.torsion G.FieldValuedPoint) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end SemiAbelianExtension
end AbelianSetting_1
