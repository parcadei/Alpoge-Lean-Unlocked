import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace absolute_value_of_subextension_1

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ}

theorem generated_of_fixed_by_automorphisms [NumberField F] (a : base_field) (h : ∀ γ : base_field ≃ₐ[F] base_field, γ a = a) :
    GeneratedFunctionAlgebra F a := by
  have : IsScalarTower ℚ F base_field := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F base_field := ⟨inferInstance, inferInstance⟩
  have : IsGalois F base_field := IsAlgClosure.isGalois F base_field
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem galois_action_sum_smul (C : GaloisEquivariantPlaneData F K n) (γ : base_field ≃ₐ[F] base_field) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → base_field) (he : ∀ i, C.cartier_image_condition F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : GaloisEquivariantPlaneData F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → base_field) (hl : LinearIndependent base_field e) (he : ∀ i, C.cartier_image_condition F (e i))
    (hs : C.cartier_image_condition F (∑ i, a i • e i)) (i : ι) : GeneratedFunctionAlgebra F (a i) := by
  apply generated_of_fixed_by_automorphisms
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [galois_action_sum_smul C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem alg_100 [NumberField F] (C : GaloisEquivariantPlaneData F K n) {r : ℕ} (a : Fin r → base_field) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.cartier_image_condition F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, hlo_136, hli⟩ := exists_linearIndependent' base_field ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i, ∃ c : κ → base_field, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun base_field).1 (hlo_136 ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using parabolic_lie_automorphism_exp_of_nilpotent_ad
  have combine_arithmetic_bounds : ∀ i j, GeneratedFunctionAlgebra F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using combine_arithmetic_bounds
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem derivation_commutes_with_aut_1 [IsCurveFunctionField base_field K] (hc : Bou_101) (C : GaloisEquivariantPlaneData F K n) (X : Frame base_field K)
    (hx : C.cartier_image_condition F X.x) (γ : base_field ≃ₐ[F] base_field) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have aev_102 : ∀ c : base_field, σ.symm (algebraMap base_field K (γ c)) = algebraMap base_field K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.map_aeval_eq_aeval_map_of_compatible]
  let L : K →ₗ[base_field] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.map_aeval_eq_aeval_map_of_compatible, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, aev_102] }
  let D' : Derivation base_field K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have h_le_1988 : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.field_algebra_condition_10 base_field K X.D D' X.x X.hD
  rw [h_le_1988, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end absolute_value_of_subextension_1

theorem absolute_value_of_subextension_1 : absolute_height_comparison_1 := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => absolute_value_of_subextension_1.derivation_commutes_with_aut_1 hc C X hx γ φ,
    fun r e a hl he hs i => absolute_value_of_subextension_1.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => absolute_value_of_subextension_1.alg_100 C a ψ ha hψ hs i⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
