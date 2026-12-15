import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false
namespace SiegelGeometry.holds_for_admissible_forms

open Module Topology

variable {g : ℕ}

private theorem sym_is_symmetric_1 (z : invariant_forms_submodule g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem sym_add_smul (v z : invariant_forms_submodule g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem sym_apply_index (z : invariant_forms_submodule g) (p : right_index_finset g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem exists_separating_subfamily {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have hlo_136 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, hlo_136])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem derivative_family_independence : analytic_linear_relation_condition := by
  intro _ analytic_family_independence g M 𝒯 hL c₀ v wed_100 h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : FiniteRelationWitnesses g M → invariant_forms_submodule g → ℂ := fun c y => number_field_evaluation_estimate M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (analytic_family_independence g fun i => ((c i : ℕ) : ℚ) / M).1.1 v wed_100
  have hR : ∀ c, DifferentiableAt ℂ (fun y => tangent_minor_cross_identity M c₀ (sym y) c) v := fun c => by
    simp only [tangent_minor_cross_identity, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have exists_det_difference_representation : ∀ z : invariant_forms_submodule g, (∀ c, fderiv ℂ (fun y => tangent_minor_cross_identity M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → invariant_forms_submodule g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have h_ne_zero_134 : ℓ 0 = v := by simp [ℓ]
    have lie_103 : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_ne_zero_134.symm
    have hsym : sym z = 0 := by
      refine hB.scalar_eq_zero_of_tangent_relation (sym v) wed_100 (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (sym_is_symmetric_1 z) fun c => ?_
      have h_loc_2853 : HasDerivAt (fun t => tangent_minor_cross_identity M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_ne_zero_134.symm
        rw [hz c] at this
        exact this
      have exi_115 : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => tangent_minor_cross_identity M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (lie_103.continuousAt.eventually_ne (by simpa [h_ne_zero_134, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have h_le_2560 := (h_loc_2853.mul lie_103).congr_of_eventuallyEq exi_115
      have h_loc_24996 : (fun t : ℂ => number_field_evaluation_estimate M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, sym_add_smul]
      rw [h_loc_24996, h_le_2560.deriv, h_ne_zero_134]
      simp only [N, tangent_minor_cross_identity]
      field_simp
      ring
    funext p
    rw [← sym_apply_index z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := exists_separating_subfamily
    (fun c => (fderiv ℂ (fun y => tangent_minor_cross_identity M c₀ (sym y) c) v : invariant_forms_submodule g →ₗ[ℂ] ℂ)) exists_det_difference_representation
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end SiegelGeometry.holds_for_admissible_forms
