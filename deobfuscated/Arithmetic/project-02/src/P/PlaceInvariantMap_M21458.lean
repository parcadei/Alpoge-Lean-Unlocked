import P.UniformTestBounds_M15683
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.IntegralSubmodules

open w_arith.IntermediateFieldIndependence_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem frame_derivation_commutes_with_equiv (hO : interpolation_polynomial_extension_condition) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have h_le_1988 : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [h_le_1988, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem place_invariant_map (cl : Bou_101) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : Place_1 Ω F) :
    X.K (P.eventually_siegel_family_estimate ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.rec_101 cl.algebraic_extension_condition_3
  have hz : (P.eventually_siegel_family_estimate ⟨j, σ, hj⟩).valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 :=
    ((cl.intermediate_algebra_condition Ω F F ⟨j, σ, hj⟩ P P.exists_bounded_homogeneous_reduction).1).trans hp
  rw [(X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 _ hz).2,
    (X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P hp).2,
    frame_derivation_commutes_with_equiv cl.field_algebra_condition_10 X j σ hj hx, (cl.intermediate_algebra_condition Ω F F ⟨j, σ, hj⟩ P _).1]

theorem uniform_theta_test_bounds [Algebra ℂ Ω] (cl : Bou_101) (X : Frame Ω F) (hx : X.x ∈ exists_universal_chart_overlap Ω F) :
    UniformTestBounds (galois_double_theta_translate Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.algebraic_extension_condition_1] at hq ⊢
  intro Q
  let φ : SemilinearFieldEquiv Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := place_invariant_map cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have h_loc_11950 := (cl.intermediate_algebra_condition Ω F F φ Q (j q)).1
  change (Q.eventually_siegel_family_estimate φ).valuation_pow_degree_le_of_total_degree_le (j.symm (j q)) = Q.valuation_pow_degree_le_of_total_degree_le (j q) at h_loc_11950
  rw [RingEquiv.symm_apply_apply] at h_loc_11950
  rcases hq (Q.eventually_siegel_family_estimate φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.eventually_siegel_family_estimate φ)) ≤ (Q.eventually_siegel_family_estimate φ).valuation_pow_degree_le_of_total_degree_le q at h
    rw [hK, h_loc_11950] at h
    exact h

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.IntegralSubmodules
