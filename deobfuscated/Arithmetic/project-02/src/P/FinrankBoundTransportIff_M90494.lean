import P.CutOutInWeight_M09808

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

namespace FieldLinearCombination

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def twisted_field_space (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance twisted_field_1 (σ : k ≃+* k) : Field (twisted_field_space k F σ) := inferInstanceAs (Field F)

instance twisted_algebra (σ : k ≃+* k) : Algebra k (twisted_field_space k F σ) :=
  @RingHom.toAlgebra k (twisted_field_space k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def nonzero_scalar_equiv (σ : k ≃+* k) : F ≃+* twisted_field_space k F σ := RingEquiv.refl F

def scalar_twist_equiv (σ : k ≃+* k) : SemilinearFieldEquiv k F (twisted_field_space k F σ) where
  σ := nonzero_scalar_equiv σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def semilinear_twist_equiv (σ : k ≃+* k) : SemilinearFieldEquiv k (twisted_field_space k F σ) F where
  σ := (nonzero_scalar_equiv σ).symm
  τ := σ.symm
  comm _ := rfl

def induced_field_derivation (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (twisted_field_space k F σ) (twisted_field_space k F σ) where
  toFun f := nonzero_scalar_equiv σ (D ((nonzero_scalar_equiv σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show nonzero_scalar_equiv σ (D (algebraMap k F (σ.symm c) * (nonzero_scalar_equiv σ).symm f)) =
      nonzero_scalar_equiv σ (algebraMap k F (σ.symm c) * D ((nonzero_scalar_equiv σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def twist_frame (σ : k ≃+* k) (X : Frame k F) : Frame k (twisted_field_space k F σ) where
  x := nonzero_scalar_equiv σ X.x
  D := induced_field_derivation σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem finrank_bound_transport_iff (hT : polynomial_extension_condition_11) [IsCurveFunctionField k F] (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F)
    (n : ℤ) (f : F) : (P.eventually_siegel_family_estimate φ).finrank_le_sum_local_contributions n (φ.σ f) ↔ P.finrank_le_sum_local_contributions n f := by
  unfold Place_1.finrank_le_sum_local_contributions
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem place_invariant_map (L : Bou_101) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] (φ : SemilinearFieldEquiv k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : Place_1 k F) :
    X'.K (P.eventually_siegel_family_estimate φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.algebraic_extension_condition_3 k F P
  have hz' : (P.eventually_siegel_family_estimate φ).valuation_pow_degree_le_of_total_degree_le (φ.σ z) = 1 := by rw [(L.intermediate_algebra_condition k F F' φ P z).1, hz]
  rw [L.field_extension_condition_11 k F' X' _ _ hz', L.field_extension_condition_11 k F X P z hz, ← hD, (L.intermediate_algebra_condition k F F' φ P _).1]

theorem frame_filtration_transport (L : Bou_101) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] (φ : SemilinearFieldEquiv k F F')
    (ψ : SemilinearFieldEquiv k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.algebraic_extension_condition_1] at hq ⊢
  intro P'
  have h := hq (P'.eventually_siegel_family_estimate ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [place_invariant_map L ψ X' X hD P', ← hψφ q] at h
  exact (finrank_bound_transport_iff L.intermediate_algebra_condition ψ P' _ _).1 h

end FieldLinearCombination

open FieldLinearCombination in
theorem valuation_submodule_criterion_2 : valuative_reduction_condition := by
  intro L k F _ _ _ _ X σ
  have hG := L.function_field_genus_eq k F (twisted_field_space k F σ) (scalar_twist_equiv σ)
  have := hG.1
  refine ⟨twisted_field_space k F σ, inferInstance, inferInstance, hG.1, twist_frame σ X, nonzero_scalar_equiv σ,
    (scalar_twist_equiv σ).comm, hG.2, fun n q => ⟨frame_filtration_transport L (scalar_twist_equiv σ) (semilinear_twist_equiv σ)
      (fun _ => rfl) X (twist_frame σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact frame_filtration_transport L (semilinear_twist_equiv σ) (scalar_twist_equiv σ) (fun _ => rfl) (twist_frame σ X) X
    (fun _ => rfl) n _ h

end w_arith.IntermediateFieldIndependence_2.Pair
