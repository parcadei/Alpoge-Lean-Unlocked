module
public import P.LocalDivisorSpaces_M06901

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open DirectSum

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def unit_action (u : kˣ) : A →ₐ[k] A :=
  (toAlgebra k (fun d => 𝒜 d) (fun d => (u : k) ^ d • (𝒜 d).subtype)
      (by simp)
      (fun {i j} a b => by
        simp [pow_add, smul_smul, mul_comm])).comp
    (decomposeAlgEquiv 𝒜).toAlgHom

private theorem unit_action_of_homogeneous (u : kˣ) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    unit_action 𝒜 u a = (u : k) ^ d • a := by
  simp only [unit_action, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (R := A) _ _ _ _ _

private theorem unit_action_inv_apply (u : kˣ) (a : A) :
    unit_action 𝒜 u⁻¹ (unit_action 𝒜 u a) = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [unit_action_of_homogeneous 𝒜 u a.2, unit_action_of_homogeneous 𝒜 u⁻¹ (Submodule.smul_mem _ _ a.2), smul_smul,
      ← mul_pow, Units.inv_mul, one_pow, one_smul]
  | add a b ha hb => simp [ha, hb]

theorem field_submodule_property : graded_scaling_extends_to_fraction_field := by
  intro k A L _ _ _ _ _ _ _ 𝒜 _ t
  have hs : Function.Injective ((algebraMap A L).comp (unit_action 𝒜 t).toRingHom) :=
    (IsFractionRing.injective A L).comp (Function.LeftInverse.injective (unit_action_inv_apply 𝒜 t))
  exact ⟨unit_action 𝒜 t, IsFractionRing.lift hs, fun d a ha => unit_action_of_homogeneous 𝒜 t ha,
    fun a => IsFractionRing.lift_algebraMap hs a⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
