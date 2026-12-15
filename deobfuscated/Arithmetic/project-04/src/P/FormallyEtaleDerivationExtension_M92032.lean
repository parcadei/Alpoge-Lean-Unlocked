import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

namespace w_arith.Hyperbolic_1.PolynomialExtension_2

theorem formally_etale_derivation_extension {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
    (A : Subalgebra k K) (h : A)
    (hh : h ≠ 0) (z : A →ₐ[k] ℂ) (hz : z h ≠ 0) :
    ∃ (R : Subalgebra k K) (h_le_1577 : A ≤ R) (w : R →ₐ[k] ℂ),
      (∀ x : K, (h : K) * x ∈ A → x ∈ R) ∧ ∀ a : A, w (Subalgebra.inclusion h_le_1577 a) = z a := by
  have hh' : (h : K) ≠ 0 := fun e => hh (Subtype.ext e)
  let L := Localization.Away h
  let ι : L →ₐ[k] K := IsLocalization.Away.liftAlgHom h (f := A.val) (IsUnit.mk0 _ hh')
  have h_loc_12117 : ∀ b : A, ι (algebraMap A L b) = b := fun b => by
    simp [ι]
  have hι : Function.Injective ι := by
    intro u v huv
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) u
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) v
    dsimp only at huv
    rw [IsLocalization.mk'_eq_iff_eq]
    congr 1
    apply Subtype.val_injective
    have e1 := congrArg ι (IsLocalization.mk'_spec L a s)
    have e2 := congrArg ι (IsLocalization.mk'_spec L b t)
    simp only [map_mul, h_loc_12117] at e1 e2
    simp only [Subalgebra.coe_mul]
    rw [← e1, ← e2, huv]
    ring
  let wei_121 : L →ₐ[k] ℂ := IsLocalization.Away.liftAlgHom h (f := z) (IsUnit.mk0 _ hz)
  let e := AlgEquiv.ofInjective ι hι
  have h_le_1577 : A ≤ ι.range := fun a ha => ⟨algebraMap A L ⟨a, ha⟩, h_loc_12117 ⟨a, ha⟩⟩
  refine ⟨ι.range, h_le_1577, wei_121.comp e.symm.toAlgHom, ?_, ?_⟩
  · intro x hx
    refine ⟨IsLocalization.mk' L (⟨_, hx⟩ : A)
      (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h), ?_⟩
    have e1 := congrArg ι (IsLocalization.mk'_spec L (⟨_, hx⟩ : A)
      (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h))
    rw [map_mul, h_loc_12117, h_loc_12117] at e1
    exact mul_left_cancel₀ hh' (by rw [mul_comm]; exact e1)
  · intro a
    have h_loc_7203 : Subalgebra.inclusion h_le_1577 a = e (algebraMap A L a) := Subtype.ext (h_loc_12117 a).symm
    rw [AlgHom.comp_apply, h_loc_7203]
    simp [wei_121]

end w_arith.Hyperbolic_1.PolynomialExtension_2
