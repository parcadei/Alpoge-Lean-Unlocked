module
public import P.LocalDivisorSpaces_M06901

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def residue_action_on_period_function (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem mem_residue_action_iff {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ residue_action_on_period_function i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem residue_action_graded_monoid [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (residue_action_on_period_function i σ) where
  one_mem := by simp [mem_residue_action_iff]
  mul_mem := by
    intro d e a b ha hb
    rw [mem_residue_action_iff] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem residue_action_independent [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (residue_action_on_period_function i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ residue_action_on_period_function i σ d, i v ∈ E d := fun d v wed_100 ↦ by
    simp [E, mem_residue_action_iff.1 wed_100, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v wed_100 hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), residue_action_on_period_function i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v wed_100) (hsup hv')).trans (map_zero i).symm)

theorem local_divisor_spaces_2 : LocalDivisorSpaces := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (residue_action_on_period_function i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := residue_action_graded_monoid i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (residue_action_independent hi σ)
    htop).chooseDecomposition
  let : GradedRing (residue_action_on_period_function i σ) := {}
  let f : ∀ d, residue_action_on_period_function i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (residue_action_on_period_function i σ d).subtype.toAddMonoidHom)
  have bounded_field_representation_one : f 0 (GradedMonoid.GOne.one (A := fun n ↦ residue_action_on_period_function i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : residue_action_on_period_function i σ d) (b : residue_action_on_period_function i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ residue_action_on_period_function i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f bounded_field_representation_one hmul).comp (decomposeRingEquiv (residue_action_on_period_function i σ)).toRingHom,
    fun d v wed_100 ↦ ?_⟩
  change toSemiring f bounded_field_representation_one hmul (decompose (residue_action_on_period_function i σ) v) = _
  rw [decompose_of_mem _ (mem_residue_action_iff.2 wed_100), toSemiring_of]
  rfl

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
