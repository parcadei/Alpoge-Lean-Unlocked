module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open NumberField Height Module AbcStatement_1 Ideal

variable {F : Type} [Field F] [NumberField F]

private lemma abs_norm_map_equiv (σ : 𝓞 F ≃+* 𝓞 F) (I : Ideal (𝓞 F)) :
    (I.map σ).absNorm = I.absNorm := by
  rw [absNorm_eq_index, absNorm_eq_index, ← comap_symm]
  exact AddSubgroup.index_comap_of_surjective I.toAddSubgroup (f := (σ.symm : 𝓞 F →+ 𝓞 F))
    σ.symm.surjective

private lemma prod_infinite_sup_aut {ι : Type} (τ : F ≃ₐ[ℚ] F) (y : ι → F) :
    ∏ w : InfinitePlace F, (⨆ i, w (τ (y i))) ^ w.mult =
      ∏ w : InfinitePlace F, (⨆ i, w (y i)) ^ w.mult := by
  refine Fintype.prod_equiv (MulAction.toPerm τ.symm) _ _ fun w ↦ ?_
  change _ = (⨆ i, (τ.symm • w) (y i)) ^ (τ.symm • w).mult
  rw [InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  simp

private lemma finite_place_prod_eq_inv_norm {ι : Type} [Finite ι] {z : ι → 𝓞 F}
    (hz : z ≠ 0) :
    ∏ᶠ v : FinitePlace F, ⨆ i, v (z i) = ((span (Set.range z)).absNorm : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hz)

private lemma mul_height_integral_aut {ι : Type} [Finite ι] (τ : F ≃ₐ[ℚ] F) {y : ι → 𝓞 F}
    (hy : y ≠ 0) :
    mulHeight (fun i ↦ τ (y i : F)) = mulHeight (fun i ↦ (y i : F)) := by
  set σ := RingOfIntegers.mapRingEquiv (τ : F ≃+* F)
  have hσ : σ ∘ y ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ σ.injective (by simpa using congrFun h i))
  have h₁ : (fun i ↦ τ (y i : F)) = fun i ↦ ((σ ∘ y) i : F) := rfl
  have eva_108 {z : ι → 𝓞 F} (hz : z ≠ 0) : (fun i ↦ (z i : F)) ≠ 0 := fun h ↦
    hz (funext fun i ↦ RingOfIntegers.coe_injective (by simpa using congrFun h i))
  rw [h₁, NumberField.mulHeight_eq (eva_108 hσ), NumberField.mulHeight_eq (eva_108 hy),
    finite_place_prod_eq_inv_norm hσ, finite_place_prod_eq_inv_norm hy, Set.range_comp, ← map_span,
    abs_norm_map_equiv]
  congr 1
  exact prod_infinite_sup_aut τ fun i ↦ (y i : F)

theorem height_invariant_under_field_aut : dedekind_height_condition_1 := by
  intro F _ _ τ x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hy : ![a, b] ≠ 0 := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congrFun h 1)
  have key := mul_height_integral_aut τ hy
  simp only [ht, logHeight₁_eq_log_mulHeight₁, map_div₀, mulHeight₁_div_eq_mulHeight]
  congr 2
  convert key using 2 <;> ext i <;> fin_cases i <;> rfl

end Corollaries_1
