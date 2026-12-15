module
public import P.IntermediateNumberFieldCondition_M46962

@[expose] public section

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {E : Type} [AddCommGroup E] [Module K E]
  [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]

private def root_relation_subgroup (M : Submodule (𝓞 K) E) (f : E) : Submodule (𝓞 K) K :=
  M.comap ((LinearMap.toSpanSingleton K E f).restrictScalars (𝓞 K))

omit [NumberField K] in
private lemma mem_root_relation_subgroup_iff {M : Submodule (𝓞 K) E} {f : E} {a : K} :
    a ∈ root_relation_subgroup M f ↔ a • f ∈ M :=
  Iff.rfl

private lemma fractional_of_finitely_generated_module [FiniteDimensional K E] (hden : number_field_extension_condition_1)
    {M : Submodule (𝓞 K) E} {f : E} (hM : M.FG) (hf : f ≠ 0) :
    IsFractional (𝓞 K)⁰ (root_relation_subgroup M f) := by
  set b := finBasis K E
  obtain ⟨n, hn, hint⟩ := hden K E M b hM
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hf)
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (𝓞 K)⁰ ((n : K) * b.repr f j)
  simp only at huv
  have form_nonneg_of_mem : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : algebraMap (𝓞 K) K u ≠ 0 := by
    rw [← huv]
    exact mul_ne_zero (mul_ne_zero form_nonneg_of_mem hj) (by simp)
  refine ⟨u, mem_nonZeroDivisors_of_ne_zero (by simpa using hu), fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 K).mp
    (hint _ (mem_root_relation_subgroup_iff.mp ha) j)
  refine ⟨x * v, ?_⟩
  rw [map_mul, hx, Algebra.smul_def, ← huv, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem number_field_integrality_tests : fractional_ideal_integral_scaling := by
  intro hden K _ _ E _ _ _ _ _ M f hM hfM hf
  set A : FractionalIdeal (𝓞 K)⁰ K := ⟨root_relation_subgroup M f, fractional_of_finitely_generated_module hden hM hf⟩
  have hmem : ∀ a : K, a ∈ A ↔ a • f ∈ M := fun _ => mem_root_relation_subgroup_iff
  have h1 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ A := by
    rw [FractionalIdeal.one_le, hmem, one_smul]
    exact hfM
  have hA : A ≠ 0 := by
    rintro h
    rw [h, FractionalIdeal.one_le, FractionalIdeal.mem_zero_iff] at h1
    exact one_ne_zero h1
  have h2 : A⁻¹ ≤ 1 := by simpa using inv_anti_mono one_ne_zero hA h1
  obtain ⟨J, blo_104⟩ := le_one_iff_exists_coeIdeal.mp h2
  have h_loc_16021 : J ≠ ⊥ := by
    rintro rfl
    exact inv_ne_zero hA (by simpa using blo_104.symm)
  refine ⟨Units.mk0 A hA, Ideal.absNorm J, hmem,
    Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h_loc_16021), ?_, fun a ha => ?_⟩
  · rw [Units.val_mk0, ← coeIdeal_absNorm (K := K), blo_104, ← map_mul, inv_mul_cancel₀ hA, map_one]
  · have hI : (Ideal.absNorm J : K) ∈ A⁻¹ := by
      rw [← blo_104, ← map_natCast (algebraMap (𝓞 K) K)]
      exact mem_coeIdeal_of_mem _ (Ideal.absNorm_mem J)
    obtain ⟨x, hx⟩ := (mem_one_iff _).mp (inv_mul_cancel₀ hA ▸ mul_mem_mul hI ha)
    exact hx ▸ RingOfIntegers.isIntegral_coe x

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
