module
public import P.CoordinateLiftMulVec_M39079
public import P.RowTransvectionPreservesSpan_M26343
public import P.PrimeFiltrationConstantBound_M68164
public import P.SiegelUniformizationUnitShear_M44414

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

open Classical in
theorem uniform_modular_specialization (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, nonnegative_function_family_bound n (integer_index_set.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n integer_index_set.b (shift_galois_coordinates integer_index_set E s) =
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n integer_index_set.b (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) s) := by
  rw [FlatUltrafilterModel.prime_filtration_constant_bound _ P hP, FlatUltrafilterModel.prime_filtration_constant_bound _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr integer_index_set.j), i.2) o else E i o
  have eva_108 : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr integer_index_set.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {integer_index_set.τ} = row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = integer_index_set.τ
      · subst h; simp [H, row_transvection]
      · simp [H, row_transvection, Function.update_apply, h]
    · simp [H, row_transvection, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ integer_index_set.τ →
      H (insert integer_index_set.τ (insert a T)) = row_transvection (H (insert integer_index_set.τ T)) (none, a) (some (.inr integer_index_set.j), a) s := by
    intro T a h_loc_10277 h_mem_772
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, row_transvection, h_loc_10277, h_mem_772]
      · simp [H, row_transvection, Function.update_apply, h]
    · simp [H, row_transvection, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), integer_index_set.τ ∉ T →
      (siegel_uniformization_1 fun o i => H (insert integer_index_set.τ T) i o) ∧
        Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P hP) n integer_index_set.b (fun o i => H (insert integer_index_set.τ T) i o) =
          Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P hP) n integer_index_set.b (fun o i => H {integer_index_set.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact com_125.ResidueIntegration_2.siegel_uniformization_unit_shear hE (eva_108 integer_index_set.τ) s
    | @insert a T h_loc_10277 ih =>
      intro hτ
      have h_mem_772 : a ≠ integer_index_set.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a h_loc_10277 h_mem_772]
      refine ⟨com_125.ResidueIntegration_2.siegel_uniformization_unit_shear ih'.1 (eva_108 a) s, ?_⟩
      rw [← ih'.2]
      have h_exists_120 : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ),
          integer_index_set.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ integer_index_set.b (some (.inr integer_index_set.j), a) m μ := by
        intro m μ _
        simp [NumberFieldScaleData.b, integer_index_set.eq a h_mem_772]
      have h_loc_20222 := Cone.witness_update_of_weight_le (w.exists_derivation_over_algebraic_extension.sys P hP) hb (eva_108 a) (0 : Fin 2) h_exists_120 1 s ih'.1
      rw [← h_loc_20222]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [row_transvection]
      · simp [row_transvection, Function.update_apply, hi]
  have szp_100 : shift_galois_coordinates integer_index_set E s = H (insert integer_index_set.τ (Finset.univ.erase integer_index_set.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, shift_galois_coordinates]
    · simp [H, shift_galois_coordinates]
  rw [szp_100, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem homogeneous_mem_span (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b (shift_galois_coordinates integer_index_set E s) =
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n integer_index_set.b (row_transvection E (none, integer_index_set.τ) (some (.inr integer_index_set.j), integer_index_set.τ) s) := by
  have hb : ∀ i, nonnegative_function_family_bound sc.n (integer_index_set.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := integer_index_set.concatenate_intervals i
    refine ⟨fun m => ?_, ⟨integer_index_set.fin_100.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [NumberFieldScaleData.b, hz m hm']
  exact uniform_modular_specialization integer_index_set P hP sc.n hb E hE s

end com_125.Field.Quantitative_1.GaloisMeasures_2
