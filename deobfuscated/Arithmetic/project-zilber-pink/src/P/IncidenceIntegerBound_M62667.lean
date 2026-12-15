module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421
public import P.SupportedFamilyEstimate_M72659
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.FinitePointModificationZero_M91008
import P.MeasureOrLeAdd_M95603
import P.FrameMatrixMulApplyMono_M48652

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariance
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisOrbits_2

theorem frame_matrix_mul_le {A B C : characteristic_locus → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : thi_100 B ≤ a)
    (hC : thi_100 C ≤ c) : thi_100 A ≤ a + c :=
  (com_125.frame_matrix_mul_apply_mono h).trans ((com_125.ResidueMeasures_2.measure_or_le_add B C).trans (add_le_add hB hC))

theorem incidence_integer_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

theorem house_int_cast_3 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def integral_unimodular_lifts_1 (w : FlatUltrafilterModel L) {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hk : 1 ≤ k) :
    w.IntegralUnimodularLifts k where
  toData_1 := D
  exists_factorial_unit_threshold_of_std v := weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := incidence_integer_bound (L := L) (cN v) i l
    rw [hx, house_int_cast_3]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem local_factor_norm_eq_modified_norm (w : FlatUltrafilterModel L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    isi_100 (real_place_factor (P : ℕ) C Z r) = isi_100 (finite_point_modification (P : ℕ) (C.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)))
      (fun s => (w.core P).exi_102 (Z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) r)) := by
  rw [← ((w.core P).preserves_pairing_and_invariant (real_place_factor (P : ℕ) C Z r) 0).2]
  unfold real_place_factor Core.exi_102
  rw [measure_hom_of_singleton_bounds]

open Classical in
theorem mem_index_family_cases {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ paired_conjugates A₀ j scaled_pair_sum) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ scaled_pair_sum) := by
  unfold paired_conjugates at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem none_not_mem_indices {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (scaled_pair_sum : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ∉ paired_conjugates A₀ j scaled_pair_sum := fun h => by
  rcases mem_index_family_cases h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem right_not_mem_indices {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (h_inj_43 : .inr j ∉ A₀) (scaled_pair_sum : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ∉ paired_conjugates A₀ j scaled_pair_sum := fun h => by
  rcases mem_index_family_cases h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact h_inj_43 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end GaloisOrbits_2

end com_125.Field.Quantitative_1.GaloisInvariance
