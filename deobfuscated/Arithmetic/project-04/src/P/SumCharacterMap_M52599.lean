module

public import P.SquareCornerBounds_M41576
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 PrimeLocalAnalysis
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ τ : Type}

namespace MetricCone.AdditivePairingCone
variable {𝒦 : Set X} (h : AdditivePairingCone 𝒦)
include h
theorem sum_character_congr {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (wed_100 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, matrix_family_bilinear_form z (u i) = ∑ i ∈ t, matrix_family_bilinear_form z (v i)) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum t v :=
  h.ext (h.finset_sum_mem_cone hu) (h.finset_sum_mem_cone wed_100) fun z hz => by rw [h.sum_bilinear_form_le hz hu, h.sum_bilinear_form_le hz wed_100, e z hz]
theorem character_sum_comm {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum s fun i => prime_power_fiber_scaling_finset_sum t fun k => u i k) = prime_power_fiber_scaling_finset_sum t fun k => prime_power_fiber_scaling_finset_sum s fun i => u i k := by
  refine h.sum_character_congr (fun i hi => h.finset_sum_mem_cone (hu i hi)) (fun k hk => h.finset_sum_mem_cone fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.sum_bilinear_form_le hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.sum_bilinear_form_le hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem disjoint_union_character [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (s ∪ t) u = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finset_sum_mem_cone hu) (h.box _ (h.finset_sum_mem_cone hs) _ (h.finset_sum_mem_cone ht)) fun z hz => ?_
  rw [h.add _ (h.finset_sum_mem_cone hs) _ (h.finset_sum_mem_cone ht) _ hz, h.sum_bilinear_form_le hz hu, h.sum_bilinear_form_le hz hs, h.sum_bilinear_form_le hz ht,
    Finset.sum_union hd]
theorem sum_character_map (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (t.map f) u = prime_power_fiber_scaling_finset_sum t fun i => u (f i) :=
  h.sum_character_congr (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => matrix_family_bilinear_form z (u i)
theorem exists_compatible_parameter_fibers {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (wed_100 : ∀ i ∈ t, v i ∈ 𝒦) : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum t v) = ∑ i ∈ s, ∑ k ∈ t, matrix_family_bilinear_form (u i) (v k) := by
  rw [matrix_family_pairing_comm, h.sum_bilinear_form_le (h.finset_sum_mem_cone wed_100) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [matrix_family_pairing_comm, h.sum_bilinear_form_le (hu i hi) wed_100]
end MetricCone.AdditivePairingCone

namespace PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K}
theorem sum_character_const (s : Finset σ) (x : M.F) : (prime_power_fiber_scaling_finset_sum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := additive_pairing_cone_pair x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.finset_sum_mem_cone fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.sum_bilinear_form_le hz fun _ _ => mem, matrix_family_bilinear_form_smul_right]
  simp
theorem sum_univ_fin_two (u : Fin 2 → M.F) : prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := additive_pairing_cone_pair (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.finset_sum_mem_cone mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.sum_bilinear_form_le hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end PrimeLocalAnalysis

end Ari_102
