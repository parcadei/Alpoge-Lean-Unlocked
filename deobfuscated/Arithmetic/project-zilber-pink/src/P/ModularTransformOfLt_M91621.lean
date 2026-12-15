module
public import P.MeasureOrLeAdd_M95603

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125.ResidueMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

def modular_coordinate_transform_1 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : characteristic_locus → ZMod r) (F : characteristic_locus → Γ) : characteristic_locus → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem modular_transform_of_lt {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : characteristic_locus → ZMod r} {F : characteristic_locus → Γ} {ω : characteristic_locus}
    (h : (X ω).val < s * u) : modular_coordinate_transform_1 s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [modular_coordinate_transform_1, h]

theorem depends_on_transform_union {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : characteristic_locus → ZMod r} {F : characteristic_locus → Γ}
    {I J : Finset prime_measure_index} (hX : DependsOn X (I : Set prime_measure_index)) (hF : DependsOn F (J : Set prime_measure_index)) :
    DependsOn (modular_coordinate_transform_1 s u ψ X F) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [modular_coordinate_transform_1, hx, hf]

theorem modular_transform_fiber {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (finite_family_of_valuation_bound : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : characteristic_locus → ZMod r} {F : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) (hF : siegel_uniformization_1 F) (h_loc_24831 : Indep X F) :
    siegel_uniformization_1 (modular_coordinate_transform_1 s u ψ X F) := by
  have hloc : Loc (exi_114 X F) := hX.1.exi_114 hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, wed_100, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.smooth_curve_pair_function fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [exi_114, Prod.mk.injEq] at h
    simp only [modular_coordinate_transform_1, h.1, h.2]
  obtain ⟨v₀, hv₀, h_arg_14019, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.smooth_curve_pair_function fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : thi_100 (fun ω => modular_coordinate_transform_1 s u ψ X F ω = c) =
      thi_100 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        thi_100 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← local_weight_disjoint_union hB fun ω h h' => by omega]
    apply frame_matrix_congr
    intro ω
    simp only [modular_coordinate_transform_1]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, h_arg_14019]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : thi_100 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [expect_shift_eq_interval_average hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact card_filter_mod_range hv₀
  have h2 : thi_100 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [independent_expectation_mul h_loc_24831 (fun x => s * u ≤ x.val) (· = c), uniform_tail_probability hX finite_family_of_valuation_bound, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub finite_family_of_valuation_bound]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end com_125.ResidueMeasures_2
