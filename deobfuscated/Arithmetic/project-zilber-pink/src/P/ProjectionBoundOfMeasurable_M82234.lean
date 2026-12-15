module
public import P.PathSubspaceLeSup_M03426

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.Order
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem residue_comparison_of_measurable_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : InseparableResidueComparison p (com_125.mat_100 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨measurable_local_mean_transform hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [local_correction_apply, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (path_subspace_le_sup f μ).trans (hB μ)

theorem projection_bound_of_measurable {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) : nonnegative_function_family_bound n (pri_103 n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold pri_103; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold pri_103; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold pri_103; simp [show ¬ m < n by omega]

theorem is_unit_sub_distinct_lifts {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have h_loc_2541 : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have com_102 : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← h_loc_2541, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← com_102]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem projective_change_of_coordinates {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      projective_linear_combination E₁ E₂ w = fun ω => β * projective_cases E₁ E₂ v ω + χ * projective_linear_combination E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [projective_linear_combination, projective_cases]⟩
  · exact ⟨1, 0, by funext ω; simp [projective_linear_combination, projective_cases]⟩
  · have eva_108 : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(is_unit_sub_distinct_lifts (n := n) eva_108).unit, 1, ?_⟩
    funext ω
    simp only [projective_linear_combination, projective_cases, IsUnit.unit_spec]
    ring

end com_125.Cone.Order
