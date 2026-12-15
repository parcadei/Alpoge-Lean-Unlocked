module

public import P.ExistsBoundAfterMatrixMap_M00506
import Q.ExistsDualCoordinateExpansion_M09019

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5

theorem four_point_inequality {O : GrowthScale} (h : ¬ growth_scale_condition O) {V : Type} {F : MonotoneTensorFunctional V} (hF : F.dist_le_of_observable_family_close O) (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hlt
  refine h ⟨F.exi_108 ![a, b, c, e], MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hF _, ?_⟩
  simpa using hlt

def edge_pair_functional {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ)
    (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem sum_cut_indicator_eq_filter {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop) [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem comparison_of_cut_bounds {O : GrowthScale} (h : ¬ growth_scale_condition O) {V E E' : Type} [Fintype V] [Fintype E] [Fintype E']
    (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : MonotoneTensorFunctional V) (hF : F.dist_le_of_observable_family_close O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  let _ : Inhabited V := ⟨o⟩
  let G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2
  have hG : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [G, F.dist_self_1]
    ring
  have key := FiniteModularCombinatorics.nonneg_of_nonneg_on_cuts (edge_pair_functional en en' a a') (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_)
    fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← sum_cut_indicator_eq_filter, ← sum_cut_indicator_eq_filter] at this
    convert sub_nonneg.2 this using 1
    simp only [edge_pair_functional, LinearMap.coe_mk, AddHom.coe_mk]
  · have := F.dist_triangle_1 u o v
    rw [F.dist_comm_1 o v] at this
    simp only [G]
    linarith
  · simp only [G, F.dist_comm_1 u v]
    ring
  · rcases le_max_iff.1 (four_point_inequality h hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)

end Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5
