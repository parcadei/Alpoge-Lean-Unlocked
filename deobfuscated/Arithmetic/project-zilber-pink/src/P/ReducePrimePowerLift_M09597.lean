module
public import P.ConeOfNonnegativeFamily_M90789
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def lift_residue_digit (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem first_digit_lift (t : ZMod p) (r : ZMod (p ^ n)) : admissible_ray_of_local_bounds p 0 (lift_residue_digit n t r) = t := by
  unfold lift_residue_digit
  rw [(base_residue_add_up n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold admissible_ray_of_local_bounds
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem reduce_prime_power_lift (t : ZMod p) (r : ZMod (p ^ n)) : reduce_prime_power p n (lift_residue_digit n t r) = r := by
  unfold lift_residue_digit
  rw [(base_residue_add_up n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold reduce_prime_power
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem prime_mul_eq_up_reduction (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (dist_le_of_rare_residue_error p n y) :=
  (up_reduce_eq_prime_mul n y).symm

theorem first_digit_unit_ne_zero (β : (ZMod (p ^ (n + 1)))ˣ) : admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (is_unit_iff_reduction_ne_zero _).1 β.isUnit

theorem residue_affine_combination (y : ZMod (p ^ (n + 1))) : y.val = (dist_le_of_rare_residue_error p n y).val + p ^ n * (admissible_ray_of_local_bounds p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold dist_le_of_rare_residue_error admissible_ray_of_local_bounds
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem eq_of_digits_eq {y y' : ZMod (p ^ (n + 1))} (h : dist_le_of_rare_residue_error p n y = dist_le_of_rare_residue_error p n y') (h' : admissible_ray_of_local_bounds p n y = admissible_ray_of_local_bounds p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [residue_affine_combination y, residue_affine_combination y', h, h']

variable {E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))}

theorem siegel_uniformization_rotate (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    siegel_uniformization_1 (exi_114 E₁ fun ω => lift_residue_digit n (admissible_ray_of_local_bounds p n (E₂ ω)) (dist_le_of_rare_residue_error p n (E₂ ω))) := by
  refine siegel_uniformization_1.siegel_uniformization_of_ker_eq hE fun ω ω' => ?_
  simp only [exi_114, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, eq_of_digits_eq ?_ ?_⟩
    · simpa [reduce_prime_power_lift] using congrArg (reduce_prime_power p n) h2
    · simpa [first_digit_lift] using congrArg (admissible_ray_of_local_bounds p 0) h2

theorem rare_residue_ray_composition (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : siegel_uniformization_1 (exi_114 (exi_114 E₁ (dist_le_of_rare_residue_error p n ∘ E₂)) (admissible_ray_of_local_bounds p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, dist_le_of_rare_residue_error p n x.2), admissible_ray_of_local_bounds p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (eq_of_digits_eq h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.ofBijective _ hb)

theorem uniform_unit_residue_pair (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    siegel_uniformization_1 (exi_114 (exi_114 (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * lift_residue_digit n (admissible_ray_of_local_bounds p n (E₂ ω)) (dist_le_of_rare_residue_error p n (E₂ ω))) (admissible_ray_of_local_bounds p n ∘ E₂)) (dist_le_of_rare_residue_error p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * lift_residue_digit n (admissible_ray_of_local_bounds p n x.2) (dist_le_of_rare_residue_error p n x.2),
        admissible_ray_of_local_bounds p n x.2), dist_le_of_rare_residue_error p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := eq_of_digits_eq h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.ofBijective _ hb)

theorem observable_linear_combination (β κ : ZMod (p ^ (n + 1))) :
    observable_relation (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (exi_114 E₁ (dist_le_of_rare_residue_error p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (dist_le_of_rare_residue_error p n y) := fun y => by
    rw [← prime_mul_eq_up_reduction]
    ring
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end com_125.PrimeMeasure_3
