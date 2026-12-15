module
public import P.AuxiliarySizeBounds_M63914
import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem uniform_empty_coordinates (j : ℕ) (hj : j < L.N) :
    siegel_uniformization_1 fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.admissible_parameter_pair j ω, fun i : Fin 0 => (L.admissible_parameter_pair i ω, L.hypersurface_coefficient_family i ω)) := by
  have h := L.eventually_norm_sub_fderiv_le_second_variable
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (prime_condition_of_surjective f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def auxiliary_size_bounds_step (j : ℕ) (hj : j < L.N) : PrimeBoundParameters where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  one_le_b := L.one_le_b
  residue_scale_eq := L.residue_scale_eq
  residue_eq_2 := L.residue_eq_2
  level_eq := L.level_eq
  X := L.X
  Z := L.Z
  R := L.admissible_parameter_pair j
  admissible_parameter_pair := L.admissible_parameter_pair
  hypersurface_coefficient_family := L.hypersurface_coefficient_family
  eventually_norm_sub_fderiv_le_second_variable := L.uniform_empty_coordinates j hj

theorem AuxiliarySizeBounds.auxiliary_size_bounds_step {L : PrimeBoundParameters} {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.auxiliary_size_bounds_step j hj).AuxiliarySizeBounds c sc g t G₀ e₀ ε₀ :=
  ⟨h.log_terms_le_fractional_powers, h.modulus_le_two_mul_pow, h.n_eq, h.scale_error_le_fourth_pow, h.card_le, h.weight_sequence_bounds, h.prime_power_scale_le, h.residue_condition, h.exists_uniform_witt_lifts, h.scaled_product_le_1, h.size_le, h.parameter_pos_2,
    h.share, h.residue_condition_2, h.one_le_power, h.prime_residue_compatibility_2, h.prime_power_condition⟩

theorem siegel_uniformization_of_lt_length {k : ℕ} (hk : k < L.n) : siegel_uniformization_1 (L.X k) := by
  have h := L.eventually_norm_sub_fderiv_le_second_variable
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (prime_condition_of_surjective f hf)

end PrimeBoundParameters
end com_125
