module
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.PrimePowerSumEqSumComponents_M87564
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.GlobalVolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def split_two_coordinates_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem apply_split_coordinates {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (split_two_coordinates_equiv f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def prime_power_coordinate_hom (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n c₁ : ℕ) :
    mem_of_coordinate_extension w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.prime_power_reduction P hP (n + 1) (w.is_transcendence_basis_sum_elim β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem residue_lift_succ_bound (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n c₁ : ℕ) [NeZero c₁]
    (x : mem_of_coordinate_extension w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    prime_power_coordinate_hom w β hP n c₁ x = w.pow_100 P (n + 1) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.prime_power_sum_eq_sum_components hP]
  simp only [prime_power_coordinate_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, exists_uniform_adjoint_residual_bound, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem surjective_of_det_one (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (prime_power_coordinate_hom w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) (c₁ * (P : ℕ) ^ (n + 1)) (t - exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) = 0 := by
    have := map_sub (coordinate_extension_add_hom (w.is_transcendence_basis_sum_elim β) (c₁ * (P : ℕ) ^ (n + 1))) t (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x)
    rw [coordinates_eq_basis_mod, coordinates_eq_basis_mod, coordinates_eq_basis_mod, basis_coordinates_mod_lift_1] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((coordinates_mod_eq_zero_iff _ _ _).1 h0)
  have hQ : w.pow_100 P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.residue_map_nat_cast hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.pow_100 P (n + 1) t = a := by
    rw [w.residue_map_nat_cast hP, ZMod.natCast_zmod_val]
  have hd : w.pow_100 P (n + 1) (t - exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) = 0 := by
    rw [← hs, w.reduce_matrix_mul_1 hP, hQ, mul_zero]
  rw [residue_lift_succ_bound, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem exists_uniform_indep_residue_pair (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (exists_weight_space_decomposition : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ mem_of_coordinate_extension w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.pow_100 P (n + 1) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (exists_weight_space_decomposition (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(prime_power_coordinate_hom w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    split_two_coordinates_equiv _ (surjective_of_det_one w β hP n c₁), fun a r => ?_⟩
  rw [← residue_lift_succ_bound w β hP n c₁]
  exact apply_split_coordinates _ _ a r

end com_125.Field.Quantitative_1.GlobalVolume
