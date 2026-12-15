module
public import P.LocalResidueDistanceBound_M84910

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

def change_modulus {representation_mem_of_pair : ℕ} (add_le_pow_add_succ : ℕ) (L : characteristic_locus → ZMod representation_mem_of_pair) : characteristic_locus → ZMod add_le_pow_add_succ := fun ω => ((L ω).val : ZMod add_le_pow_add_succ)

def finite_residue_map {representation_mem_of_pair : ℕ} (add_le_pow_add_succ v : ℕ) [NeZero v] (L : characteristic_locus → ZMod representation_mem_of_pair) : characteristic_locus → Fin v :=
  fun ω => ⟨((L ω).val / add_le_pow_add_succ) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem eq_of_mod_div_eq {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (add_le_pow_add_succ : ℕ) {x y : ZMod representation_mem_of_pair} (h1 : x.val % add_le_pow_add_succ = y.val % add_le_pow_add_succ)
    (h2 : x.val / add_le_pow_add_succ = y.val / add_le_pow_add_succ) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val add_le_pow_add_succ, ← Nat.mod_add_div y.val add_le_pow_add_succ, h1, h2])

theorem div_lt_of_lt_mul_2 {a add_le_pow_add_succ v : ℕ} (hlo_100 : 0 < add_le_pow_add_succ) (ha : a < add_le_pow_add_succ * v) : a / add_le_pow_add_succ < v :=
  (Nat.div_lt_iff_lt_mul hlo_100).2 (by rwa [mul_comm] at ha)

def zmod_equiv_residue_fin {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (add_le_pow_add_succ v : ℕ) [NeZero add_le_pow_add_succ] [NeZero v] (h : add_le_pow_add_succ * v = representation_mem_of_pair) :
    ZMod representation_mem_of_pair ≃ ZMod add_le_pow_add_succ × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod add_le_pow_add_succ), ⟨(x.val / add_le_pow_add_succ) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have hlo_100 : 0 < add_le_pow_add_succ := Nat.pos_of_ne_zero (NeZero.ne add_le_pow_add_succ)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h_loc_21736 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h_loc_21736
      rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul_2 hlo_100 (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (div_lt_of_lt_mul_2 hlo_100 (h ▸ ZMod.val_lt y))] at h2
      exact eq_of_mod_div_eq add_le_pow_add_succ h_loc_21736 h2, by simp [ZMod.card, h]⟩)

theorem uniform_linear_family_estimate {κ : Type} [Fintype κ] [DecidableEq κ] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (add_le_pow_add_succ v : κ → ℕ)
    [∀ k, NeZero (add_le_pow_add_succ k)] [∀ k, NeZero (v k)] (h : ∀ k, add_le_pow_add_succ k * v k = representation_mem_of_pair) (L : κ → characteristic_locus → ZMod representation_mem_of_pair)
    (hL : siegel_uniformization_1 fun ω k => L k ω) :
    siegel_uniformization_1 fun ω k => (change_modulus (add_le_pow_add_succ k) (L k) ω, finite_residue_map (add_le_pow_add_succ k) (v k) (L k) ω) := by
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hL (Equiv.piCongrRight fun k => zmod_equiv_residue_fin (add_le_pow_add_succ k) (v k) (h k))

theorem valuation_matrix_residue_condition {K : Type} [Field K] (W : NormalizedMeasureAction K) (P : ℕ) {representation_mem_of_pair add_le_pow_add_succ Ω v : ℕ} [NeZero add_le_pow_add_succ] [NeZero v]
    (hA : add_le_pow_add_succ * v = representation_mem_of_pair) (h_mem_2487 : Ω ∣ add_le_pow_add_succ) (h_ne_zero_348 : 0 < Ω) (L : characteristic_locus → ZMod representation_mem_of_pair) :
    witt_lift_matrix_condition W (fun ω => (((change_modulus add_le_pow_add_succ L ω).val : ZMod P), (change_modulus add_le_pow_add_succ L ω).val / Ω, finite_residue_map add_le_pow_add_succ v L ω)) =
      witt_lift_matrix_condition W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := h_mem_2487
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => div_lt_of_lt_mul_2 hpos (ZMod.val_lt _)
  have height_ratio_le : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ h_ne_zero_348]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, change_modulus, finite_residue_map, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, change_modulus, finite_residue_map, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [height_ratio_le (L ω).val, height_ratio_le (L ω').val, hc, hr]⟩

theorem valuation_matrix_fin_one {K : Type} [Field K] (W : NormalizedMeasureAction K) (P : ℕ) {representation_mem_of_pair Ω v' : ℕ} [NeZero representation_mem_of_pair]
    (hB : representation_mem_of_pair = Ω * v') (L : characteristic_locus → ZMod representation_mem_of_pair) :
    witt_lift_matrix_condition W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = witt_lift_matrix_condition W (residue_pair_1 P Ω v' L) := by
  subst hB
  have h_ne_zero_348 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have height_cons_one_le_sum : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => div_lt_of_lt_mul_2 h_ne_zero_348 (ZMod.val_lt _)
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' h
    simp only [residue_pair_1, exi_114, derivation_residue_set, exists_uniform_adjoint_residual_bound, change_modulus_1, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [residue_pair_1, exi_114, derivation_residue_set, exists_uniform_adjoint_residual_bound, change_modulus_1, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end com_125
