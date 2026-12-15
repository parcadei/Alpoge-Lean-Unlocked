import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def automorphism_fixed_field (σ : Gal(L/K)) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers σ)

def automorphism_over_fixed_field (σ : Gal(L/K)) : Gal(L/automorphism_fixed_field σ) :=
  IntermediateField.fixingSubgroupEquiv (automorphism_fixed_field σ) ⟨σ, by
    rw [automorphism_fixed_field, IntermediateField.fixingSubgroup_fixedField]; exact Subgroup.mem_zpowers σ⟩

def restrict_height_one_prime (F : Type) [Field F] [NumberField F] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := Q.asIdeal.under (𝓞 F)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 F) Q.ne_bot

theorem galois_action_apply (σ : Gal(L/K)) (x : L) : automorphism_over_fixed_field σ x = σ x := by
  rfl

theorem card_galois_fixed_field_eq_order (σ : Gal(L/K)) : Nat.card Gal(L/automorphism_fixed_field σ) = orderOf σ := by
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (automorphism_fixed_field σ)).toEquiv]
  show Nat.card (IntermediateField.fixingSubgroup
    (IntermediateField.fixedField (Subgroup.zpowers σ))) = orderOf σ
  rw [IntermediateField.fixingSubgroup_fixedField, Nat.card_zpowers]

theorem finrank_fixed_field_eq_order (σ : Gal(L/K)) : Module.finrank (automorphism_fixed_field σ) L = orderOf σ := by
  rw [← IsGalois.card_aut_eq_finrank, card_galois_fixed_field_eq_order]

theorem fixed_field_galois_comm (σ : Gal(L/K)) : ∀ a b : Gal(L/automorphism_fixed_field σ), a * b = b * a := by
  intro a b
  have hE : (automorphism_fixed_field σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  apply (IntermediateField.fixingSubgroupEquiv (automorphism_fixed_field σ)).symm.injective
  rw [map_mul, map_mul]
  have hx := hE.le ((IntermediateField.fixingSubgroupEquiv (automorphism_fixed_field σ)).symm a).2
  have hy := hE.le ((IntermediateField.fixingSubgroupEquiv (automorphism_fixed_field σ)).symm b).2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, zpow_mul_comm]

theorem finrank_eq_fixed_mul_order (σ : Gal(L/K)) :
    Module.finrank ℚ L = Module.finrank ℚ (automorphism_fixed_field σ) * orderOf σ := by
  rw [← finrank_fixed_field_eq_order σ, Module.finrank_mul_finrank]

theorem group_weight_eq_inv_centralizer {G : Type} [Group G] [Finite G] (σ : G) :
    group_element_weight σ = 1 / (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) := by
  have h_loc_4613 : {τ | IsConj σ τ} = MulAction.orbit (ConjAct G) σ := by
    ext τ
    rw [Set.mem_ofPred_eq, ConjAct.mem_orbit_conjAct, isConj_comm]
  have hidx := MulAction.index_stabilizer (ConjAct G) σ
  have hmul := (MulAction.stabilizer (ConjAct G) σ).index_mul_card
  have hcard : Nat.card (MulAction.stabilizer (ConjAct G) σ) =
      Nat.card (Subgroup.centralizer ({σ} : Set G)) :=
    Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv (fun x => by
      rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, Subgroup.mem_centralizer_singleton_iff,
        mul_inv_eq_iff_eq_mul]
      rfl))
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have key : ((MulAction.orbit (ConjAct G) σ).ncard : ℝ) *
      (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) = (Nat.card G : ℝ) := by
    rw [← hidx, ← hcard, ← hG]
    exact_mod_cast hmul
  have hC : (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hne_106 : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold group_element_weight
  rw [h_loc_4613, div_eq_div_iff hne_106 hC, one_mul]
  exact key

theorem group_weight_of_commutative {G : Type} [Group G] [Finite G] (hab : ∀ a b : G, a * b = b * a)
    (σ : G) : group_element_weight σ = 1 / (Nat.card G : ℝ) := by
  have h_loc_4613 : {τ | IsConj σ τ} = {σ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc, hab c σ, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  unfold group_element_weight
  rw [h_loc_4613, Set.ncard_singleton, Nat.cast_one]

theorem order_dvd_card_centralizer {G : Type} [Group G] [Finite G] (σ : G) :
    orderOf σ ∣ Nat.card (Subgroup.centralizer ({σ} : Set G)) := by
  rw [← Nat.card_zpowers]
  apply Subgroup.card_dvd_of_le
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]

end

end is_admissible_shift
end Deduction_1
