module
public import P.ExistsRightInverseMinorBound_M48473

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem terminal_residue_eq : L.exi_138 L.n = exists_uniform_adjoint_residual_bound L.Z := by
  simp [exi_138, recursive_residue_lift_1]

theorem successive_minor_residue_bound {k : ℕ} (hk : k < L.n) (ω : characteristic_locus) :
    L.exi_138 k ω = (((exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) * L.exi_138 (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [exi_138, h, recursive_residue_lift_1]
  rw [h']

theorem minor_coordinates_mem_interval {k : ℕ} (hk : k ≤ L.n) (ω : characteristic_locus) : 0 ≤ L.exi_138 k ω ∧ L.exi_138 k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.successive_minor_residue_bound h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.terminal_residue_eq]
    simp only [exists_uniform_adjoint_residual_bound, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem residue_lift_congr {j : ℕ} (hj : j ≤ L.n) {ω ω' : characteristic_locus}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (int_109 : L.Z ω = L.Z ω') :
    L.recursive_residue_lift_1 j ω = L.recursive_residue_lift_1 j ω' := by
  induction j with
  | zero => simp [recursive_residue_lift_1, exists_uniform_adjoint_residual_bound, int_109]
  | succ j ih =>
    simp only [recursive_residue_lift_1, exists_uniform_adjoint_residual_bound]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem small_at_top (top : characteristic_locus → ℤ) : L.small top L.n = top := by
  simp [small, backward_lift]

theorem top_residue_val (top : characteristic_locus → ℤ) {k : ℕ} (hk : k < L.n) (ω : characteristic_locus) :
    L.small top k ω =
      (((exists_uniform_adjoint_residual_bound (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.MonotoneOrbitBounds k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, backward_lift]
  rw [h']

theorem small_coordinates_bounds (top : characteristic_locus → ℤ) {k : ℕ} (hk : k < L.n) (ω : characteristic_locus) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.MonotoneOrbitBounds k := by
  rw [L.top_residue_val top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem root_mem_radix_range {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : characteristic_locus) :
    0 ≤ L.witt_root_polynomial_bounds c ω ∧ L.witt_root_polynomial_bounds c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ exists_uniform_adjoint_residual_bound L.R ω := Int.natCast_nonneg _
  have h1 : exists_uniform_adjoint_residual_bound L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [exists_uniform_adjoint_residual_bound]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [witt_root_polynomial_bounds] <;> omega

theorem backward_lift_congr_1 (top : characteristic_locus → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : characteristic_locus}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.backward_lift top j ω = L.backward_lift top j ω' := by
  induction j with
  | zero => simp [backward_lift, ht]
  | succ j ih =>
    simp only [backward_lift, exists_uniform_adjoint_residual_bound]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem tail_coordinates_joint_minor_bound {k : ℕ} (hk : k ≤ L.n) :
    observable_relation (L.exi_138 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.residue_lift_congr (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem tail_coordinates_joint_root_bound (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    observable_relation (L.small (L.witt_root_polynomial_bounds c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.backward_lift_congr_1 _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [witt_root_polynomial_bounds, exists_uniform_adjoint_residual_bound, hR]

def coordinate_switch {k : ℕ} (hk : k < L.n) :=
  fun ω : characteristic_locus => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))

theorem uniform_joint_orbit {k : ℕ} (hk : k < L.n) : siegel_uniformization_1 (exi_114 (L.X k) (L.coordinate_switch hk)) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv L.eventually_norm_sub_fderiv_le_second_variable
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem uniformization_of_lt {k : ℕ} (hk : k < L.n) : siegel_uniformization_1 (L.X k) := (uniform_pair_iff.1 (L.uniform_joint_orbit hk)).1

theorem indep_orbit_tail {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.coordinate_switch hk) :=
  (uniform_pair_iff.1 (L.uniform_joint_orbit hk)).2.2

theorem configuration_uniformization : siegel_uniformization_1 L.Z :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (uniform_pair_iff.1 L.eventually_norm_sub_fderiv_le_second_variable).2.1

theorem observable_relation_trans {Γ Δ Θ : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {C : characteristic_locus → Θ} (h : observable_relation A B) (h' : observable_relation B C) :
    observable_relation A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem tail_joint_uniformity {k : ℕ} (hk : k < L.n) :
    observable_relation (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.coordinate_switch hk) := by
  intro ω ω' h
  simp only [coordinate_switch, Prod.mk.injEq] at h
  obtain ⟨hX, int_109, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) int_109
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem tail_remainder_uniformity {k : ℕ} (hk : k < L.n) :
    observable_relation (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.coordinate_switch hk) := by
  intro ω ω' h
  simp only [coordinate_switch, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem successor_residue_coordinates {k : ℕ} (hk : k < L.n) : Indep (L.X k) (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) :=
  (L.indep_orbit_tail hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
    (observable_relation_trans (FiniteMeasureModels.observable_relation_comp_1 (L.exi_138 (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (observable_relation_trans (L.tail_coordinates_joint_minor_bound (by omega)) (L.tail_joint_uniformity hk)))

theorem indep_next_small (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.witt_root_polynomial_bounds c) (k + 1)) :=
  (L.indep_orbit_tail hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
    (observable_relation_trans (L.tail_coordinates_joint_root_bound c (by omega)) (L.tail_remainder_uniformity hk))

theorem directional_succ_mul {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem orbit_bound_eq_mul (k : ℕ) : L.MonotoneOrbitBounds k = L.u * L.M (k + 1) := by
  simp only [MonotoneOrbitBounds, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem step_dvd_orbit_bound (k : ℕ) : L.s ∣ L.MonotoneOrbitBounds k := by
  simp only [s, MonotoneOrbitBounds]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.residue_eq_2
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end PrimeBoundParameters
end com_125
