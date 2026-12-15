module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
namespace NumberFieldResidues_1
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem repr_nat_cast_mul (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem basis_repr_equiv_fun_symm (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem basis_coordinates_roundtrip {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q t) = t := by
  apply b.repr.injective
  ext j
  rw [repr_lift_apply b]
  simp only [basis_coordinates_mod]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem residual_bound_coordinate {q m : ℕ} (x : mem_of_coordinate_extension D q) (j : D) :
    basis_coordinates_mod b m (exists_uniform_adjoint_residual_bound b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [basis_coordinates_mod]
  rw [repr_lift_apply b, Int.cast_natCast]

variable {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem terminal_residue_eq (ω : characteristic_locus) : G.exi_138 G.n ω = exists_uniform_adjoint_residual_bound b (G.Z ω) := by
  simp [IntegralBasisPrimeParameters.exi_138, IntegralBasisPrimeParameters.recursive_residue_lift_1]

theorem successive_minor_residue_bound {k : ℕ} (hk : k < G.n) (ω : characteristic_locus) :
    G.exi_138 k ω = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M k) (exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) * G.exi_138 (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [IntegralBasisPrimeParameters.exi_138, h, IntegralBasisPrimeParameters.recursive_residue_lift_1]
  rw [h']

theorem small_at_top (top : characteristic_locus → 𝓞 L) : G.small top G.n = top := by
  simp [IntegralBasisPrimeParameters.small, IntegralBasisPrimeParameters.backward_lift]

theorem top_residue_val (top : characteristic_locus → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : characteristic_locus) :
    G.small top k ω = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds k) (exists_uniform_adjoint_residual_bound b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [IntegralBasisPrimeParameters.small, h, IntegralBasisPrimeParameters.backward_lift]
  rw [h']

theorem terminal_modulus_eq_base : G.M G.n = G.B₀ := by
  simp [IntegralBasisPrimeParameters.M]

theorem directional_succ_mul {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [IntegralBasisPrimeParameters.M, IntegralBasisPrimeParameters.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem orbit_bound_eq_mul (k : ℕ) : G.MonotoneOrbitBounds k = G.u * G.M (k + 1) := by
  simp only [IntegralBasisPrimeParameters.MonotoneOrbitBounds, IntegralBasisPrimeParameters.M, IntegralBasisPrimeParameters.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem orbit_bound_succ {k : ℕ} (hk : k + 1 < G.n) : G.MonotoneOrbitBounds k = G.s * G.MonotoneOrbitBounds (k + 1) := by
  simp only [IntegralBasisPrimeParameters.MonotoneOrbitBounds, IntegralBasisPrimeParameters.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem orbit_bound_last {k : ℕ} (hk : k + 1 = G.n) : G.MonotoneOrbitBounds k = G.u * G.B₀ := by
  simp only [IntegralBasisPrimeParameters.MonotoneOrbitBounds, IntegralBasisPrimeParameters.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem int_cast_scale_factorization : G.s = G.u * G.u := by
  simp only [IntegralBasisPrimeParameters.s, IntegralBasisPrimeParameters.u]
  ring

theorem unit_factor_dvd_modulus (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.prime_pow_dvd _

theorem step_dvd_orbit_bound (k : ℕ) : G.s ∣ G.MonotoneOrbitBounds k := by
  rw [orbit_bound_eq_mul G k, int_cast_scale_factorization G]
  exact mul_dvd_mul_left _ (unit_factor_dvd_modulus G _)

theorem u_pos : 0 < G.u := pow_pos G.q₀.2.pos _

theorem scale_pos_1 : 0 < G.s := pow_pos G.q₀.2.pos _

theorem minor_coordinates_mem_interval {k : ℕ} (hk : k ≤ G.n) (ω : characteristic_locus) (j : D) :
    0 ≤ b.repr (G.exi_138 k ω) j ∧ b.repr (G.exi_138 k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [successive_minor_residue_bound G h ω, repr_lift_apply b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [terminal_residue_eq G ω, repr_lift_apply b, terminal_modulus_eq_base G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem modular_coordinates_recover_minor {k : ℕ} (hk : k ≤ G.n) (ω : characteristic_locus) : exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M k) (G.exi_138 k ω)) = G.exi_138 k ω :=
  basis_coordinates_roundtrip fun j => minor_coordinates_mem_interval G hk ω j

theorem modular_coordinate_val_eq {k : ℕ} (hk : k ≤ G.n) (ω : characteristic_locus) (j : D) :
    b.repr (G.exi_138 k ω) j = ((basis_coordinates_mod b (G.M k) (G.exi_138 k ω) j).val : ℤ) := by
  conv_lhs => rw [← modular_coordinates_recover_minor G hk ω]
  rw [repr_lift_apply b]

theorem small_coordinates_bounds (top : characteristic_locus → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : characteristic_locus) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.MonotoneOrbitBounds k := by
  rw [top_residue_val G top hk ω, repr_lift_apply b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem residue_lift_congr {j : ℕ} (hj : j ≤ G.n) {ω ω' : characteristic_locus}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (int_109 : G.Z ω = G.Z ω') :
    G.recursive_residue_lift_1 j ω = G.recursive_residue_lift_1 j ω' := by
  induction j with
  | zero => simp [IntegralBasisPrimeParameters.recursive_residue_lift_1, int_109]
  | succ j ih =>
    simp only [IntegralBasisPrimeParameters.recursive_residue_lift_1]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem backward_lift_congr_1 (top : characteristic_locus → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : characteristic_locus}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.backward_lift top j ω = G.backward_lift top j ω' := by
  induction j with
  | zero => simp [IntegralBasisPrimeParameters.backward_lift, ht]
  | succ j ih =>
    simp only [IntegralBasisPrimeParameters.backward_lift]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem observable_tail_relation {k : ℕ} (hk : k ≤ G.n) :
    observable_relation (G.exi_138 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact residue_lift_congr G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem small_observable_relation (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    observable_relation (G.small (G.witt_root_polynomial_bounds c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine backward_lift_congr_1 G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [IntegralBasisPrimeParameters.witt_root_polynomial_bounds, hR]

def coordinate_switch {k : ℕ} (hk : k < G.n) :=
  fun ω : characteristic_locus => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))

theorem uniform_joint_orbit {k : ℕ} (hk : k < G.n) : siegel_uniformization_1 (exi_114 (G.X k) (coordinate_switch G hk)) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem uniformization_of_lt {k : ℕ} (hk : k < G.n) : siegel_uniformization_1 (G.X k) := (uniform_pair_iff.1 (uniform_joint_orbit G hk)).1

theorem indep_orbit_tail {k : ℕ} (hk : k < G.n) : Indep (G.X k) (coordinate_switch G hk) :=
  (uniform_pair_iff.1 (uniform_joint_orbit G hk)).2.2

theorem configuration_uniformization : siegel_uniformization_1 G.Z :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (uniform_pair_iff.1 G.eventually_norm_sub_fderiv_le_second_variable).2.1

theorem remainder_uniformization : siegel_uniformization_1 G.R :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right (uniform_pair_iff.1 G.eventually_norm_sub_fderiv_le_second_variable).2.1)

theorem observable_relation_trans {Γ Δ Θ : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {C : characteristic_locus → Θ} (h : observable_relation A B) (h' : observable_relation B C) :
    observable_relation A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem tail_joint_uniformity {k : ℕ} (hk : k < G.n) :
    observable_relation (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (coordinate_switch G hk) := by
  intro ω ω' h
  simp only [coordinate_switch, Prod.mk.injEq] at h
  obtain ⟨hX, int_109, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) int_109
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem tail_remainder_uniformity {k : ℕ} (hk : k < G.n) :
    observable_relation (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (coordinate_switch G hk) := by
  intro ω ω' h
  simp only [coordinate_switch, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem successor_residue_coordinates {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω)) :=
  (indep_orbit_tail G hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
    (observable_relation_trans (FiniteMeasureModels.observable_relation_comp_1 (G.exi_138 (k + 1)) (basis_coordinates_mod b (G.M (k + 1))))
      (observable_relation_trans (observable_tail_relation G (by omega)) (tail_joint_uniformity G hk)))

theorem indep_next_small (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.witt_root_polynomial_bounds c₀) (k + 1)) :=
  (indep_orbit_tail G hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
    (observable_relation_trans (small_observable_relation G c₀ (by omega)) (tail_remainder_uniformity G hk))

end NumberFieldResidues_1
end IntegralBasisPrimeParameters
end com_125.Field
