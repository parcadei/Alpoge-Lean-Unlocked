module
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.DistLeOfRareResidueError_M93241
public import P.EventFunctionalMono_M01722
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeReduction_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

def zmod_product_equiv (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem modulus_split_fst (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (zmod_product_equiv a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem exists_modular_event_approximation {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : characteristic_locus → ZMod ((P : ℕ) ^ m)} (hE : modular_event_bound τ E (exists_uniform_adjoint_residual_bound X)) :
    ∃ E' : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (exists_uniform_adjoint_residual_bound X) ∧
      ∀ ω, dist_le_of_rare_residue_error (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := zmod_product_equiv ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ n) hX
  let R : characteristic_locus → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : characteristic_locus → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have h_loc_21213 : siegel_uniformization_1 (exi_114 R U) := FiniteMeasureModels.siegel_uniformization_comp_equiv hH.1 e
  obtain ⟨hR, hU, h_arg_12511⟩ := uniform_pair_iff.1 h_loc_21213
  have h_loc_24415 : ∀ ω, R ω = dist_le_of_rare_residue_error (P : ℕ) m (H ω) := fun ω => modulus_split_fst _ _ _ hN (H ω)
  have h_loc_17967 : modular_event_bound ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (exists_uniform_adjoint_residual_bound X) := by
    refine ⟨hR, le_trans (ResidueSums.event_functional_mono (B := fun ω => H ω ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [h_loc_24415, hc]
    exact reduce_nat_cast_prime_power hmn (exists_uniform_adjoint_residual_bound X ω)
  have h_loc_3017 := modular_event_bound.approximation_disagreement_bound hE h_loc_17967
  have h_loc_7031 : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      thi_100 (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), thi_100 fun ω => (E ω, c) ∈ A) + thi_100 (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : thi_100 (fun ω => (E ω, U ω) ∈ A) ≤ thi_100 (fun ω => (R ω, U ω) ∈ A) + thi_100 (fun ω => E ω ≠ R ω) :=
      ResidueSums.measure_le_add_of_cover fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : thi_100 (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), thi_100 fun ω => (R ω, c) ∈ A :=
      ResidueSums.expectation_eq_average_constant hU h_arg_12511.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), thi_100 (fun ω => (R ω, c) ∈ A) = thi_100 (fun ω => (E ω, c) ∈ A) :=
      fun c => (ResidueSums.event_measure_eq_average hR (fun r => (r, c) ∈ A)).trans
        (ResidueSums.event_measure_eq_average hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, h_loc_16229⟩ := ResidueSums.exists_exceptional_set_of_average_bound (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 h_loc_7031
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have shifted_commutator_sandwich_eq_zero : thi_100 (fun ω => e.symm (E ω, D ω) ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) ω) ≤
        thi_100 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + thi_100 (fun ω => H ω ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) ω) :=
      ResidueSums.measure_le_add_of_cover fun ω hB hC eva_108 => by
        push_neg at hB hC
        apply eva_108
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have mul_106 : thi_100 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ thi_100 (fun ω => E ω ≠ R ω) + thi_100 (fun ω => D ω ≠ U ω) :=
      ResidueSums.measure_le_add_of_cover fun ω hB hC h => h.elim hB hC
    refine le_trans shifted_commutator_sandwich_eq_zero ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [modulus_split_fst] at h
    exact h

end ExtendedRiemannHypothesis_1.PrimeReduction_2
