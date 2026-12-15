module
public import P.ChangeModulus_M63690
public import P.DirectionalDifferenceMeasureEstimate_M67958
public import P.CharacteristicFamilyPostcomp_M47067

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

def residue_digit_family {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance fintype_residue_sum_family {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (residue_digit_family P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def augmented_residue_family {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, characteristic_locus → ZMod (q α))
    (DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P) : ∀ i, characteristic_locus → residue_digit_family P n v i
  | .inl (k, α) => fun ω => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + DifferentialHeightData ω k α
  | .inr α => change_modulus_1 (Ω α) (v α) (X α)

theorem siegel_uniformization_change_modulus {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (change_modulus_1 Ω v X) := by
  show siegel_uniformization_1 ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (padic_coefficient_div_cast hq)

theorem uniformization_change_modulus {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω) :
    siegel_uniformization_1 fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω := by
  show siegel_uniformization_1 ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (padic_coefficient_pi (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => padic_coefficient_div_cast (hq α))

theorem residue_disagreement_bound_1 {q P : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {matrix_pair_compatible_1 : characteristic_locus → ℤ}
    (hW : ∀ ω, 0 ≤ matrix_pair_compatible_1 ω ∧ matrix_pair_compatible_1 ω < P) :
    thi_100 (fun ω => derivation_residue_set P (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X matrix_pair_compatible_1)) ω ≠ derivation_residue_set P (exists_uniform_adjoint_residual_bound X) ω + (matrix_pair_compatible_1 ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → derivation_residue_set P (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X matrix_pair_compatible_1)) ω = derivation_residue_set P (exists_uniform_adjoint_residual_bound X) ω + (matrix_pair_compatible_1 ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have com_102 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, hw, com_102]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc thi_100 (fun ω => derivation_residue_set P (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X matrix_pair_compatible_1)) ω ≠ derivation_residue_set P (exists_uniform_adjoint_residual_bound X) ω + (matrix_pair_compatible_1 ω : ZMod P))
      ≤ thi_100 (fun ω => q < (X ω).val + P) := ResidueSums.event_functional_mono fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), thi_100 (fun ω => X ω = c) := by
        convert frame_predicate_rename hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem independent_frame_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω) {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) DifferentialHeightData) (k : Fin n) :
    ∃ g : residue_coordinate_space, (∀ α, prime_power_lift_condition_reindex g (X α) = valuation_of_directional_difference (X α) fun ω => ((DifferentialHeightData ω k α).val : ℤ)) ∧ prime_power_lift_condition_reindex g DifferentialHeightData = DifferentialHeightData := by
  obtain ⟨g, hg1, hg2⟩ := exists_reindex_of_indep hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem trace_uniformization_consequence {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, characteristic_locus → ZMod (q α)} {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P}
    (h : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) : joint_observable_condition fun α => exi_114 (X α) fun ω k => DifferentialHeightData ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : siegel_uniformization_1 fun ω α => (X α ω, fun k => DifferentialHeightData ω k α) := siegel_uniformization_comp_equiv h e
  exact (joint_iff_marginals_and_independence.mp hu).2

theorem residue_change_modulus {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω) :
    joint_observable_condition fun α => exi_114 (derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)) := by
  exact characteristic_family_postcomp (joint_iff_marginals_and_independence.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem residue_digit_uniformization {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, characteristic_locus → ZMod (q α)}
    {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) :
    joint_observable_condition (augmented_residue_family P n Ω v X DifferentialHeightData) ∧ (∀ k α, siegel_uniformization_1 (augmented_residue_family P n Ω v X DifferentialHeightData (.inl (k, α)))) ∧
      ∀ α, siegel_uniformization_1 (augmented_residue_family P n Ω v X DifferentialHeightData (.inr α)) := by
  have h_loc_20584 : siegel_uniformization_1 fun ω α => X α ω := siegel_uniformization_fst_of_prod_1 h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) fun ω k α => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + DifferentialHeightData ω k α) := siegel_uniformization_comp_equiv h S
  obtain ⟨-, hU, h_loc_10636⟩ := uniform_pair_iff.mp h1
  have hD := uniformization_change_modulus hq h_loc_20584
  have h_loc_21693 : Indep (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)
      (fun ω k α => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + DifferentialHeightData ω k α) :=
    h_loc_10636.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [change_modulus_1, hα]) (random_variable_relation_refl _)
  have h2 := uniform_pair_iff.mpr ⟨hD, hU, h_loc_21693⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, residue_digit_family P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := siegel_uniformization_comp_equiv h2 R
  have e : (fun ω i => augmented_residue_family P n Ω v X DifferentialHeightData i ω) = fun ω => R (exi_114 (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)
      (fun ω k α => derivation_residue_set P (exists_uniform_adjoint_residual_bound (X α)) ω + DifferentialHeightData ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : siegel_uniformization_1 fun ω i => augmented_residue_family P n Ω v X DifferentialHeightData i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := joint_iff_marginals_and_independence.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem joint_observable_condition.joint_observable_of_related {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} {Y : ∀ α, characteristic_locus → Δ α}
    (h : joint_observable_condition Z) (hY : ∀ α, observable_relation (Y α) (Z α)) : joint_observable_condition Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_reindex_disjoint_dependencies
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).smooth_curve_pair_function (hY α)
  have h1 : joint_observable_condition fun α => prime_power_lift_condition_reindex g (Y α) := by
    refine independent_of_disjoint_dependencies (I := I) (fun α => ?_) hd
    exact depends_on_of_observable (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have exi_115 : Loc fun ω => ∀ α, Y α ω = c α := (Loc.wei_100 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, prime_power_lift_condition_reindex g (Y α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => ∀ α, Y α ω = c α) from rfl,
    frame_matrix_reindex_eq g exi_115] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => prime_power_lift_condition_reindex g (Y α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => Y α ω = c α) from rfl]
  exact frame_matrix_reindex_eq g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem entropy_le_log_card_of_loc {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_restriction hI]
  exact complex_function_condition_2.entropy_le_log_card_of_loc _

theorem log_prime_pairing_lower {K : Type} [Field K] (W : NormalizedMeasureAction K) {P n : ℕ} [NeZero P] {BoundedLatticePairs : characteristic_locus → Fin n → ZMod P}
    (hW : siegel_uniformization_1 BoundedLatticePairs) {E : characteristic_locus → ZMod P} (hE : Loc E) (hi : Indep BoundedLatticePairs E) :
    ((n : ℝ) - 2) * Real.log P ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W BoundedLatticePairs) (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) := by
  have h_le_110 : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have h_mem_1021 : siegel_uniformization_1 fun ω k => E ω + BoundedLatticePairs ω k := (Indep.finite_polynomial_system_estimate hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have residue_constant_3 : Loc BoundedLatticePairs := hW.1
  have h_loc_10063 : Loc fun ω k => E ω + BoundedLatticePairs ω k := h_mem_1021.1
  have h_le_4621 : H BoundedLatticePairs = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have h_loc_2757 : H (fun ω k => E ω + BoundedLatticePairs ω k) = n * Real.log P := by rw [h_mem_1021.H]; simp [Real.log_pow]
  have h_loc_20581 : H E ≤ Real.log P := by simpa [ZMod.card] using entropy_le_log_card_of_loc hE
  have hHp : H (exi_114 BoundedLatticePairs fun ω k => E ω + BoundedLatticePairs ω k) ≤ n * Real.log P + Real.log P := by
    calc H (exi_114 BoundedLatticePairs fun ω k => E ω + BoundedLatticePairs ω k) ≤ H (exi_114 BoundedLatticePairs E) :=
          entropy_le_of_observable (residue_constant_3.exi_114 hE) (fun ω ω' hω => by
            simp only [exi_114, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H BoundedLatticePairs + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [h_le_4621]; linarith
  have hd := prime_power_shift_estimate (W := W) residue_constant_3 h_loc_10063
  have has_deriv_at_linear_mul_difference : dist (witt_lift_matrix_condition W BoundedLatticePairs) (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (exi_114 BoundedLatticePairs fun ω k => E ω + BoundedLatticePairs ω k) - H (fun ω k => E ω + BoundedLatticePairs ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (exi_114 BoundedLatticePairs fun ω k => E ω + BoundedLatticePairs ω k) - H BoundedLatticePairs ≤ Real.log P by linarith)
    linarith
  have hsq : dist (witt_lift_matrix_condition W BoundedLatticePairs) (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg has_deriv_at_linear_mul_difference 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt h_le_110]; ring
  have hip : matrix_family_bilinear_form (witt_lift_matrix_condition W BoundedLatticePairs) (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) = (isi_100 (witt_lift_matrix_condition W BoundedLatticePairs) ^ 2 +
      isi_100 (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) ^ 2 - dist (witt_lift_matrix_condition W BoundedLatticePairs) (witt_lift_matrix_condition W fun ω k => E ω + BoundedLatticePairs ω k) ^ 2) / 2 := rfl
  rw [hip, local_value_sq_eq residue_constant_3, local_value_sq_eq h_loc_10063, h_le_4621, h_loc_2757]
  linarith

end com_125
