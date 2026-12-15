module

public import P.LieEquationLinearCombination_M28268
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.HomogeneousMonomialCircuit_M94873
public import P.MatrixFamilyPairingComm_M10674
public import P.FgAdjoinAndIsTranscendenceBasis_M91256
public import P.ExistsSimultaneousValuationWitness_M95214
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace modular_prime_condition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem cone_sum_compatibility {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.exists_finite_bihomogeneous_relations n E) x) (hx' : Cone (S.exists_finite_bihomogeneous_relations n E) x') (hy : Cone (S.exists_finite_bihomogeneous_relations n E') y)
    (hy' : Cone (S.exists_finite_bihomogeneous_relations n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  have sub := (S.cone_additive_and_bounded h₁).2
  have sub' := (S.cone_additive_and_bounded h₂).2
  exact (polar_cone_of_indep ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem homogeneous_circuit_transfer (hγ : InseparableResidueComparison p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b)) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n a') (S.exists_branched_fibers_and_pullback γ n b')) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (S.exists_branched_fibers_and_pullback γ n (a + a')) (S.exists_branched_fibers_and_pullback γ n (b + b')) := fun E E' hE => by
  have hle_121 := PrimeResidueMeasures.uniformization_shear_1 hE κ
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 hle_121).1
  have m := fun {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) => S.shifted_point_mem_ball hγ hE
  rw [S.pullback_preserves_addition hγ h₃, S.pullback_preserves_addition hγ h₁, S.pullback_preserves_addition hγ h₂, cone_sum_compatibility S hle_121 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    cone_sum_compatibility S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem shifted_character_comparison (hγ : InseparableResidueComparison p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, norm_kronecker_eq_mul a (k + i) ≤ norm_kronecker_eq_mul b k) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b) := by
  have single : ∀ (j : Fin n) t E, siegel_uniformization_1 E →
      S.exists_branched_fibers_and_pullback γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.pullback_of_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine PrimeResidueMeasures.coordinate_pair_induction (ι := Unit) i
    (P := fun A B => PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.exists_branched_fibers_and_pullback γ n fun k => A ((), k))
      (S.exists_branched_fibers_and_pullback γ n fun k => B ((), k)))
    (fun A B A' B' s s' => homogeneous_circuit_transfer S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.eq_zero_of_vanishes_on_real γ _).trans (S.eq_zero_of_vanishes_on_real γ _).symm)
  · have gen := (S.prime_power_mul_circuit hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.residue_sum_zero_index hγ hE]
    exact (S.eq_zero_of_vanishes_on_real γ E).trans (MetricCone.smul_zero_1 t).symm
  · exact ((S.prime_power_mul_circuit hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem fiber_character_sum_identity (hγ : InseparableResidueComparison p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.exists_simultaneous_valuation_witness γ n E a = (S.exists_branched_fibers_and_pullback γ n (fun j => a (α, j)) (E α) ⊞₂ S.exists_branched_fibers_and_pullback γ n (fun j => a (β, j)) (E β)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase β) fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_additive_pairing_cone_2 hE
  flat.sum_eq_pair_add_sum_erase (u := fun δ => S.exists_branched_fibers_and_pullback γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.shifted_point_mem_ball hγ ((joint_iff_marginals_and_independence.1 hE).1 δ) _)

end modular_prime_condition

theorem modular_prime_property : modular_prime_condition := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := residue_comparison_of_measurable_subset (p := p) hU.measurableSet hI
  have valuation_of_transcendence_basis : siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using PrimeResidueMeasures.siegel_uniformization_update hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [modular_prime_condition.fiber_character_sum_identity S hγ valuation_of_transcendence_basis e, modular_prime_condition.fiber_character_sum_identity S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, modular_prime_condition.shifted_character_comparison S hγ i χ hl _ _ (PrimeResidueMeasures.uniformization_pair_of_ne hE e)]
  refine congrArg _ (finset_sum_character_congr_1 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
