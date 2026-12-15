module
public import P.BilinearOperationBound_M26065
public import P.BallScaleLe_M13136
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.SiegelUniformizationCompEquiv_M37323
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureBounds
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem choose_coprime_prime_pow {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def coordinate_automorphism (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem uniformization_prime_power_transform {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : characteristic_locus → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) : siegel_uniformization_1 (residue_vector_transform k m E) := by
  have h1 := PrimeGrowthEstimates.uniformization_unit_prod hE
  have h2 := distinct_coordinate_moduli_aux (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (choose_coprime_prime_pow P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((coordinate_automorphism m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := Ari_102.number_field_zeta_condition.ResidueDistributions.siegel_uniformization_comp_equiv h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [residue_vector_transform, IsSaturated_1.fg_adjoin_and_is_transcendence_basis, hl, e, u, coordinate_automorphism, Equiv.uniqueProd]

theorem prime_power_observable_equiv {w : com_125.FlatUltrafilterModel} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (uniform_intermediate_valuation_condition_1 : m + k = r) (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ}
    (pairing_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => ultrafilter_prime_weight (w := w) n ϖ m k g f P (residue_vector_transform k m E)) := by
  subst uniform_intermediate_valuation_condition_1
  intro γ E hE
  exact PrimeGrowthEstimates.ultrafilter_prime_weight_equiv (w := w) n ϖ m k g pairing_neg_left P γ (residue_vector_transform k m E) (uniformization_prime_power_transform hP hE)

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureBounds
