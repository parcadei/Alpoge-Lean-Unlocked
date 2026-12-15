module

public import P.BasedComparisonFamily_M86498
public import P.ExistsUniformTraceBound_M43126

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily IntervalIntegralPositivity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

def con_101 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem power_series_small_range {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : SmallRangeSequence n (con_101 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .bounded_size_of_computable_majorant (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold con_101
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : EquivariantVectorCovectorFamily a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, SmallRangeSequence n φ → theta_transformation_law (J.I φ) X
  place_outside : (J.I fun _ => 1).equivariant_pair_condition
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (con_101 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (con_101 p t)) ((p * t).toNNReal • X)

theorem BasedComparisonFamily.exists_embedding_adjoin_simple [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X P₀ : EquivariantVectorCovectorFamily a} {lo : ℝ} {D : Set ℝ}
    (R₀ : BasedComparisonFamily X P₀ lo D) (hD : Dense D) (hP : P₀.equivariant_pair_condition) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_universal_witt_pair hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => has_line_deriv_at_pairing (R.E t) (R.E t), fun s t h => R.self_pairing_mono trivial trivial h, hR⟩
  have hG : ∀ t, G t = has_line_deriv_at_pairing (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = has_line_deriv_at_pairing P₀ P₀ := fun t h => pairing_congr (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (has_line_deriv_at_pairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, blo_104, h_mem_999⟩ := exists_integral_of_interval_pairing (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.ske_100 s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (self_pairing_nonneg _)]
  have a₁ : SmallRangeSequence G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, SmallRangeSequence G.measure ((Iic t).indicator 1) := fun t => a₁.ind_100 measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine eqv_trans (J.map_sub_sum_zsmul (aI (p * lo)) a₁ ?_) (eqv_trans (blo_104 _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (con_101 p t)) := fun t => by
    have h₂ := J.integral_relation_of_ae_add a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (power_series_small_range (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [con_101, hx, NNReal.coe_sub hp])
    have h₃ := J.frame_smul_equiv ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact scalar_retraction_unique_up_to_equiv (R.sum t trivial) (scalar_retraction_family_congr h₂ h₁ (eqv_trans h₃ (frame_smul_equiv (blo_104 t) _)) (valuation_transfer_equiv_refl _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => h_mem_999 X (fun t => R.base t trivial) _ hφ
           place_outside := hP.congr hM (eqv_symm h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (valuation_transfer_equiv_refl _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (valuation_transfer_equiv_refl _) }⟩

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
