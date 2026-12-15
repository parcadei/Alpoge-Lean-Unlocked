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
theorem power_series_small_range {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : SmallRangeSequence n (con_101 p t) :=
  SmallRangeSequence.bounded_size_of_computable_majorant (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold con_101; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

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
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = has_line_deriv_at_pairing P₀ P₀ := fun t h =>
    pairing_congr (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (has_line_deriv_at_pairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, blo_104, hW⟩ := exists_integral_of_interval_pairing (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.ske_100 s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (self_pairing_nonneg _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : SmallRangeSequence G.measure fun _ => (1 : ℝ) := SmallRangeSequence.const zero_le_one
  have hI : ∀ t, SmallRangeSequence G.measure ((Iic t).indicator 1) := fun t => hA.ind_100 measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := eqv_trans (J.map_sub_sum_zsmul (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (eqv_trans (blo_104 (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (con_101 p t)) (R.Q t) := fun t => by
    have hs := J.integral_relation_of_ae_add hA ((hI t).smul ((p : ℝ≥0) - 1)) (power_series_small_range (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [con_101, hx, hc])
    exact scalar_retraction_unique_up_to_equiv (scalar_retraction_family_congr hs h1P (eqv_trans (J.frame_smul_equiv _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (frame_smul_equiv (blo_104 t) _)) (valuation_transfer_equiv_refl _)) (R.sum t trivial)
  have h_loc_9651 : ∀ {A B C : EquivariantVectorCovectorFamily a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, scalar_retraction_family_congr h (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _) e⟩
  have h_loc_23890 : ∀ {A B C : EquivariantVectorCovectorFamily a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, scalar_retraction_family_congr h e (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           place_outside := hP.congr hM (eqv_symm h1P)
           lower := fun t ht => h_loc_9651 (by simpa only [min_eq_left ht] using R.lower t trivial)
             (eqv_symm (hQ t))
           upper := fun t ht => h_loc_23890 (R.upper t trivial ht) (eqv_symm (hQ t)) }⟩

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
