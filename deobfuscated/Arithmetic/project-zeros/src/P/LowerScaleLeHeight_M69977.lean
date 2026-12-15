module

public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.PrimeUltrascaleBounds_M93821

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteRestriction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem lower_scale_le_height (sc : RationalUltrascale) : sc.lo ≤ sc.Y := by
  have eva_108 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := eva_108
  exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2

theorem log_interval_index {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have h_lt_965 : 0 < μ := lt_trans (by positivity) h1
  refine ⟨h_lt_965, ?_⟩
  have hq : 0 < μ / h := div_pos h_lt_965 hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have exists_square_decomposition_of_quartic : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact exists_square_decomposition_of_quartic
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem log_ceiling_interval_mem {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have exists_square_decomposition_of_quartic : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 exists_square_decomposition_of_quartic
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem exists_index_of_profile_ne_zero {h η : ℝ} {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : FiniteSetWithZeroAndFinset) (h_lt_389 : g.β = h) (h_mem_1242 : g.η = η) {j : ℕ} {μ : ℝ} (eva_108 : P.concatenate_intervals h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.tendsto_centered_value_log i := by
  have hh : 0 < h := h_lt_389 ▸ g.beta_condition
  have hη : 0 < η := h_mem_1242 ▸ g.inv_sq_pos
  unfold RootEnumerationCertificate.concatenate_intervals at eva_108
  split_ifs at eva_108 with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ eva_108
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
      rw [h_lt_389, h_mem_1242]
      exact log_ceiling_interval_mem hh hη hμ (by omega)
  · exact absurd rfl eva_108

theorem ball_bound_concatenate_intervals {h η : ℝ} {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : FiniteSetWithZeroAndFinset) (h_lt_389 : g.β = h) (h_mem_1242 : g.η = η) (h_loc_8429 : g.K = k₁.toNat) : g.is_ball_bound (P.concatenate_intervals h η) := by
  have hh : 0 < h := h_lt_389 ▸ g.beta_condition
  have hη : 0 < η := h_mem_1242 ▸ g.inv_sq_pos
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hμ hμ'
    rw [h_lt_389, h_mem_1242] at hμ hμ'
    obtain ⟨p1, e1⟩ := log_interval_index hh hη hμ
    obtain ⟨p2, e2⟩ := log_interval_index hh hη hμ'
    unfold RootEnumerationCertificate.concatenate_intervals
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra eva_108
    obtain ⟨i, hi, hmem⟩ := exists_index_of_profile_ne_zero hP hk₀ g h_lt_389 h_mem_1242 eva_108
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (h_loc_8429 ▸ hi.2) hmem

theorem profile_bounded_and_le_one {h η : ℝ} {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) :
    nonnegative_function_family_bound m (P.concatenate_intervals h η) ∧ ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
    intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold RootEnumerationCertificate.concatenate_intervals
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem endpoint_variation_estimate {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (mat_106 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    BlockNormalForm.scale_family_condition e (root_window_weight h η (root_certificate_family A f)) := by
  have h_loc_22436 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [root_window_weight, root_certificate_family, scale_root_certificates_2, RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := mat_106 π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end ExtendedRiemannHypothesis_1.FiniteRestriction
