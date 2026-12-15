module

public import P.ThetaCompatibilityOfEvenLevel_M07993

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100 EquivariantVectorCovectorFamily

section h_arg_8235
variable {p : ℕ}
open Classical in
theorem measurable_weight_estimate {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def exists_iterate_close_to_constant {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) : galois_weight_type (p := p) := ⟨_, measurable_weight_estimate hA γ δ⟩
theorem window_weight_mem_unit_interval {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) {μ} (h : μ ∈ A) :
    (exists_iterate_close_to_constant hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem measurable_weight_comparison {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) {μ} (h : μ ∉ A) :
    (exists_iterate_close_to_constant hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem smul_period_apply (t : ℝ≥0) (γ : galois_weight_type (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem galois_pair_estimate (γ δ : galois_weight_type (p := p)) (μ) : (γ.galois_weight_pairing δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem exists_lipschitz_remainder (γ : galois_weight_type (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem mea_102 (γ : galois_weight_type (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end h_arg_8235

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
theorem ae_mem_fundamental_interval_1 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem int_101 (γ δ : galois_weight_type (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := exists_lipschitz_remainder γ
  obtain ⟨R', hR'⟩ := exists_lipschitz_remainder δ
  refine Integrable.of_bound ((mea_102 γ).mul (mea_102 δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [ae_mem_fundamental_interval_1 B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem scalar_retraction_family_of_add_on_ico {h_loc_16503 ψ₁ ψ : galois_weight_type (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_loc_16503.1 μ + ψ₁.1 μ) :
    ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ) := by
  have h₁ := B.add h_loc_16503 ψ₁ (h_loc_16503.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.frame_vanishing_and_independence ψ) (B.frame_vanishing_and_independence (h_loc_16503.add ψ₁)) := B.frame_pair_estimate ((ae_mem_fundamental_interval_1 B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem dist_le_of_near_nonneg_pairing {ψ ψ' : galois_weight_type (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.frame_dist_sq_eq_integral ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [ae_mem_fundamental_interval_1 B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem height_recurrence_bound {A : Set ℝ} (hA : MeasurableSet A) (c : galois_weight_type (p := p)) :
    isi_100 ((B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)).f 0) ^ 2 + p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2 =
      (p + 1) * has_line_deriv_at_pairing (B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)) (B.frame_vanishing_and_independence c) := by
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]
  change has_line_deriv_at_pairing _ _ + p * has_line_deriv_at_pairing _ _ = _
  rw [B.independent_sum_matrix_estimate, B.independent_sum_matrix_estimate, B.independent_sum_matrix_estimate, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (int_101 B _ _) ((int_101 B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [window_weight_mem_unit_interval hA _ _ h, smul_period_apply]; push_cast; ring
  · simp only [measurable_weight_comparison hA _ _ h]; ring

def linear_independence_field_intersection (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) : ℝ :=
  ((p + 1) * ∑ s, isi_100 (z s) ^ 2 - projective_family_weight_2 z ^ 2) / 2 - p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2
def galois_weight_integral (c : galois_weight_type (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {z : OnePoint (ZMod p) → M.F} (hz : AdmissibleSequenceBounds B z) {c : galois_weight_type (p := p)}
  (hc : galois_weight_integral c)
include hM hz hc
theorem measurable_set_scaling_identity {A : Set ℝ} (hA : MeasurableSet A) : derivation_scalar_integrality B z c (exists_iterate_close_to_constant hA (c.smul p) c) (linear_independence_field_intersection B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)).equivariant_pair_condition := B.equivariant_frame_of_prime_powers hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [window_weight_mem_unit_interval hA _ _ h, smul_period_apply]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [measurable_weight_comparison hA _ _ h]; exact hc μ hμ
  have h₁ := hz.bilinear_norm_estimate hM σ hu
  have h₂ := height_recurrence_bound B hA c
  rw [ideal_variable_locus, linear_independence_field_intersection]
  linarith

theorem exists_uniform_weight_bound : ∃ D : ℝ, ∀ (n : ℕ) (ψ : galois_weight_type (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      derivation_scalar_integrality B z c ψ ((n + 1) * linear_independence_field_intersection B z c + D) := by
  obtain ⟨R, hR⟩ := exists_lipschitz_remainder c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨exists_eval_growth_lipschitz B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (measurable_set_scaling_identity hM hz hc MeasurableSet.empty).indexed_presentation_of_dist_le (ψ := ψ)
      (dist_le_of_near_nonneg_pairing B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [measurable_weight_comparison _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (exists_iterate_close_to_constant hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (exists_iterate_close_to_constant hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [window_weight_mem_unit_interval hA _ _ h, smul_period_apply]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [measurable_weight_comparison hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.galois_weight_pairing (exists_iterate_close_to_constant hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (measurable_set_scaling_identity hM hz hc hA)
      (scalar_retraction_family_of_add_on_ico B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem galois_weight_integral_1 {ψ : galois_weight_type (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    derivation_scalar_integrality B z c ψ (linear_independence_field_intersection B z c) := fun σ => by
  obtain ⟨D, hD⟩ := exists_uniform_weight_bound hM hz hc
  have h : ∀ n : ℕ, ideal_variable_locus z c σ ψ ≤ linear_independence_field_intersection B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [smul_period_apply]; gcongr; exact (hψ μ hμ).1,
      by rw [smul_period_apply]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [ideal_locus_smul] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (linear_independence_field_intersection B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem galois_weight_comparison {h_loc_16503 : galois_weight_type (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_loc_16503.1 μ ∧ h_loc_16503.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε})
    (fun ε _ => ((measurableSet_le (mea_102 h_loc_16503) ((mea_102 c).add_const _)).union
      (measurableSet_le ((mea_102 c).const_mul _) ((mea_102 h_loc_16503).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < h_loc_16503.1 μ := hμ'.1
    have h₂ : (h_loc_16503.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((h_loc_16503.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_loc_16503.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((h_loc_16503.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_loc_16503.1 μ)]
    · linarith [min_le_right ((h_loc_16503.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_loc_16503.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem galois_weight_measure_estimate {h_loc_16503 : galois_weight_type (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_loc_16503.1 μ ∧ h_loc_16503.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_loc_16503.1 μ ∧ h_loc_16503.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : galois_weight_type (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_loc_16503.1 μ| ≤ ε) → derivation_scalar_integrality B z c ψ (linear_independence_field_intersection B z c + η * ε) := by
  have lim := (galois_weight_comparison h).const_mul (exists_eval_growth_lipschitz B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε} :=
    (measurableSet_le (mea_102 h_loc_16503) ((mea_102 c).add_const _)).union
      (measurableSet_le ((mea_102 c).const_mul _) ((mea_102 h_loc_16503).add_const _))
  set χ := exists_iterate_close_to_constant hhi (c.smul p) (exists_iterate_close_to_constant hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ h_loc_16503.1 μ := h₁
    have h₂' : (h_loc_16503.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, window_weight_mem_unit_interval hhi _ _ hh, smul_period_apply]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, measurable_weight_comparison hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [window_weight_mem_unit_interval hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [measurable_weight_comparison hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (galois_weight_integral_1 hM hz hc fun μ hμ => (key μ hμ).1).indexed_presentation_of_dist_le
    (dist_le_of_near_nonneg_pairing B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
