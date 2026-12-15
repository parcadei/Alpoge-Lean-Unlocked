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
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def exists_iterate_close_to_constant {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) : galois_weight_type (p := p) :=
  ⟨_, measurable_weight_estimate hA γ δ⟩

theorem window_weight_mem_unit_interval {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) {μ} (h : μ ∈ A) :
    (exists_iterate_close_to_constant hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem measurable_weight_comparison {A : Set ℝ} (hA : MeasurableSet A) (γ δ : galois_weight_type (p := p)) {μ} (h : μ ∉ A) :
    (exists_iterate_close_to_constant hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem smul_period_apply (t : ℝ≥0) (γ : galois_weight_type (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem galois_pair_estimate (γ δ : galois_weight_type (p := p)) (μ) : (γ.galois_weight_pairing δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem exists_lipschitz_remainder (γ : galois_weight_type (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem mea_102 (γ : galois_weight_type (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem galois_weight_bound (h_loc_16503 c : galois_weight_type (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε} :=
  (measurableSet_le (mea_102 h_loc_16503) ((mea_102 c).add_const ε)).union
    (measurableSet_le ((mea_102 c).const_mul _) ((mea_102 h_loc_16503).add_const ε))

end h_arg_8235

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)

theorem ae_mem_fundamental_interval_1 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.aeval_mem_adjoin_of_coeff_mem

theorem int_101 (γ δ : galois_weight_type (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.int_101 γ δ

theorem scalar_retraction_family_of_add_on_ico {h_loc_16503 ψ₁ ψ : galois_weight_type (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = h_loc_16503.1 μ + ψ₁.1 μ) :
    ScalarRetractionFamily (B.frame_vanishing_and_independence h_loc_16503) (B.frame_vanishing_and_independence ψ₁) (B.frame_vanishing_and_independence ψ) :=
  B.frame_pair_relation h

theorem dist_le_of_near_nonneg_pairing {ψ ψ' : galois_weight_type (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.frame_vanishing_and_independence ψ).f 0) ((B.frame_vanishing_and_independence ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.mem_lp_two_of_bounded_on_interval ψ).sub (B.mem_lp_two_of_bounded_on_interval ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.frame_dist_sq_eq_integral ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem height_recurrence_bound {A : Set ℝ} (hA : MeasurableSet A) (c : galois_weight_type (p := p)) :
    isi_100 ((B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)).f 0) ^ 2 + p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2 =
      (p + 1) * has_line_deriv_at_pairing (B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)) (B.frame_vanishing_and_independence c) := by
  have e : ∀ γ : galois_weight_type (p := p), isi_100 ((B.frame_vanishing_and_independence γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (pairing_self_eq_norm_sq _).symm.trans (B.independent_sum_matrix_estimate γ γ)
  set u := exists_iterate_close_to_constant hA (c.smul p) c
  rw [e, e, B.independent_sum_matrix_estimate, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.int_101 u u) ((B.int_101 c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, window_weight_mem_unit_interval hA _ _ hμ, smul_period_apply]; push_cast; ring
  · simp only [u, measurable_weight_comparison hA _ _ hμ]; ring

def linear_independence_field_intersection (z : OnePoint (ZMod p) → M.F) (c : galois_weight_type (p := p)) : ℝ :=
  ((p + 1) * ∑ s, isi_100 (z s) ^ 2 - projective_family_weight_2 z ^ 2) / 2 - p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2
def galois_weight_integral (c : galois_weight_type (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {z : OnePoint (ZMod p) → M.F} (hz : AdmissibleSequenceBounds B z)
  {c : galois_weight_type (p := p)} (hc : galois_weight_integral c)
include hM hz hc

theorem measurable_set_scaling_identity {A : Set ℝ} (hA : MeasurableSet A) :
    derivation_scalar_integrality B z c (exists_iterate_close_to_constant hA (c.smul p) c) (linear_independence_field_intersection B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.frame_vanishing_and_independence (exists_iterate_close_to_constant hA (c.smul p) c)).equivariant_pair_condition := B.equivariant_frame_of_prime_powers hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [window_weight_mem_unit_interval hA _ _ hμA, smul_period_apply]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [measurable_weight_comparison hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [ideal_variable_locus, linear_independence_field_intersection]
  linarith [hz.bilinear_norm_estimate hM σ hu, height_recurrence_bound B hA c]

theorem exists_uniform_weight_bound : ∃ D : ℝ, ∀ (n : ℕ) (ψ : galois_weight_type (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      derivation_scalar_integrality B z c ψ ((n + 1) * linear_independence_field_intersection B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := exists_lipschitz_remainder c
  refine ⟨exists_eval_growth_lipschitz B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h_loc_19040 : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (exists_iterate_close_to_constant MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [measurable_weight_comparison _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := dist_le_of_near_nonneg_pairing B MeasurableSet.univ (by positivity) h_loc_19040
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (measurable_set_scaling_identity hM hz hc MeasurableSet.empty).indexed_presentation_of_dist_le hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := exists_iterate_close_to_constant hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have h_mem_2233 : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, window_weight_mem_unit_interval hA _ _ hμA, smul_period_apply], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, measurable_weight_comparison hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have abv_100 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases h_mem_2233 with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have h_loc_24253 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨h_loc_24253, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub h_loc_24253] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (measurable_set_scaling_identity hM hz hc hA).add (ih (ψ.galois_weight_pairing u) fun μ hμ => (key μ hμ).2)
      (scalar_retraction_family_of_add_on_ico B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem galois_weight_integral_1 {ψ : galois_weight_type (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    derivation_scalar_integrality B z c ψ (linear_independence_field_intersection B z c) := by
  obtain ⟨D, hD⟩ := exists_uniform_weight_bound hM hz hc
  intro σ
  have key : ∀ n : ℕ, ideal_variable_locus z c σ ψ ≤ linear_independence_field_intersection B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [ideal_locus_smul] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (linear_independence_field_intersection B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem galois_weight_comparison {h_loc_16503 : galois_weight_type (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < h_loc_16503.1 μ ∧ h_loc_16503.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (galois_weight_bound h_loc_16503 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < h_loc_16503.1 μ := by exact_mod_cast hlo
    have exists_square_decomposition_of_quartic : (h_loc_16503.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((h_loc_16503.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_loc_16503.1 μ)
    have dot_product_singleton_words := min_le_right ((h_loc_16503.1 μ : ℝ) - c.1 μ) (p * c.1 μ - h_loc_16503.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 exists_square_decomposition_of_quartic))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem galois_weight_measure_estimate {h_loc_16503 : galois_weight_type (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ h_loc_16503.1 μ ∧ h_loc_16503.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < h_loc_16503.1 μ ∧ h_loc_16503.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : galois_weight_type (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - h_loc_16503.1 μ| ≤ ε) →
      derivation_scalar_integrality B z c ψ (linear_independence_field_intersection B z c + η * ε) := by
  have hlim := (galois_weight_comparison h).const_mul (exists_eval_growth_lipschitz B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := galois_weight_bound h_loc_16503 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (exists_iterate_close_to_constant hm h_loc_16503 ψ).1 μ ∧ (exists_iterate_close_to_constant hm h_loc_16503 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (exists_iterate_close_to_constant hm h_loc_16503 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (h_loc_16503.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ h_loc_16503.1 μ + ε
    · rw [window_weight_mem_unit_interval hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [measurable_weight_comparison hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := dist_le_of_near_nonneg_pairing B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (measurable_weight_comparison hm _ _ hμA).symm
  have hb := (galois_weight_integral_1 hM hz hc fun μ hμ => (key μ hμ).1).indexed_presentation_of_dist_le hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
