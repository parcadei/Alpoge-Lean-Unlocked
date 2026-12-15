import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.PrimeIdeal_3

open scoped NNReal ENNReal Topology
open Filter AnalyticFieldExtensions_1.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem coeff_of_function (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem weight_zero_2 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem weight_add_3 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem weight_ne_zero {ρ : σ → ℝ≥0} (hρ : polyradius_condition ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem weight_ne_top (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem weight_eq_prod (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem weighted_coeff_norm_le_polyradius_norm (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ polyradius_norm ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem lt_top_of_mul_le {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem polyradius_norm_neg_1 (ha : section_derivative_polynomial_condition) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    polyradius_norm ρ (-f) = polyradius_norm ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem polyradius_norm_sub_le (ha : section_derivative_polynomial_condition) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    polyradius_norm ρ (f - g) ≤ polyradius_norm ρ f + polyradius_norm ρ g := by
  rw [sub_eq_add_neg, ← polyradius_norm_neg_1 ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem polyradius_norm_sum_le_1 (ha : section_derivative_polynomial_condition) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : polyradius_norm ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, polyradius_norm ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [AnalyticFieldExtensions_1.B.polyradius_norm_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc polyradius_norm ρ (F i + ∑ j ∈ s, F j) ≤ polyradius_norm ρ (F i) + polyradius_norm ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem polyradius_norm_monomial (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    polyradius_norm ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold polyradius_norm
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem analytic_series_of_finite_polynorm {ρ : σ → ℝ≥0} (hρ : polyradius_condition ρ) {f : MvPowerSeries σ ℂ} (hf : polyradius_norm ρ f < ⊤) :
    f ∈ analytic_power_series σ := ⟨ρ, hρ, hf⟩

theorem unit_radius_admissible : polyradius_condition (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem monomial_mem_analytic_power_series (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ analytic_power_series σ :=
  analytic_series_of_finite_polynorm unit_radius_admissible (by
    rw [polyradius_norm_monomial]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (weight_ne_top _ _)))

theorem zero_mem_analytic_series : (0 : MvPowerSeries σ ℂ) ∈ analytic_power_series σ :=
  analytic_series_of_finite_polynorm unit_radius_admissible (by simp [AnalyticFieldExtensions_1.B.polyradius_norm_zero])

theorem one_mem_analytic_power_series : (1 : MvPowerSeries σ ℂ) ∈ analytic_power_series σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact monomial_mem_analytic_power_series 0 1

theorem admissible_radius_min {ρ ρ' : σ → ℝ≥0} (h : polyradius_condition ρ) (h' : polyradius_condition ρ') :
    polyradius_condition (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem add_mem_analytic_series (ha : section_derivative_polynomial_condition) (hc : analytic_section_polynomial_condition) {f g : MvPowerSeries σ ℂ} (hf : f ∈ analytic_power_series σ)
    (hg : g ∈ analytic_power_series σ) : f + g ∈ analytic_power_series σ := by
  obtain ⟨ρ, hρ, h_loc_12017⟩ := hf
  obtain ⟨ρ', h_loc_17569, h_loc_5280⟩ := hg
  refine analytic_series_of_finite_polynorm (admissible_radius_min hρ h_loc_17569)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_loc_12017
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_loc_5280

theorem analytic_power_series_mul_mem (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) {f g : MvPowerSeries σ ℂ} (hf : f ∈ analytic_power_series σ)
    (hg : g ∈ analytic_power_series σ) : f * g ∈ analytic_power_series σ := by
  obtain ⟨ρ, hρ, h_loc_12017⟩ := hf
  obtain ⟨ρ', h_loc_17569, h_loc_5280⟩ := hg
  refine analytic_series_of_finite_polynorm (admissible_radius_min hρ h_loc_17569)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_loc_12017
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_loc_5280

theorem neg_mem_analytic_series (ha : section_derivative_polynomial_condition) {f : MvPowerSeries σ ℂ} (hf : f ∈ analytic_power_series σ) : -f ∈ analytic_power_series σ := by
  obtain ⟨ρ, hρ, h_loc_12017⟩ := hf
  exact analytic_series_of_finite_polynorm hρ (by rwa [polyradius_norm_neg_1 ha])

theorem sub_mem_analytic_power_series (ha : section_derivative_polynomial_condition) (hc : analytic_section_polynomial_condition) {f g : MvPowerSeries σ ℂ} (hf : f ∈ analytic_power_series σ)
    (hg : g ∈ analytic_power_series σ) : f - g ∈ analytic_power_series σ := by
  rw [sub_eq_add_neg]
  exact add_mem_analytic_series ha hc hf (neg_mem_analytic_series ha hg)

def boundary_order_submodule (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := analytic_power_series σ
  mul_mem' := analytic_power_series_mul_mem hb hc
  one_mem' := one_mem_analytic_power_series
  add_mem' := add_mem_analytic_series ha hc
  zero_mem' := zero_mem_analytic_series
  neg_mem' := neg_mem_analytic_series ha

theorem mem_boundary_order_iff (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) {x : MvPowerSeries σ ℂ} :
    x ∈ boundary_order_submodule ha hb hc σ ↔ x ∈ analytic_power_series σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def IntegralFieldRealization (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem realization_prime (i : σ) : (IntegralFieldRealization σ i).Prime := Nat.prime_nth_prime _

theorem integral_field_realization_injective : Function.Injective (IntegralFieldRealization σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def bounded_range_condition (α : σ →₀ ℕ) : ℕ := ∏ i, IntegralFieldRealization σ i ^ α i

theorem exponent_weight_pos (α : σ →₀ ℕ) : 0 < bounded_range_condition α :=
  Finset.prod_pos fun i _ => pow_pos (realization_prime i).pos _

theorem factorization_at_index (α : σ →₀ ℕ) (i : σ) : (bounded_range_condition α).factorization (IntegralFieldRealization σ i) = α i := by
  classical
  unfold bounded_range_condition
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (realization_prime j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (realization_prime i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (realization_prime j).factorization]
    simp [Finsupp.single_apply, integral_field_realization_injective.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem exponent_weight_injective : Function.Injective (bounded_range_condition (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← factorization_at_index a i, ← factorization_at_index b i, h]

open Classical in
def leading_exponent (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn bounded_range_condition {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem exists_coeff_ne_zero_1 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem leading_coeff_ne_zero_1 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (leading_exponent f) f ≠ 0 := by
  have h := exists_coeff_ne_zero_1 hf
  unfold leading_exponent
  rw [dif_pos h]
  exact Function.argminOn_mem bounded_range_condition {α | MvPowerSeries.coeff α f ≠ 0} h

theorem leading_exponent_weight_lt {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (eva_108 : α ≠ leading_exponent f) : bounded_range_condition (leading_exponent f) < bounded_range_condition α := by
  have h := exists_coeff_ne_zero_1 hf
  have hle : bounded_range_condition (leading_exponent f) ≤ bounded_range_condition α := by
    unfold leading_exponent
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn bounded_range_condition {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => eva_108 (exponent_weight_injective e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def derivation_residue_set (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((IntegralFieldRealization σ i : ℝ≥0) ^ s)⁻¹

theorem standard_radius_positive (s : ℕ) : polyradius_condition (derivation_residue_set σ s) := fun i => by
  unfold derivation_residue_set
  have : (0 : ℝ≥0) < (IntegralFieldRealization σ i : ℝ≥0) := by exact_mod_cast (realization_prime i).pos
  positivity

theorem weight_eq_inv_pow (s : ℕ) (α : σ →₀ ℕ) :
    wt (derivation_residue_set σ s) α = ((((bounded_range_condition α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [weight_eq_prod]
  congr 1
  unfold derivation_residue_set bounded_range_condition
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem radius_le_half_pow (s : ℕ) (i : σ) : derivation_residue_set σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold derivation_residue_set
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (IntegralFieldRealization σ i : ℝ≥0) := by exact_mod_cast (realization_prime i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem residue_radius_eventually_small (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, derivation_residue_set σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (radius_le_half_pow s i) hs

theorem eventually_polyradius_norm_lt_top (hc : analytic_section_polynomial_condition) (t : MvPowerSeries σ ℂ) (ht : t ∈ analytic_power_series σ) :
    ∀ᶠ s in atTop, polyradius_norm (derivation_residue_set σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, derivation_residue_set σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (residue_radius_eventually_small (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section polynomial_variable_condition_1

variable {σ : Type} [Fintype σ]

theorem eventually_polyradius_norm_le (ha : section_derivative_polynomial_condition) (hc : analytic_section_polynomial_condition) (g : MvPowerSeries σ ℂ) (hg : g ∈ analytic_power_series σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → bounded_range_condition a < bounded_range_condition α) :
    ∀ᶠ s in atTop, polyradius_norm (derivation_residue_set σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (derivation_residue_set σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with h_arg_6372
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → bounded_range_condition a + 1 ≤ bounded_range_condition α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (eventually_polyradius_norm_lt_top hc u (sub_mem_analytic_power_series ha hc hg (monomial_mem_analytic_power_series a 1))).exists
  set M : ℝ≥0 := (polyradius_norm (derivation_residue_set σ s₀) u).toNNReal with hM
  have h_loc_19620 : polyradius_norm (derivation_residue_set σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((bounded_range_condition a : ℕ) : ℝ≥0) with h_arg_3144
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast exponent_weight_pos a
  set d : ℝ≥0 := c + 1 with h_arg_11332
  have hbound : ∀ t : ℕ, polyradius_norm (derivation_residue_set σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← h_loc_19620]
    unfold polyradius_norm
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [weight_eq_inv_pow, weight_eq_inv_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((bounded_range_condition α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 det_eq_weight_two_minor
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le det_eq_weight_two_minor
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [weight_eq_inv_pow, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end polynomial_variable_condition_1

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_monomial_zero_mul_1 (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem exists_ideal_series_family (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (I : Ideal (boundary_order_submodule ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ analytic_power_series σ, (⟨g a, hg⟩ : boundary_order_submodule ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → bounded_range_condition a < bounded_range_condition α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leading_exponent (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ leading_exponent (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have h_loc_3467 : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have h_finite_21 : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy eva_108 hle
      exact eva_108 (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → boundary_order_submodule ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have h_mem_2091 : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      leading_exponent (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨h_finite_21.toFinset, g, ?_, ?_, ?_⟩
  · intro a h_le_6884
    have h_mem_2379 : a ∈ E := ((Set.Finite.mem_toFinset h_finite_21).1 h_le_6884).1
    refine ⟨analytic_power_series_mul_mem hb hc (monomial_mem_analytic_power_series _ _) (pick a).2, ?_⟩
    have : (⟨g a, analytic_power_series_mul_mem hb hc (monomial_mem_analytic_power_series _ _) (pick a).2⟩ : boundary_order_submodule ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          monomial_mem_analytic_power_series _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (h_mem_2091 a h_mem_2379).1
  · intro a h_le_6884
    have h_mem_2379 : a ∈ E := ((Set.Finite.mem_toFinset h_finite_21).1 h_le_6884).1
    obtain ⟨-, eva_108, h_arg_9301⟩ := h_mem_2091 a h_mem_2379
    have hmem := leading_coeff_ne_zero_1 eva_108
    rw [h_arg_9301] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_monomial_zero_mul_1, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_monomial_zero_mul_1] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := leading_exponent_weight_lt eva_108 hα' (by rw [h_arg_9301]; exact hαa)
      rwa [h_arg_9301] at this
  · intro f hf eq_zero_of_rat_mul_integral
    have hE : leading_exponent (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, eq_zero_of_rat_mul_integral, rfl⟩
    obtain ⟨m, hm, stable_subspace_of_commuting_span⟩ := h_loc_3467.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset h_finite_21).2 stable_subspace_of_commuting_span, hm⟩

theorem two_mul_lt_top {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem ideal_series_family_bound (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (h4 : coordinate_norm_bound_1) (I : Ideal (boundary_order_submodule ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (h_loc_6318 : ∀ a ∈ A, ∃ hg : g a ∈ analytic_power_series σ, (⟨g a, hg⟩ : boundary_order_submodule ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → bounded_range_condition a < bounded_range_condition α)
    (stable_subspace_of_commuting_span : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leading_exponent (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, polyradius_norm (derivation_residue_set σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ analytic_power_series σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, polyradius_norm (derivation_residue_set σ s) (q a) * wt (derivation_residue_set σ s) (a : σ →₀ ℕ) ≤
          2 * polyradius_norm (derivation_residue_set σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have exi_115 : ∀ᶠ s in atTop, ∀ a : A,
      polyradius_norm (derivation_residue_set σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (derivation_residue_set σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      eventually_polyradius_norm_le ha hc (g a) (h_loc_6318 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [exi_115] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, h_loc_874⟩ := h4 σ A (derivation_residue_set σ s) (standard_radius_positive s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have h_loc_12983 : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have h_mem_71 : ∀ a, h a ∈ analytic_power_series σ := by
    intro a
    refine analytic_series_of_finite_polynorm (standard_radius_positive s) (lt_top_of_mul_le (weight_ne_zero (standard_radius_positive s) (a : σ →₀ ℕ)) ?_
      (two_mul_lt_top hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => polyradius_norm (derivation_residue_set σ s) (h a) *
      wt (derivation_residue_set σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : boundary_order_submodule ha hb hc σ := f - ∑ a, (⟨h a, (mem_boundary_order_iff ha hb hc).2 (h_mem_71 a)⟩ : boundary_order_submodule ha hb hc σ) *
    ⟨g a, (mem_boundary_order_iff ha hb hc).2 (h_loc_6318 a a.2).1⟩
  have h_mem_2360 : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (h_loc_6318 a a.2).2)
  have h_loc_5812 : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [h_loc_12983]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, h_le_6884, hle⟩ := stable_subspace_of_commuting_span rr h_mem_2360 (by rw [h_loc_5812]; exact hr)
    rw [h_loc_5812] at hle
    exact h_loc_874 (leading_exponent r) (leading_coeff_ne_zero_1 hr) ⟨a, h_le_6884⟩ hle
  exact ⟨h, h_mem_71, by rw [h_loc_12983, hr0, add_zero], hbound⟩

end Basis

section number_field_dedekind_domain_condition_1

theorem finite_coordinate_estimate (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (h4 : coordinate_norm_bound_1) : analytic_series_condition := by
  intro σ K _ _ J _ a h_mem_745 ε hε
  classical
  let a' : ∀ k, J k → boundary_order_submodule ha hb hc σ := fun k j => ⟨a k j, (mem_boundary_order_iff ha hb hc).2 (h_mem_745 k j)⟩
  let I : K → Ideal (boundary_order_submodule ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g h_loc_6318 hlead stable_subspace_of_commuting_span using fun k => exists_ideal_series_family ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → boundary_order_submodule ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (mem_boundary_order_iff ha hb hc).2 (h_loc_6318 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (h_loc_6318 k e e.2).2
  choose c h_le_7693 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    ideal_series_family_bound ha hb hc h4 (I k) (A k) (g k) (h_loc_6318 k) (hlead k) (stable_subspace_of_commuting_span k)
  have indexed_polynomial_row : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      polyradius_norm (derivation_residue_set σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => eventually_polyradius_norm_lt_top hc _ (c k e j).2
  obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763⟩ := ((residue_radius_eventually_small (σ := σ) ε hε).and (E2.and indexed_polynomial_row)).exists
  set ρ := derivation_residue_set σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * polyradius_norm ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * polyradius_norm ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (two_mul_lt_top (h_le_7763 k e j)).ne (weight_ne_zero (standard_radius_positive s) _)).ne
  refine ⟨ρ, standard_radius_positive s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf h_diff_15
  have h_mem_1140 : f ∈ analytic_power_series σ := analytic_series_of_finite_polynorm (standard_radius_positive s) hf
  have hfI : (⟨f, (mem_boundary_order_iff ha hb hc).2 h_mem_1140⟩ : boundary_order_submodule ha hb hc σ) ∈ I k := by
    obtain ⟨h, h_mem_71, hfh⟩ := h_diff_15
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (mem_boundary_order_iff ha hb hc).2 (h_mem_71 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, h_mem_2459, hfq, hqb⟩ := det_eq_weight_two_minor k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (h_le_7693 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, polyradius_norm ρ (q e) ≤ 2 * polyradius_norm ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (weight_ne_zero (standard_radius_positive s) _))
        (Or.inl (weight_ne_top _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => polyradius_norm ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc polyradius_norm ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, polyradius_norm ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := polyradius_norm_sum_le_1 ha ρ _ _
      _ ≤ ∑ e : A k, polyradius_norm ρ (q e) * polyradius_norm ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * polyradius_norm ρ f / wt ρ (e : σ →₀ ℕ)) *
            polyradius_norm ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * polyradius_norm ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * polyradius_norm ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * polyradius_norm ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem finite_subset_estimate_1 (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (h4 : coordinate_norm_bound_1) : analytic_polynomial_condition_5 := by
  intro σ _ S hS
  classical
  let S' : Set (boundary_order_submodule ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (boundary_order_submodule ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, h_loc_6318, hlead, stable_subspace_of_commuting_span⟩ := exists_ideal_series_family ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (boundary_order_submodule ha hb hc σ), (↑T : Set (boundary_order_submodule ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (mem_boundary_order_iff ha hb hc).2 (h_loc_6318 e e.2).1⟩ : boundary_order_submodule ha hb hc σ) ∈
        Submodule.span (boundary_order_submodule ha hb hc σ) (↑T : Set (boundary_order_submodule ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (h_loc_6318 e e.2).2
  choose T hTS h_loc_11827 using hT
  let genus_height_bound_2 : Finset (boundary_order_submodule ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨genus_height_bound_2.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have h_mem_1140 : f ∈ analytic_power_series σ := hS hf
    have hfI : (⟨f, (mem_boundary_order_iff ha hb hc).2 h_mem_1140⟩ : boundary_order_submodule ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, det_eq_weight_two_minor⟩ :=
      ((ideal_series_family_bound ha hb hc h4 I A g h_loc_6318 hlead stable_subspace_of_commuting_span).and (eventually_polyradius_norm_lt_top hc f h_mem_1140)).exists
    obtain ⟨q, h_mem_2459, hfq, -⟩ := hs1 _ hfI det_eq_weight_two_minor
    have hlo_136 : (⟨f, (mem_boundary_order_iff ha hb hc).2 h_mem_1140⟩ : boundary_order_submodule ha hb hc σ) ∈
        Submodule.span (boundary_order_submodule ha hb hc σ) (↑genus_height_bound_2 : Set (boundary_order_submodule ha hb hc σ)) := by
      have : (⟨f, (mem_boundary_order_iff ha hb hc).2 h_mem_1140⟩ : boundary_order_submodule ha hb hc σ) =
          ∑ e : A, (⟨q e, (mem_boundary_order_iff ha hb hc).2 (h_mem_2459 e)⟩ : boundary_order_submodule ha hb hc σ) *
            ⟨g e, (mem_boundary_order_iff ha hb hc).2 (h_loc_6318 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (h_loc_11827 e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hlo_136
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ analytic_power_series σ then
      ((cf ⟨x, (mem_boundary_order_iff ha hb hc).2 hx⟩ : boundary_order_submodule ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact zero_mem_analytic_series
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (genus_height_bound_2.image Subtype.val) (fun x => (if hx : x ∈ analytic_power_series σ then
        ((cf ⟨x, (mem_boundary_order_iff ha hb hc).2 hx⟩ : boundary_order_submodule ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ analytic_power_series σ := y.2
      rw [dif_pos hy]

end number_field_dedekind_domain_condition_1

section number_field_valuation_bound_3

variable {Λ X : Type}

abbrev variable_degree_and_coeff_le (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem pair_split_index (e : Λ ⊕ X →₀ ℕ) : paired_residue_index (variable_degree_and_coeff_le e).1 (variable_degree_and_coeff_le e).2 = e := by
  simp [paired_residue_index, variable_degree_and_coeff_le]

theorem split_paired_index (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : variable_degree_and_coeff_le (paired_residue_index γ β) = (γ, β) := by
  simp [paired_residue_index, variable_degree_and_coeff_le]

theorem paired_index_inl (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : paired_residue_index γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem paired_residue_index_inr (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : paired_residue_index γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem paired_residue_index_add (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    paired_residue_index γ β + paired_residue_index γ' β' = paired_residue_index (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [paired_index_inl, paired_residue_index_inr]

theorem paired_residue_index_le_iff {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    paired_residue_index γ β ≤ paired_residue_index γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, paired_index_inl, paired_residue_index_inr]

theorem paired_index_sub (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    paired_residue_index γ β - paired_residue_index γ' β' = paired_residue_index (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [paired_index_inl, paired_residue_index_inr]

theorem paired_index_eq_iff {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    paired_residue_index γ β = paired_residue_index γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg variable_degree_and_coeff_le h
    rw [split_paired_index, split_paired_index] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem split_index_add (P Q : Λ ⊕ X →₀ ℕ) : variable_degree_and_coeff_le (P + Q) = variable_degree_and_coeff_le P + variable_degree_and_coeff_le Q := by
  rw [← pair_split_index P, ← pair_split_index Q, paired_residue_index_add, split_paired_index, split_paired_index, split_paired_index]
  rfl

theorem coeff_slice (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (paired_residue_index γ β) F := rfl

theorem ext_of_slice_eq {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (variable_degree_and_coeff_le e).1) (h (variable_degree_and_coeff_le e).2)
  rwa [coeff_slice, coeff_slice, pair_split_index] at this

theorem slice_sum_1 {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [coeff_slice, map_sum, map_sum]
  simp only [coeff_slice]

theorem coeff_inl_of_right_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (variable_degree_and_coeff_le e).2 = 0) :
    MvPowerSeries.coeff e (power_series_inl (X := X) a) = MvPowerSeries.coeff (variable_degree_and_coeff_le e).1 a := by
  change power_series_inl (X := X) a e = _
  simp only [power_series_inl]
  rw [if_pos h]

theorem coeff_inl_of_right_ne_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (variable_degree_and_coeff_le e).2 ≠ 0) :
    MvPowerSeries.coeff e (power_series_inl (X := X) a) = 0 := by
  change power_series_inl (X := X) a e = _
  simp only [power_series_inl]
  rw [if_neg h]

theorem slice_inl_mul (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (power_series_inl a * V) η = a * slice V η := by
  classical
  ext δ
  rw [coeff_slice, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_slice]
  have com_102 : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (paired_residue_index p.2 η) V =
        MvPowerSeries.coeff (paired_residue_index p.1 0) (power_series_inl (X := X) a) *
          MvPowerSeries.coeff (paired_residue_index p.2 η) V := by
    intro p
    rw [coeff_inl_of_right_zero a _ (by rw [split_paired_index]), split_paired_index]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (paired_residue_index p.1 0, paired_residue_index p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [paired_residue_index_add, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, paired_index_eq_iff] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP eva_108
    have h1 : (variable_degree_and_coeff_le P.1).2 = 0 := by
      by_contra h
      apply eva_108
      rw [coeff_inl_of_right_ne_zero a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg variable_degree_and_coeff_le hP
    rw [split_index_add, split_paired_index] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have h_loc_19951 : (paired_residue_index (variable_degree_and_coeff_le P.1).1 0, paired_residue_index (variable_degree_and_coeff_le P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show paired_residue_index (variable_degree_and_coeff_le P.1).1 0 = P.1
        rw [← h1, pair_split_index]
      · show paired_residue_index (variable_degree_and_coeff_le P.2).1 η = P.2
        rw [← hsx.2, pair_split_index]
    refine ⟨((variable_degree_and_coeff_le P.1).1, (variable_degree_and_coeff_le P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, h_loc_19951⟩
    rw [com_102]
    have e1 : paired_residue_index ((variable_degree_and_coeff_le P.1).1, (variable_degree_and_coeff_le P.2).1).1 0 = P.1 := congrArg Prod.fst h_loc_19951
    have e2 : paired_residue_index ((variable_degree_and_coeff_le P.1).1, (variable_degree_and_coeff_le P.2).1).2 η = P.2 := congrArg Prod.snd h_loc_19951
    rw [e1, e2]
    exact eva_108
  · intro p _ _
    exact com_102 p

theorem slice_monomial_mul (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (right_monomial_series γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [coeff_slice, right_monomial_series, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (paired_residue_index_le_iff.2 ⟨zero_le, h⟩), if_pos h, one_mul, paired_index_sub, tsub_zero,
      coeff_slice]
  · rw [if_neg (fun h' => h (paired_residue_index_le_iff.1 h').2), if_neg h, map_zero]

theorem slice_inl_mul_monomial_mul (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (power_series_inl c * right_monomial_series γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show power_series_inl c * right_monomial_series γ * V = right_monomial_series γ * (power_series_inl c * V) by ring, slice_monomial_mul]
  split_ifs
  · rw [slice_inl_mul]
  · rfl

end number_field_valuation_bound_3

section analytic_slice_decomposition

theorem analytic_estimate_of_finite_bounds (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (h_le_2024 : analytic_polynomial_hypothesis_7) (h_le_3014 : analytic_series_condition) (h_le_5256 : analytic_polynomial_condition_5) : analytic_slice_decomposition := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, h_le_1312, h_arg_8056⟩ := hΦ
  let residue_parameter_eq : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let h_ge_2 : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have h_loc_14869 : polyradius_condition residue_parameter_eq := fun i => h_le_1312 _
  have h_loc_21845 : polyradius_condition h_ge_2 := fun i => h_le_1312 _
  have h_loc_25216 : ρ₀ = Sum.elim residue_parameter_eq h_ge_2 := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with h_arg_1638
  have h_mem_745 : ∀ β, a β ∈ analytic_power_series Λ := by
    intro β
    refine analytic_series_of_finite_polynorm h_loc_14869 (lt_top_of_mul_le (weight_ne_zero h_loc_21845 β) ?_ h_arg_8056)
    rw [h_loc_25216, h_le_2024 Λ X residue_parameter_eq h_ge_2 Φ]
    exact ENNReal.le_tsum (f := fun β => polyradius_norm residue_parameter_eq (a β) * wt h_ge_2 β) β
  let a' : (X →₀ ℕ) → boundary_order_submodule ha hb hc Λ := fun β => ⟨a β, (mem_boundary_order_iff ha hb hc).2 (h_mem_745 β)⟩
  let SiegelAnalyticHypotheses : (X →₀ ℕ) → Ideal (boundary_order_submodule ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let prime_ratio_filter : Set (X →₀ ℕ) := {β | a' β ∉ SiegelAnalyticHypotheses β}
  have h_finite_10 : prime_ratio_filter.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding prime_ratio_filter hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE prime_ratio_filter) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have h_inj_141 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have h_lt_1211 : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (h_inj_141 h))
    obtain ⟨F, h_mem_2241, h_arg_11226⟩ := h_le_5256 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact h_mem_745 _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => h_mem_2241 hx
    choose! h_loc_20774 h_loc_12245 using hFn
    set N := F.sup h_loc_20774 with hN
    have h_mem_2363 : a' (β (N + 1)) ∈ SiegelAnalyticHypotheses (β (N + 1)) := by
      obtain ⟨h, h_mem_71, hsum⟩ := h_arg_11226 (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (mem_boundary_order_iff ha hb hc).2 (h_mem_71 x)⟩ :
          boundary_order_submodule ha hb hc Λ) * a' (β (h_loc_20774 x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (mem_boundary_order_iff ha hb hc).2 (h_mem_71 x)⟩ :
          boundary_order_submodule ha hb hc Λ) * a' (β (h_loc_20774 x)) : boundary_order_submodule ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (h_loc_20774 x))
        rw [h_loc_12245 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (h_loc_20774 x), h_lt_1211 _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 h_mem_2363
  set A : Finset (X →₀ ℕ) := h_finite_10.toFinset with h_arg_13123
  have h_iff_13 : ∀ β, β ∈ A ↔ a' β ∉ SiegelAnalyticHypotheses β := fun β => h_finite_10.mem_toFinset
  have h_ne_zero_421 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (h_iff_13 β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (SiegelAnalyticHypotheses β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ SiegelAnalyticHypotheses β := not_not.1 ((h_iff_13 β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, h_le_5723⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ residue_parameter_eq i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty residue_parameter_eq,
        (Finset.lt_inf'_iff _).2 fun i _ => h_loc_14869 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨h_arg_6037, h_arg_13964, h_arg_12166, C, hC⟩ := h_le_3014 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => h_mem_745 _) ε hε
  have hle : ∀ x, Sum.elim h_arg_6037 h_ge_2 x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (h_arg_12166 i).le.trans (h_le_5723 i)
    | inr i => exact le_rfl
  have h_lt_1192 : ∑' β, polyradius_norm h_arg_6037 (a β) * wt h_ge_2 β < ⊤ := by
    rw [← h_le_2024 Λ X h_arg_6037 h_ge_2 Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) h_arg_8056
  have h_lt_297 : ∀ β, polyradius_norm h_arg_6037 (a β) < ⊤ := fun β =>
    lt_top_of_mul_le (weight_ne_zero h_loc_21845 β)
      (ENNReal.le_tsum (f := fun β => polyradius_norm h_arg_6037 (a β) * wt h_ge_2 β) β) h_lt_1192
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, polyradius_norm h_arg_6037 (h j) ≤ (C : ℝ≥0∞) * polyradius_norm h_arg_6037 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (h_lt_297 β) ?_
    have h_loc_4613 : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [h_loc_4613, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr h_arg_9030 h_arg_5639 using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [h_arg_9030 β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ eva_108
        by_contra hle
        apply eva_108
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : polyradius_norm h_arg_6037 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ h_arg_6037 0 0 0).2.2
  have binary_cubic_covariant : ∀ γ η, polyradius_norm h_arg_6037 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * polyradius_norm h_arg_6037 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, AnalyticFieldExtensions_1.B.polyradius_norm_zero]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (h_arg_5639 _ _)
      · rw [dif_neg h, AnalyticFieldExtensions_1.B.polyradius_norm_zero]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (variable_degree_and_coeff_le e).1 (H ((variable_degree_and_coeff_le e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [coeff_slice]
    show MvPowerSeries.coeff (variable_degree_and_coeff_le (paired_residue_index δ η)).1 (H ((variable_degree_and_coeff_le (paired_residue_index δ η)).2 + γ) γ) = _
    rw [split_paired_index]
  have hpos : polyradius_condition (Sum.elim h_arg_6037 h_ge_2) := by
    intro x
    cases x with
    | inl i => exact h_arg_13964 i
    | inr i => exact h_loc_21845 i
  have h_mem_1740 : ∀ γ, U γ ∈ analytic_power_series (Λ ⊕ X) := by
    intro γ
    refine analytic_series_of_finite_polynorm hpos ?_
    rw [h_le_2024 Λ X h_arg_6037 h_ge_2 (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt h_ge_2 η = wt h_ge_2 (η + γ) * (wt h_ge_2 γ)⁻¹ := by
      intro η
      rw [weight_add_3, mul_assoc, ENNReal.mul_inv_cancel (weight_ne_zero h_loc_21845 γ) (weight_ne_top _ _),
        mul_one]
    calc ∑' η, polyradius_norm h_arg_6037 (H (η + γ) γ) * wt h_ge_2 η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * polyradius_norm h_arg_6037 (a (η + γ))) * wt h_ge_2 η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (binary_cubic_covariant γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt h_ge_2 η + (C : ℝ≥0∞) *
            ((∑' η, polyradius_norm h_arg_6037 (a (η + γ)) * wt h_ge_2 (η + γ)) * (wt h_ge_2 γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [weight_zero_2]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => polyradius_norm h_arg_6037 (a β) * wt h_ge_2 β)) h_lt_1192
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (weight_ne_zero h_loc_21845 γ))
  refine ⟨A, U, fun β hβ => h_ne_zero_421 β hβ, fun β hβ => ⟨h_mem_1740 β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply ext_of_slice_eq
    intro β
    rw [slice_sum_1]
    simp_rw [slice_inl_mul_monomial_mul, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra eva_108
        exact h (H2 β γ eva_108)
      rw [this, zero_mul]

end analytic_slice_decomposition

theorem analytic_bound_of_coordinate_norm_bound (ha : section_derivative_polynomial_condition) (hb : section_analytic_polynomial_condition) (hc : analytic_section_polynomial_condition) (h_le_2024 : analytic_polynomial_hypothesis_7) (h4 : coordinate_norm_bound_1) : analytic_slice_decomposition :=
  analytic_estimate_of_finite_bounds ha hb hc h_le_2024 (finite_coordinate_estimate ha hb hc h4) (finite_subset_estimate_1 ha hb hc h4)

end

end AnalyticFieldExtensions_1.B.PrimeIdeal_3
