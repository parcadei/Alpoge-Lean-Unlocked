import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.FiniteSupport_1

open scoped NNReal ENNReal

noncomputable section

def finrank_adjoin_le_card_of_galois_labels {NilpotentPeriodMap : Type} [Fintype NilpotentPeriodMap] (f : NilpotentPeriodMap →₀ ℕ) : ℕ := ∑ j, f j

theorem support_partial_degree_add {NilpotentPeriodMap : Type} [Fintype NilpotentPeriodMap] (f g : NilpotentPeriodMap →₀ ℕ) : finrank_adjoin_le_card_of_galois_labels (f + g) = finrank_adjoin_le_card_of_galois_labels f + finrank_adjoin_le_card_of_galois_labels g := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finset.sum_add_distrib]

def weighted_multiindex_sum {NilpotentPeriodMap : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → NilpotentPeriodMap →₀ ℕ) : NilpotentPeriodMap →₀ ℕ := ∑ i, χ i • b i

theorem exponent_combination_zero {NilpotentPeriodMap : Type} {r : ℕ} (b : Fin r → NilpotentPeriodMap →₀ ℕ) : weighted_multiindex_sum 0 b = 0 := by
  simp [weighted_multiindex_sum]

theorem weighted_sum_add_single {NilpotentPeriodMap : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → NilpotentPeriodMap →₀ ℕ) (i : Fin r) :
    weighted_multiindex_sum (χ + Pi.single i 1) b = weighted_multiindex_sum χ b + b i := by
  simp only [weighted_multiindex_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def complex_monomial_value {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem character_monomial_zero {r : ℕ} (lam : Fin r → ℂ) : complex_monomial_value lam 0 = 1 := by
  simp [complex_monomial_value]

theorem character_monomial_add_single {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    complex_monomial_value lam (χ + Pi.single i 1) = complex_monomial_value lam χ * lam i := by
  simp only [complex_monomial_value, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem monomial_weight_add {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    AnalyticFieldExtensions_1.B.pow_smul_mem_filtration x (a + b) = AnalyticFieldExtensions_1.B.pow_smul_mem_filtration x a * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration x b := by
  simp [AnalyticFieldExtensions_1.B.pow_smul_mem_filtration, pow_add, Finset.prod_mul_distrib]

theorem integral_lift_add {NilpotentPeriodMap : Type} {ℓ : ℕ} (κ : NilpotentPeriodMap → Fin ℓ → ℚ) (a b : NilpotentPeriodMap →₀ ℕ) :
    AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (a + b) = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ a + AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ b := by
  unfold AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem well_founded_monomial_order {NilpotentPeriodMap : Type} [Finite NilpotentPeriodMap] (lt : (NilpotentPeriodMap →₀ ℕ) → (NilpotentPeriodMap →₀ ℕ) → Prop)
    [IsStrictTotalOrder (NilpotentPeriodMap →₀ ℕ) lt] (log_height_add_le_of_finrank_le : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := NilpotentPeriodMap →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases has_matrix_derivative_at_ratio : d = 0
  · rw [has_matrix_derivative_at_ratio, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := log_height_add_le_of_finrank_le 0 d (f m) (h0 d has_matrix_derivative_at_ratio)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem projective_ideal_of_chart_generators {NilpotentPeriodMap : Type} [Finite NilpotentPeriodMap] (E : Set (NilpotentPeriodMap →₀ ℕ)) :
    ∃ G : Finset (NilpotentPeriodMap →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem finite_exponent_comparison {NilpotentPeriodMap : Type} [Fintype NilpotentPeriodMap] {r : ℕ} (lt : (NilpotentPeriodMap →₀ ℕ) → (NilpotentPeriodMap →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (log_height_add_le_of_finrank_le : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (NilpotentPeriodMap →₀ ℕ)) (bs bs' : Fin r → NilpotentPeriodMap →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : NilpotentPeriodMap →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (exi_122 : NilpotentPeriodMap →₀ ℕ), exi_122 ∉ E ∧ b + weighted_multiindex_sum χ bs' = exi_122 + weighted_multiindex_sum χ bs ∧
      finrank_adjoin_le_card_of_galois_labels b ≤ finrank_adjoin_le_card_of_galois_labels exi_122 + (∑ i, finrank_adjoin_le_card_of_galois_labels (bs i)) * ∑ i, χ i ∧
      ∀ (ν : NilpotentPeriodMap → ℂ) (lam : Fin r → ℂ), (∀ i, AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (bs i) = lam i * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (bs' i)) →
        AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν b = complex_monomial_value lam χ * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν exi_122 := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact log_height_add_le_of_finrank_le _ _ δ (hlt i)
    obtain ⟨χ, exi_122, analytic_polynomial_condition_of_special_linear, local_valuation_transfer_of_variable_family, exists_weighted_homogeneous_monic_relation, h_monic_17⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), exi_122, analytic_polynomial_condition_of_special_linear, ?_, ?_, ?_⟩
    · rw [weighted_sum_add_single, weighted_sum_add_single, hδ]
      calc bs i + δ + (weighted_multiindex_sum χ bs' + bs' i) = (bs' i + δ + weighted_multiindex_sum χ bs') + bs i := by abel
        _ = (exi_122 + weighted_multiindex_sum χ bs) + bs i := by rw [local_valuation_transfer_of_variable_family]
        _ = exi_122 + (weighted_multiindex_sum χ bs + bs i) := by abel
    · have e1 : finrank_adjoin_le_card_of_galois_labels b = finrank_adjoin_le_card_of_galois_labels (bs i) + finrank_adjoin_le_card_of_galois_labels δ := by rw [hδ]; exact support_partial_degree_add _ _
      have e2 : finrank_adjoin_le_card_of_galois_labels (bs' i + δ) = finrank_adjoin_le_card_of_galois_labels (bs' i) + finrank_adjoin_le_card_of_galois_labels δ := support_partial_degree_add _ _
      have spe_100 : finrank_adjoin_le_card_of_galois_labels (bs i) ≤ ∑ k, finrank_adjoin_le_card_of_galois_labels (bs k) :=
        Finset.single_le_sum (f := fun k => finrank_adjoin_le_card_of_galois_labels (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have finite_prime_condition_of_max_valuation_diff : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [finite_prime_condition_of_max_valuation_diff, mul_add, mul_one]
      generalize (∑ k, finrank_adjoin_le_card_of_galois_labels (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, finrank_adjoin_le_card_of_galois_labels (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [character_monomial_add_single, hδ, monomial_weight_add, hrel i, mul_assoc, ← monomial_weight_add, h_monic_17 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [exponent_combination_zero], by simp, fun ν lam _ => by simp [character_monomial_zero]⟩

def right_exponents_1 {Y NilpotentPeriodMap : Type} [Finite NilpotentPeriodMap] (γ : Y ⊕ NilpotentPeriodMap →₀ ℕ) : NilpotentPeriodMap →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def merge_period_exponents {Y NilpotentPeriodMap : Type} [Finite Y] [Finite NilpotentPeriodMap] {r : ℕ} (exists_bounded_eliminant_of_invariant_family : (NilpotentPeriodMap →₀ ℕ) → Fin r → ℕ)
    (h_arg_4384 : (NilpotentPeriodMap →₀ ℕ) → NilpotentPeriodMap →₀ ℕ) (γ : Y ⊕ NilpotentPeriodMap →₀ ℕ) : Y ⊕ (Fin r ⊕ NilpotentPeriodMap) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (exists_bounded_eliminant_of_invariant_family (right_exponents_1 γ)) (fun j => h_arg_4384 (right_exponents_1 γ) j)))

def reindex_power_series {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem coeff_reindex_series {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (reindex_power_series e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem coeff_reindex_eq_zero_of_not_mem {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (reindex_power_series e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold reindex_power_series
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem reindex_exponent_apply {Y NilpotentPeriodMap : Type} [Finite Y] [Finite NilpotentPeriodMap] {r : ℕ} (exists_bounded_eliminant_of_invariant_family : (NilpotentPeriodMap →₀ ℕ) → Fin r → ℕ)
    (h_arg_4384 : (NilpotentPeriodMap →₀ ℕ) → NilpotentPeriodMap →₀ ℕ) (γ : Y ⊕ NilpotentPeriodMap →₀ ℕ) :
    AnalyticFieldExtensions_1.B.period_exponent_projection (merge_period_exponents exists_bounded_eliminant_of_invariant_family h_arg_4384 γ) = h_arg_4384 (right_exponents_1 γ) := by
  ext j
  simp only [AnalyticFieldExtensions_1.B.period_exponent_projection, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem exponent_reduction_identity {Y NilpotentPeriodMap : Type} [Fintype Y] [Fintype NilpotentPeriodMap] {r : ℕ} (exists_bounded_eliminant_of_invariant_family : (NilpotentPeriodMap →₀ ℕ) → Fin r → ℕ)
    (h_arg_4384 : (NilpotentPeriodMap →₀ ℕ) → NilpotentPeriodMap →₀ ℕ) (bs bs' : Fin r → NilpotentPeriodMap →₀ ℕ)
    (local_valuation_transfer_of_variable_family : ∀ b, b + weighted_multiindex_sum (exists_bounded_eliminant_of_invariant_family b) bs' = h_arg_4384 b + weighted_multiindex_sum (exists_bounded_eliminant_of_invariant_family b) bs) :
    Function.Injective (merge_period_exponents (Y := Y) exists_bounded_eliminant_of_invariant_family h_arg_4384) := by
  intro h_mem_1711 h_loc_19751 h
  have hY : ∀ y, h_mem_1711 (Sum.inl y) = h_loc_19751 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have h_loc_15538 : exists_bounded_eliminant_of_invariant_family (right_exponents_1 h_mem_1711) = exists_bounded_eliminant_of_invariant_family (right_exponents_1 h_loc_19751) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have analytic_polynomial_condition_of_special_linear : h_arg_4384 (right_exponents_1 h_mem_1711) = h_arg_4384 (right_exponents_1 h_loc_19751) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have h_loc_6260 : right_exponents_1 h_mem_1711 = right_exponents_1 h_loc_19751 := by
    have h1 := local_valuation_transfer_of_variable_family (right_exponents_1 h_mem_1711)
    have h2 := local_valuation_transfer_of_variable_family (right_exponents_1 h_loc_19751)
    rw [h_loc_15538, analytic_polynomial_condition_of_special_linear, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun h_loc_6260 j

theorem weight_eq_coe_prod_pow {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    AnalyticFieldExtensions_1.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [AnalyticFieldExtensions_1.B.wt]

theorem finsupp_weight_bound {Y NilpotentPeriodMap : Type} [Fintype Y] [Fintype NilpotentPeriodMap] {r : ℕ} (exists_bounded_eliminant_of_invariant_family : (NilpotentPeriodMap →₀ ℕ) → Fin r → ℕ)
    (h_arg_4384 : (NilpotentPeriodMap →₀ ℕ) → NilpotentPeriodMap →₀ ℕ) (C : ℕ)
    (exists_weighted_homogeneous_monic_relation : ∀ b, finrank_adjoin_le_card_of_galois_labels b ≤ finrank_adjoin_le_card_of_galois_labels (h_arg_4384 b) + C * ∑ i, exists_bounded_eliminant_of_invariant_family b i)
    (family_projection_1 : Y ⊕ NilpotentPeriodMap → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ family_projection_1 k) (γ : Y ⊕ NilpotentPeriodMap →₀ ℕ) :
    AnalyticFieldExtensions_1.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : NilpotentPeriodMap => s)))
      (merge_period_exponents exists_bounded_eliminant_of_invariant_family h_arg_4384 γ) ≤ AnalyticFieldExtensions_1.B.wt family_projection_1 γ := by
  rw [weight_eq_coe_prod_pow, weight_eq_coe_prod_pow, ENNReal.coe_le_coe]
  have hd := exists_weighted_homogeneous_monic_relation (right_exponents_1 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : NilpotentPeriodMap => s)) k)
      ^ (merge_period_exponents exists_bounded_eliminant_of_invariant_family h_arg_4384 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, exists_bounded_eliminant_of_invariant_family (right_exponents_1 γ) i + finrank_adjoin_le_card_of_galois_labels (h_arg_4384 (right_exponents_1 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + finrank_adjoin_le_card_of_galois_labels (right_exponents_1 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, exists_bounded_eliminant_of_invariant_family (right_exponents_1 γ) i + finrank_adjoin_le_card_of_galois_labels (h_arg_4384 (right_exponents_1 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + finrank_adjoin_le_card_of_galois_labels (right_exponents_1 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, family_projection_1 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem mixed_monomial_evaluation {Y NilpotentPeriodMap : Type} [Fintype Y] [Fintype NilpotentPeriodMap] {r : ℕ} (exists_bounded_eliminant_of_invariant_family : (NilpotentPeriodMap →₀ ℕ) → Fin r → ℕ)
    (h_arg_4384 : (NilpotentPeriodMap →₀ ℕ) → NilpotentPeriodMap →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : NilpotentPeriodMap → ℂ) (γ : Y ⊕ NilpotentPeriodMap →₀ ℕ)
    (hm : AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (right_exponents_1 γ) = complex_monomial_value lam (exists_bounded_eliminant_of_invariant_family (right_exponents_1 γ)) * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (h_arg_4384 (right_exponents_1 γ))) :
    AnalyticFieldExtensions_1.B.pow_smul_mem_filtration (Sum.elim y (Sum.elim lam ν)) (merge_period_exponents exists_bounded_eliminant_of_invariant_family h_arg_4384 γ) = AnalyticFieldExtensions_1.B.pow_smul_mem_filtration (Sum.elim y ν) γ := by
  have h1 : AnalyticFieldExtensions_1.B.pow_smul_mem_filtration (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (right_exponents_1 γ) := by
    simp only [AnalyticFieldExtensions_1.B.pow_smul_mem_filtration, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : AnalyticFieldExtensions_1.B.pow_smul_mem_filtration (Sum.elim y (Sum.elim lam ν)) (merge_period_exponents exists_bounded_eliminant_of_invariant_family h_arg_4384 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (complex_monomial_value lam (exists_bounded_eliminant_of_invariant_family (right_exponents_1 γ)) * AnalyticFieldExtensions_1.B.pow_smul_mem_filtration ν (h_arg_4384 (right_exponents_1 γ))) := by
    simp only [AnalyticFieldExtensions_1.B.pow_smul_mem_filtration, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, complex_monomial_value]; rfl
  rw [h1, h2, hm]

theorem prod_min_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end AnalyticFieldExtensions_1.B.FiniteSupport_1

namespace AnalyticFieldExtensions_1.B

open scoped NNReal ENNReal

theorem analytic_polynomial_bound_12 : AnalyticFieldExtensions_1.B.analytic_section_polynomial_bound := by
  intro Y NilpotentPeriodMap _ _ ℓ lt hlt log_height_add_le_of_finrank_le h0 κ
  have := hlt
  classical
  have hwf := FiniteSupport_1.well_founded_monomial_order lt log_height_add_le_of_finrank_le h0
  let E : Set (NilpotentPeriodMap →₀ ℕ) := {b | ∃ b', lt b' b ∧ AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ b' = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ b}
  obtain ⟨G, hGE, hG⟩ := FiniteSupport_1.projective_ideal_of_chart_generators E
  let bs : Fin G.card → NilpotentPeriodMap →₀ ℕ := fun i => (G.equivFin.symm i : NilpotentPeriodMap →₀ ℕ)
  have h_exists_48 : ∀ i, ∃ b', lt b' (bs i) ∧ AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ b' = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' h_loc_12078 using h_exists_48
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ evr_100 blm_100, evr_100 ∉ E → blm_100 ∉ E → AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ evr_100 = AnalyticFieldExtensions_1.F.exists_integral_lift_of_integer κ blm_100 → evr_100 = blm_100 := by
    intro evr_100 blm_100 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) evr_100 blm_100 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨evr_100, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨blm_100, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(h_loc_12078 i).1, (h_loc_12078 i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose exists_bounded_eliminant_of_invariant_family h_arg_4384 h_arg_6797 local_valuation_transfer_of_variable_family exists_weighted_homogeneous_monic_relation h_monic_17 using
    FiniteSupport_1.finite_exponent_comparison lt hwf log_height_add_le_of_finrank_le E bs bs' hgen (fun i => (h_loc_12078 i).1)
  have he : Function.Injective (FiniteSupport_1.merge_period_exponents (Y := Y) exists_bounded_eliminant_of_invariant_family h_arg_4384) := FiniteSupport_1.exponent_reduction_identity exists_bounded_eliminant_of_invariant_family h_arg_4384 bs bs' local_valuation_transfer_of_variable_family
  have hr : ∀ h_arg_8510, MvPowerSeries.coeff h_arg_8510 (FiniteSupport_1.reindex_power_series (FiniteSupport_1.merge_period_exponents (Y := Y) exists_bounded_eliminant_of_invariant_family h_arg_4384) Φ) ≠ 0 →
      ∃ a, FiniteSupport_1.merge_period_exponents (Y := Y) exists_bounded_eliminant_of_invariant_family h_arg_4384 a = h_arg_8510 := by
    intro h_arg_8510 h
    by_contra hn
    exact h (FiniteSupport_1.coeff_reindex_eq_zero_of_not_mem _ Φ h_arg_8510 hn)
  refine ⟨FiniteSupport_1.reindex_power_series (FiniteSupport_1.merge_period_exponents (Y := Y) exists_bounded_eliminant_of_invariant_family h_arg_4384) Φ, ?_, ?_, ?_⟩
  · rw [AnalyticFieldExtensions_1.B.analytic_power_series, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨family_projection_1, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ family_projection_1 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        FiniteSupport_1.prod_min_one_le family_projection_1⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, FiniteSupport_1.finrank_adjoin_le_card_of_galois_labels (bs i)))
      (fun _ : NilpotentPeriodMap => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold AnalyticFieldExtensions_1.B.polyradius_norm
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [FiniteSupport_1.coeff_reindex_series he]
        have hw := FiniteSupport_1.finsupp_weight_bound exists_bounded_eliminant_of_invariant_family h_arg_4384 _ exists_weighted_homogeneous_monic_relation family_projection_1 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [FiniteSupport_1.coeff_reindex_eq_zero_of_not_mem _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [FiniteSupport_1.reindex_exponent_apply, FiniteSupport_1.reindex_exponent_apply] at hk ⊢
    exact hdist _ _ (h_arg_6797 _) (h_arg_6797 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold AnalyticFieldExtensions_1.B.ev AnalyticFieldExtensions_1.B.eval_mv_power_series
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [FiniteSupport_1.coeff_reindex_series he, FiniteSupport_1.mixed_monomial_evaluation exists_bounded_eliminant_of_invariant_family h_arg_4384 y lam ν γ (h_monic_17 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [FiniteSupport_1.coeff_reindex_eq_zero_of_not_mem _ Φ γ' hn]

end AnalyticFieldExtensions_1.B
