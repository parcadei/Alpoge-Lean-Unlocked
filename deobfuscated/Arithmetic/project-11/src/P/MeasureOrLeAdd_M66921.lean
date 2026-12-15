import P.SiegelFamilyBounds_M63113
import P.ExistsUniformAdjointResidualBound_M84161
import P.EntropyLeOfObservable_M67268
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

def residue_measure_condition_7 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → residue_measure) (z : σ → ℝ)
  (π : ℝ), modular_profile_condition Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  residue_packing_condition Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def residue_measure_bound_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (π : ℝ), (∀ α, Loc (Z α)) → residue_packing_condition Z (fun _ => q) π →
  ∃ E, modular_event_bound q Z E π

def modular_measure_invariance : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (I K : Finset prime_measure_index) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) →
  residue_packing_condition Z (fun _ => q) π →
  ∃ (E : σ → characteristic_locus → ZMod q) (I' : Finset prime_measure_index), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set prime_measure_index) ∪ I')) ∧ modular_event_bound q Z E π

def residue_measure_comparison_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p π : ℝ), modular_event_bound q Z E p → residue_family_comparison_1 Z Z' π →
  modular_event_bound q Z' E (p + π)

def modular_density_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p : ℝ), modular_event_bound q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : configuration_permutation_subgroup, modular_event_bound q (permute_configuration_1 g Z) (fun α => prime_power_lift_condition_reindex g (E α)) p

def residue_mass_condition : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p : ℝ)
  (Y : τ → residue_measure) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  modular_event_bound q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  modular_event_bound q Y (fun β ω => Φ (fun α => E α ω) β) p

def modular_measure_compatibility_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  modular_event_bound q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  modular_event_bound q (residue_pair_transform Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def residue_measure_uniformity : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (E' : σ → characteristic_locus → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → modular_event_bound q (residue_pair_transform Z α γ β χ) E' p →
  ∃ E, modular_event_bound q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def modular_measure_estimate_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p : ℝ), modular_event_bound q Z E p →
  ∀ e : τ ↪ σ, modular_event_bound q (Z ∘ e) (E ∘ e) p

def residue_measure_concentration : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → residue_measure) (E E' : σ → characteristic_locus → ZMod q) (p p' : ℝ), modular_event_bound q Z E p → modular_event_bound q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  PrimeLocalAnalysis.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem residue_measure_exp_bound : residue_measure_condition_7 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (FinitePrimeMeasures.product_measure_le_weighted_bound hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => exists_threshold_for_log_bound (z α))).trans (add_le_add ht ?_)
  refine (weighted_valuation_le_sum z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_mod_one, weighted_family_self, le_refl]
  · exact residue_measure_error_le (z α) (hQ α)

theorem finite_residue_measure_bound : residue_measure_bound_1 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := FinitePrimeMeasures.modular_reduction_distribution (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem residue_finset_estimate : modular_measure_invariance := by
  intro σ _ _ q _ Z I K π int_109 hR
  obtain ⟨E₀, J, hd, h_loc_16118, blo_104⟩ := PrimeLocalAnalysis.finsupp_dual_coordinate_relation (σ → ZMod q) (I ∪ K)
  have h_loc_2236 : DependsOn E₀ ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    (PrimeLocalAnalysis.FiniteMeasureModels.depends_on_of_finite_support blo_104).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (int_109 α fun i hi => e i (by simp [hi]))
  have mul_mem_both : Loc fun ω α => Z α ω % (q : ℤ) :=
    (PrimeLocalAnalysis.Loc.wei_100 fun α => ⟨I, int_109 α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_loc_16118.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := PrimeLocalAnalysis.exists_residue_coupling_1 h_loc_2236 hZc
    (ε := valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q)) fun A => by
      rw [← FinitePrimeMeasures.map_integer_coordinates_eq_pi_1 h_loc_16118, measure_pair_bound_comm]
      have h := (abs_sub_le_iff.1 (abs_measure_sub_le_bound (IntegralFieldRealization.map fun ω α => ((E₀ ω α).val : ℤ))
        (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_loc lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_loc mul_mem_both) MeasurableSet.of_discrete] at h
      simpa [thi_100] using h
  have wed_100 := PrimeLocalAnalysis.FiniteMeasureModels.depends_on_reindexed_set hg h_loc_2236
  refine ⟨fun α ω => prime_power_lift_condition_reindex g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (wed_100 fun i hi => e i (by simpa using hi)) α,
    h_loc_16118.prime_power_lift_condition_reindex g, (FinitePrimeMeasures.event_functional_mono fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem measure_or_le_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem residue_measure_formula : residue_measure_comparison_2 := by
  intro σ _ _ q _ Z Z' E p π h int_109
  refine ⟨h.1, (FinitePrimeMeasures.event_functional_mono fun ω ⟨α, hα⟩ => ?_).trans
    ((measure_or_le_add _ _).trans (add_le_add h.2 int_109))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem finite_residue_type_property : modular_density_bound := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.exi_114 (PrimeLocalAnalysis.Loc.wei_100 hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.prime_power_lift_condition_reindex g, (PrimeLocalAnalysis.frame_matrix_reindex_eq g hA).le.trans h.2⟩

theorem residue_mass_condition_holds : residue_mass_condition := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs int_109
  refine ⟨h.1.comp (PrimeLocalAnalysis.prime_condition_of_surjective Φ hs),
    (FinitePrimeMeasures.event_functional_mono fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (int_109 ω)) β)

theorem finite_residue_principle : modular_measure_compatibility_1 := by
  intro σ _ _ q _ Z E p α γ β χ h eva_108 hu
  have int_109 : ∀ ω, FinitePrimeMeasures.weighted_univariate_substitution α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (residue_pair_transform Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [FinitePrimeMeasures.weighted_univariate_substitution, residue_pair_transform]
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, residue_pair_transform, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => FinitePrimeMeasures.weighted_univariate_substitution α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [FinitePrimeMeasures.weighted_univariate_substitution]
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, hδ]
  rw [hE]
  exact residue_mass_condition_holds q Z E p _ _ h (FinitePrimeMeasures.weighted_substitution_surjective eva_108 hu _) int_109

theorem residue_measure_criterion : residue_measure_uniformity := by
  intro σ _ _ q _ Z E' p α γ β χ eva_108 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_loc_2627 : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have int_109 : ∀ ω, FinitePrimeMeasures.weighted_univariate_substitution α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (residue_pair_transform Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [FinitePrimeMeasures.weighted_univariate_substitution, residue_pair_transform, Function.update_apply, eva_108.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, residue_pair_transform, hδ]
  refine ⟨fun δ ω => FinitePrimeMeasures.weighted_univariate_substitution α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    residue_mass_condition_holds q _ E' p Z _ h (FinitePrimeMeasures.weighted_substitution_surjective eva_108 h_loc_2627 _) int_109, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [FinitePrimeMeasures.weighted_univariate_substitution, Function.update_apply, eva_108.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [FinitePrimeMeasures.weighted_univariate_substitution, hδ]

theorem finite_residue_measure_bound_1 : modular_measure_estimate_2 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact residue_mass_condition_holds q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem finite_residue_measure_bound_3 : residue_measure_concentration := by
  intro σ _ _ q _ Z E E' p p' hE hle_121 hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).exi_114 (hle_121.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have exists_uniform_approximation_exponent := PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log hloc 0
  rw [ZMod.card] at exists_uniform_approximation_exponent
  set r := thi_100 fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (FinitePrimeMeasures.event_functional_mono fun ω hω => ?_).trans
      ((measure_or_le_add _ _).trans (add_le_add hE.2 hle_121.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have h_loc_10850 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have exh_100 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr exh_100]

end ExplicitBounds_1
