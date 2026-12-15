module
public import P.InvariantSiegelFamily_M42020
public import P.FoldEqFilterOfZero_M82388
public import P.ZeroFamilyApproximation_M00246
public import P.UltrascaleBounds_M01635
public import P.InvariantPairApproximationSum_M41073
public import P.UniformizationCoord_M01095

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace AdelicIntegration
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem invariant_approximation_extend {sc' : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc' i.1.2 (Alg_100 i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ reindex_coefficients) :
    w.invariant_pair_sum reindex_coefficients J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold FlatUltrafilterModel.invariant_pair_sum
  simp only [hγ, dif_neg, not_false_eq_true]
  exact com_125.finset_sum_character_zero_1 _

def transport_pair_approximation {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.InvariantPairApproximation sc β q b) : w.InvariantPairApproximation sc β q b' :=
  h ▸ J

theorem adjusted_measure_y {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.InvariantPairApproximation sc β q b) : (transport_pair_approximation w h J).Y = J.Y := by
  subst h
  rfl

end AdelicIntegration

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem Inv_100.reindex_supported_approximation {sc sc' : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc' i.1.2 (Alg_100 i.1.1) (a i.1)) (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ sc'.T)
    (h_loc_21728 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, nonnegative_function_family_bound sc.n (a i)) (hε : reindex_coefficients.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * reindex_coefficients.card * sc'.e ≤ sc.e) (h_loc_10555 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (reindex_coefficients.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.extension_set_of_finset * (reindex_coefficients.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (h_le_1058 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.Inv_100 sc ν Alg_100 a o, (∀ γ X, Λ.part γ X = w.invariant_pair_sum reindex_coefficients J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ reindex_coefficients) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, ultrascale_orbit_weight sc a γ = ultrascale_orbit_weight sc' a γ := fun γ => by simp only [ultrascale_orbit_weight, hn]
  have hfg : ∀ γ, galois_profile_scale sc a γ = galois_profile_scale sc' a γ := fun γ => by simp only [galois_profile_scale, hn]
  have adj_101 : 0 ≤ sc.T := by have := sc.hundred_le_thirtieth_power; linarith
  refine ⟨{ part := fun γ => w.invariant_pair_sum reindex_coefficients J γ
            eqv := fun γ => ?_
            preserved_under_nonneg_shift := fun γ X hX => AdelicIntegration.zero_family_approximation w reindex_coefficients ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            parameter_estimate := fun X hX => w.reindex_weights_change_scale hω reindex_coefficients ha0 hs J h_loc_21728 hn hτ hY hε he h_loc_10555 hN hG X hX
            uniform_finset_bound := fun γ X hX => by rw [hfm]; exact AdelicIntegration.zero_pair_approximation_bound w reindex_coefficients ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact AdelicIntegration.invariant_pair_sum_bilinear_form_lower_bound w reindex_coefficients ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ adj_101 hT 2))
            gram := fun γ X hX => by rw [hfg]; exact AdelicIntegration.combine_pair_approximations w reindex_coefficients ha0 J hc ho γ hX
            norm_sq_eq_step_sum := fun γ X hX => by
              rw [← hn, ← hY]
              exact AdelicIntegration.finite_support_pair_approximation w reindex_coefficients ha0 J hc ho γ hX h_le_1058 }, fun γ X => rfl,
    fun γ hγ => AdelicIntegration.invariant_approximation_extend w reindex_coefficients J hγ⟩
  · intro g E hE
    unfold FlatUltrafilterModel.invariant_pair_sum
    rw [smul_finset_sum_character_1]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact pri_109 g
  · intro g hg
    unfold FlatUltrafilterModel.invariant_pair_sum
    rw [smul_finset_sum_character_1]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact pri_109 g

open Classical in
def galois_reindex_weights {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos translation_domain_condition 0 i.1 else 0

end FlatUltrafilterModel

namespace AdelicIntegration
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
def position_automorphism_pairs {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem mem_position_pairs_iff {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ position_automorphism_pairs pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold position_automorphism_pairs
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_position_automorphism_pairs {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (position_automorphism_pairs pos σ).card = Fintype.card κ := by
  classical
  unfold position_automorphism_pairs
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem galois_reindex_weights_apply {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) (α : κ) : FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition (pos α, σ) = translation_domain_condition α := by
  unfold FlatUltrafilterModel.galois_reindex_weights
  rw [if_pos rfl]
  exact hpos.extend_apply translation_domain_condition 0 α

theorem galois_reindex_weights_eq_zero {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ position_automorphism_pairs pos σ, FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition i = 0 := by
  intro i hi
  unfold FlatUltrafilterModel.galois_reindex_weights
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((mem_position_pairs_iff pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def reindex_invariant_pair {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.SmallRangeSequence fun α => Alg_100 (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.InvariantPairApproximation rational_scale_1 p.2 (Alg_100 p.1) (FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition p) := by
  subst hp
  exact transport_pair_approximation w (galois_reindex_weights_apply hpos σ translation_domain_condition α).symm (U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2)

def reindex_translation_family {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.SmallRangeSequence fun α => Alg_100 (pos α)) :
    ∀ i : position_automorphism_pairs pos σ, w.InvariantPairApproximation rational_scale_1 i.1.2 (Alg_100 i.1.1) (FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition i.1) := fun i =>
  reindex_invariant_pair w U hpos hN ((mem_position_pairs_iff pos σ i.1).1 i.2).choose i.1 ((mem_position_pairs_iff pos σ i.1).1 i.2).choose_spec

theorem injective_position_reindex {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.SmallRangeSequence fun α => Alg_100 (pos α)) (α : κ) (h : (pos α, σ) ∈ position_automorphism_pairs pos σ) :
    (reindex_translation_family w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (reindex_invariant_pair w U hpos hN α' (pos α, σ) hp).Y = (U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact adjusted_measure_y w _ _
  exact key _ _

end AdelicIntegration

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem UltrascaleGrowthEstimates.pro_100 {sc rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.SmallRangeSequence fun α => Alg_100 (pos α)) (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ rational_scale_1.T)
    (h_loc_21728 : rational_scale_1.ω = sc.ω) (hn : rational_scale_1.n = sc.n) (hτ : rational_scale_1.τ = sc.τ) (hY : rational_scale_1.Y = sc.Y) (hT : sc.T ≤ rational_scale_1.T)
    (hs : ∀ α, nonnegative_function_family_bound sc.n (translation_domain_condition α)) (hε : Fintype.card κ * rational_scale_1.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * rational_scale_1.e ≤ sc.e) (h_loc_10555 : Real.log (rational_scale_1.G / rational_scale_1.e) ≤ sc.T)
    (h_loc_17465 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.extension_set_of_finset * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * rational_scale_1.G ≤ sc.G) {o : ℝ} (h_le_1058 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * rational_scale_1.e * rational_scale_1.T ^ 2 ≤ o) :
    ∃ Λ : w.Inv_100 sc ν Alg_100 (galois_reindex_weights pos σ translation_domain_condition) o,
      (∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun t α => X (pos α) t) →
        Λ.field_range_le_of_ratios_generate X = U.small_range_observable (fun α => Alg_100 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := AdelicIntegration.card_position_automorphism_pairs (L := L) hpos σ
  have hs' : ∀ i, nonnegative_function_family_bound sc.n (galois_reindex_weights pos σ translation_domain_condition i) := by
    intro i
    by_cases hi : i ∈ AdelicIntegration.position_automorphism_pairs pos σ
    · obtain ⟨α, rfl⟩ := (AdelicIntegration.mem_position_pairs_iff pos σ i).1 hi
      rw [AdelicIntegration.galois_reindex_weights_apply hpos σ translation_domain_condition α]
      exact hs α
    · rw [AdelicIntegration.galois_reindex_weights_eq_zero pos σ translation_domain_condition i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have h_loc_6909 : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ AdelicIntegration.position_automorphism_pairs pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (AdelicIntegration.mem_position_pairs_iff pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, shear_error_le_max, house_zero_2⟩ := Inv_100.reindex_supported_approximation w (AdelicIntegration.position_automorphism_pairs pos σ) (AdelicIntegration.galois_reindex_weights_eq_zero pos σ translation_domain_condition)
    (AdelicIntegration.reindex_translation_family w U hpos hN) hω hc h_loc_21728 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) h_loc_10555 (by rw [hcard]; exact h_loc_17465) (by rw [hcard]; exact hG) h_le_1058 ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => house_zero_2 γ (h_loc_6909 γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses w.toMaskedCoefficientBounds.toExt
  have h_loc_20584 := (joint_iff_marginals_and_independence (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_20584.2 (x := y) fun α =>
    ⟨(U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2).preserved_under_nonneg_shift _ (h_loc_20584.1 α),
      (U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2).fix _ (h_loc_20584.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.invariant_pair_sum (AdelicIntegration.position_automorphism_pairs pos σ) (AdelicIntegration.reindex_translation_family w U hpos hN) γ (X γ)
    with hf
  have h_loc_15643 : ∀ α, f (pos α) = y α := by
    intro α
    have outside_exceptional_primes : ∀ τ', ((pos α, τ') ∈ AdelicIntegration.position_automorphism_pairs pos σ ↔ τ' = σ) := by
      intro τ'
      rw [AdelicIntegration.mem_position_pairs_iff]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show prime_power_fiber_scaling_finset_sum Finset.univ _ = y α
    refine (congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun τ' => ?_)).trans (?_ : prime_power_fiber_scaling_finset_sum Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((outside_exceptional_primes _).2 rfl), if_pos rfl, AdelicIntegration.injective_position_reindex]
      · rw [dif_neg (fun h' => h ((outside_exceptional_primes _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact h_loc_5357.zero
    rw [com_125.finset_difference_induction h_loc_5357 _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [prime_power_fiber_scaling_finset_sum]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [h_loc_15643]
      exact hmem α
    · rw [hf]
      simp only
      rw [AdelicIntegration.invariant_approximation_extend w _ _ (h_loc_6909 γ hγ)]
      exact h_loc_5357.zero
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Λ.field_range_le_of_ratios_generate X = prime_power_fiber_scaling_finset_sum Finset.univ f := by
    unfold Inv_100.field_range_le_of_ratios_generate
    simp only [shear_error_le_max, hf]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, com_125.finset_difference_induction h_loc_5357 f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← com_125.metric_cone_finite_family_bound h_loc_5357 f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold UltrascaleGrowthEstimates.small_range_observable
    exact congrArg _ (funext h_loc_15643)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [AdelicIntegration.invariant_approximation_extend w _ _ (h_loc_6909 γ hr)]
    rfl

variable {w} in
def UltrascaleGrowthEstimates.Num_100 {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) (sc : RationalUltrascale) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.SmallRangeSequence fun α => Alg_100 (pos α),
    ∃ Λ : w.Inv_100 sc ν Alg_100 (galois_reindex_weights pos σ translation_domain_condition) o,
      (∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun t α => X (pos α) t) →
        Λ.field_range_le_of_ratios_generate X = U.small_range_observable (fun α => Alg_100 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem UltrascaleGrowthEstimates.lie_word_functional_of_index_bounds {sc rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ rational_scale_1.T)
    (h_loc_21728 : rational_scale_1.ω = sc.ω) (hn : rational_scale_1.n = sc.n) (hτ : rational_scale_1.τ = sc.τ) (hY : rational_scale_1.Y = sc.Y) (hT : sc.T ≤ rational_scale_1.T)
    (hs : ∀ α, nonnegative_function_family_bound sc.n (translation_domain_condition α)) (hε : Fintype.card κ * rational_scale_1.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * rational_scale_1.e ≤ sc.e) (h_loc_10555 : Real.log (rational_scale_1.G / rational_scale_1.e) ≤ sc.T)
    (h_loc_17465 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.extension_set_of_finset * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * rational_scale_1.G ≤ sc.G) {o : ℝ} (h_le_1058 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * rational_scale_1.e * rational_scale_1.T ^ 2 ≤ o) :
    U.Num_100 sc o := by
  intro ν _ _ Alg_100 _ pos hpos hN
  exact UltrascaleGrowthEstimates.pro_100 w U pos hpos hN hω hc h_loc_21728 hn hτ hY hT hs hε he h_loc_10555 h_loc_17465 hG h_le_1058 ho

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
