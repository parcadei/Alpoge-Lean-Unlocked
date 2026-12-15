module

public import P.ProjectiveWeightedValue_M69870
public import P.UniformizationRowSum_M01645
public import P.PrimeWeightEstimateOfInjective_M86313
import P.WeightDifferenceBound_M04597
import P.PolynomialExpressionBoundMapOfMonomial_M47207
import P.EventFunctionalMono_M01722
import P.LieRepresentationOfAdjointGeneration_M09290
import P.ExistsSimultaneousValuationWitness_M47222

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform MeasureIntegrability_1

section projective_valuation_matrix_condition

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}

private theorem distinct_prime_weight_comparison {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → characteristic_locus → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    residue_pair_measure_1 S n b E i j s =
      Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold residue_pair_measure_1 row_transvection
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem siegel_uniformization_unit_shear {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures.siegel_uniformization_update hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem sum_comp_update_update {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end projective_valuation_matrix_condition

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem support_interval (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    let x := residue_pair_measure_1 S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, isi_100 (x s) ^ 2 = prime_power_weight_bound p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * prime_power_weight_bound p n b - 2 * N.card * projective_profile_pairing p n (b none) (b (some (.inr j))) ≤
      isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2) ∧
    ∀ s : ℤ, dist (real_place_factor p N (projective_weighted_value x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * pair_indexed_matrix * T := by
  intro x
  have eva_108 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => distinct_prime_weight_comparison S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), siegel_uniformization_1 fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := siegel_uniformization_unit_shear hE eva_108
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.witness_update_of_weight_le S hb eva_108 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne eva_108.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have matrix_comparison_of_local_data : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := eva_108.symm
  have hac : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (weight_difference_bound m μ h0).2
  have h_loc_4672 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v wed_100 h => h_loc_20540 (h ▸ wed_100)
  have int_109 : Indep (fun ω α => E α ω) (fun _ : characteristic_locus => ()) := Ari_102.PrimeLocalAnalysis.ResidueSums.indep_const_of_loc hE.1
  have hy : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _
  have hL : ∀ r, real_place_factor p N (projective_weighted_value x) r = real_place_factor p N (fun v => Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => Function.update
      (fun α => E α ω) none (projective_linear_combination (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.real_place_factor_congr_1 N r fun v wed_100 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd wed_100 h_loc_20540
    | coe w =>
      rw [Ari_102.MetricCone.box_zero_eq_top]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.combined_scale_bound N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have h_loc_11649 : ∀ w : ZMod p, real_place_factor p N (projective_weighted_value x) w = (N.card : ℝ≥0) • Cone.homogeneous_mem_span_of_degree_gt S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.projective_profile_separation_bound S hW hb eva_108 hac hk hd h_loc_4672 hE int_109 hy w).trans ?_
    rw [Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.finite_point_modification_zero_1, Ari_102.MetricCone.box_zero_eq_top]
    simp only [Int.cast_natCast]
    rfl
  have h_lt_380 : (0 : ℝ) < N.card := by exact_mod_cast matrix_comparison_of_local_data
  have exh_100 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← Ari_102.MetricCone.pairing_self_eq_norm_sq, Cone.bilinear_form_eq_sum S hb hb (hU _)]
    rfl
  · rw [Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.real_place_factor_congr N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.prime_weight_comparison_of_card S hW hb eva_108 hac hk hd h_loc_4672 hE int_109 hy 0).symm
    rw [Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.finite_point_modification_zero_1]
    have h0 : isi_100 (0 : W.M.F) = 0 := by simp [isi_100]
    have hs := sum_comp_update_update b eva_108 (b none - t) (b (some (.inr j)) + t) (fun a => Cone.sum_100 p n a a)
    rw [h0, hs]
    have hg := weight_difference_bound_1 (p := p) (n := n) hW matrix_comparison_of_local_data hlo (hb none) (hb _) (fun m μ => hint m μ) weight_difference_bound
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * projective_profile_pairing p n (b none) (b (some (.inr j)))) =
        2 * N.card * projective_profile_pairing p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold prime_power_weight_bound
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have com_102 : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ com_102, h_loc_11649, hxs, Ari_102.MetricCone.dist_smul_smul, NNReal.coe_natCast]
    have hst := difference_support_and_lower_bound matrix_comparison_of_local_data hlo hlh (hb none) (hb _) (fun m μ => hint m μ) weight_difference_bound
    have hA : ∀ β, nonnegative_function_family_bound n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne eva_108] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := combined_scale_add_bound (a := b none) (c := b (some (.inr j))) matrix_comparison_of_local_data hlo hlh weight_difference_bound m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have exc_101 := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg exc_101]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne eva_108, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg exc_101]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) h_lt_380.le
    have hsum : ∑ β, Cone.subspace_comparison p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.subspace_comparison p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => integral_weight_support_bound (exists_ad_nilpotent_eigenvector_of_row_pairings β)
        _ = _ := by simp
    have key := (Cone.squared_distance_eq_sum S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.homogeneous_mem_span_of_degree_gt S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have h_loc_24386 : 0 ≤ X := dist_nonneg
    have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have h_loc_14674 : hi ^ 2 ≤ pair_indexed_matrix ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * pair_indexed_matrix) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * pair_indexed_matrix ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) h_loc_14674 (sq_nonneg _) (by positivity)
        _ = (T * pair_indexed_matrix) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end com_125
