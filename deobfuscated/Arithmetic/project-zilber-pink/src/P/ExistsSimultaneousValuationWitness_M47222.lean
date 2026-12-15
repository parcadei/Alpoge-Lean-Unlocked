module

public import P.HomogeneousMonomialCircuit_M18918

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
export _root_.Ari_102.PrimeLocalAnalysis.Loc (wei_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
export _root_.Ari_102.PrimeLocalAnalysis.SquareCornerBounds (exists_root_reflection_matrix)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

theorem bounded_polar_family_criterion {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, AdditivePairingCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ α, matrix_family_bilinear_form (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_independent_subset_rank_bound Unit (Loc.wei_100 h.1)
  have z₀ : bou_100 Z' (0 : W.M.F) := (box_cone_and_is_closed_of_bounded_parameters Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    independent_box_cone_estimate h ind.symm (fun α => (flat α).box_cone_generated) hN hx hx' z₀ z₀
  simp only [box_zero_eq_top, bilinear_form_zero_right, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = prime_power_fiber_scaling_finset_sum Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (finset_sum_character_eq_zero fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_finset_sum_character c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).sum_character_eq_single (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace PrimeResidueMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) {σ : Type} [Fintype σ]

def exists_simultaneous_valuation_witness (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => reduction_of_interval_quotients T (fun q => a (α, q)) (E α)

theorem simultaneous_witness_unit (E : characteristic_locus → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    exists_simultaneous_valuation_witness T (fun _ : Unit => E) a = reduction_of_interval_quotients T (fun q => a ((), q)) E := by
  simp [exists_simultaneous_valuation_witness, prime_power_fiber_scaling_finset_sum, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : SeparatedPrimeScales p η Λ) {E : σ → characteristic_locus → ZMod (p ^ n)}
  (hE : siegel_uniformization_1 fun ω α => E α ω)
include h hE

theorem quotient_bilinear_form : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α a, reduction_of_interval_quotients T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
    ∀ a b, matrix_family_bilinear_form (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) = ∑ α, matrix_family_bilinear_form (reduction_of_interval_quotients T (fun q => a (α, q)) (E α))
      (reduction_of_interval_quotients T (fun q => b (α, q)) (E α)) := by
  have hU := (joint_iff_marginals_and_independence.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := bounded_polar_family_criterion (joint_iff_marginals_and_independence.1 hE).2
    (fun α => additive_pairing_cone T (hU α) h) fun α _ hx => polar_and_bounded_of_mem_cone (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (convex_combination_mem_unit_interval T (E α) a), hN, fun a b =>
    hip _ _ (fun α => convex_combination_mem_unit_interval T (E α) _) fun α => convex_combination_mem_unit_interval T (E α) _⟩
theorem weighted_construction_add (a b : σ × Λ × Fin n → ℝ≥0) : exists_simultaneous_valuation_witness T E (a + b) = exists_simultaneous_valuation_witness T E a ⊞₂ exists_simultaneous_valuation_witness T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := quotient_bilinear_form T h hE
  unfold exists_simultaneous_valuation_witness
  rw [← fl.pair_finset_sum (fun α _ => mem α _) fun α _ => mem α _]
  exact finset_sum_character_congr_1 fun α _ => weierstrass_operator_add T ((joint_iff_marginals_and_independence.1 hE).1 α) h _ _
theorem pairing_eq_sum_min_indices (a b : σ × Λ × Fin n → ℝ≥0) : matrix_family_bilinear_form (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η := by
  obtain ⟨-, -, -, -, hip⟩ := quotient_bilinear_form T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => window_pairing_eq_sum_min T ((joint_iff_marginals_and_independence.1 hE).1 α) h _ _
theorem valuation_witness_reindex_1 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    exists_simultaneous_valuation_witness T E a = exists_simultaneous_valuation_witness T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := quotient_bilinear_form T h hE
  refine fl.sum_character_equiv i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact valuation_witness_zero T (E α)
theorem simultaneous_witness_bounds (a : σ × Λ × Fin n → ℝ≥0) :
    mem_polar_cone_1 (exists_simultaneous_valuation_witness T E a) ∧ bou_100 (fun ω α => E α ω) (exists_simultaneous_valuation_witness T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := quotient_bilinear_form T h hE
  exact hN _ (fl.finset_sum_mem_cone fun α _ => mem α _)
theorem sum_erase_pair_bound {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : exists_simultaneous_valuation_witness T E a =
    (reduction_of_interval_quotients T (fun q => a (α, q)) (E α) ⊞₂ reduction_of_interval_quotients T (fun q => a (γ, q)) (E γ)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase γ) fun δ => reduction_of_interval_quotients T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := quotient_bilinear_form T h hE
  exact fl.sum_eq_pair_add_sum_erase e fun δ => mem δ _
omit h [W.IsDense] in
theorem uniformization_pair_of_ne {α γ : σ} (e : α ≠ γ) : siegel_uniformization_1 (exi_114 (E α) (E γ)) :=
  PrimeMeasureTheory_1.uniformization_pair_of_ne hE e
omit h [W.IsDense] in
theorem siegel_uniformization_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (uniform_fibers_of_equiv f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem witness_update_of_weight_le (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, chart_comparison_of_graded_generators (fun q => a (α, q)) l (m + i) ≤ chart_comparison_of_graded_generators (fun q => a (γ, q)) l m) :
    exists_simultaneous_valuation_witness T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      exists_simultaneous_valuation_witness T E a := by
  have hp2 : siegel_uniformization_1 (exi_114 (fun ω => β * E α ω) (E γ)) := by
    simpa using siegel_uniformization_unit_shear (PrimeMeasureTheory_1.uniformization_pair_of_ne hE e) β 0
  have sh := shifted_tail_comparison T h i χ ha _ _ hp2
  rw [interval_reduction_scale T _ β ((joint_iff_marginals_and_independence.1 hE).1 α)] at sh
  rw [sum_erase_pair_bound T h (siegel_uniformization_update hE e β _) e, sum_erase_pair_bound T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact finset_sum_character_congr_1 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem dist_sum_sq_eq {Δ : Type} {Z : characteristic_locus → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : bou_100 Z y) (hy' : bou_100 Z y') :
    dist (exists_simultaneous_valuation_witness T E a ⊞₂ y) (exists_simultaneous_valuation_witness T E b ⊞₂ y') ^ 2 =
      dist (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (joint_iff_marginals_and_independence.1 hE).1
  have d := fun {y y' : W.M.F} (hy : bou_100 Z y) (hy' : bou_100 Z y') => (independent_box_cone_estimate (joint_iff_marginals_and_independence.1 hE).2 ind
    (fun α => (additive_pairing_cone T (hU α) h).box_cone_generated) (fun α _ hx => polar_and_bounded_of_mem_cone (hU α) h hx)
    (fun α => convex_combination_mem_unit_interval T (E α) fun q => a (α, q)) (fun α => convex_combination_mem_unit_interval T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
  simp only [box_zero_eq_top, dist_self] at d₀
  unfold exists_simultaneous_valuation_witness
  rw [d hy hy', d₀]
  ring
private theorem valuation_witness_profile_comparison (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) ∧
      SquareCornerBounds Ξ (exists_simultaneous_valuation_witness T E a) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => measurable_bounded_zero, by simp [exists_simultaneous_valuation_witness, reduction_of_interval_quotients, residue_profile_mem, prime_power_fiber_scaling_finset_sum, SquareCornerBounds.exists_root_reflection_matrix]⟩
  have hU := (joint_iff_marginals_and_independence.1 hE).1
  have hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • window_indicator η q.1 else 0) := fun α i =>
    measurable_bounded_weighted_sum fun q _ => by split_ifs; exacts [(window_indicator_measurable_bounded_1 η q.1).smul _, measurable_bounded_zero]
  have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
  have digit : ∀ α i, linear_combination_digit i ((1 : Matrix σ σ _) α) E = admissible_ray_of_local_bounds p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite (admissible_ray_of_local_bounds p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        PrimeMeasureIndependence.ray_zero_eq_cast]
  have mab_100 := exists_chart_for_parameter_fiber (D := D) hE 1 isUnit_one _ hγ (fun α => reduction_of_interval_quotients T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (polar_and_bounded_of_mem_cone (hU α) h (convex_combination_mem_unit_interval T (E α) _)).2)
    (by simpa only [one] using fun α => window_profile_sum_identity T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at mab_100
  exact ⟨_, _, hγ, mab_100⟩
theorem even_moment_double_factorial_bound (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : filtration_integrability_condition (exists_simultaneous_valuation_witness T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := valuation_witness_profile_comparison T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (PrimeResidueMeasures.siegel_uniformization_digits hE)
  rw [filtration_integrability_condition, hn.exists_computable_theta_level.1, hn.exists_computable_theta_level.2.1]
  simp only [residue_profile_mem, Function.comp_def]
  rw [finset_sum_character_congr_1 fun α _ =>
    flat.character_sum_range_eq_fin (w := fun i => D.indicator_transform_at_six (γ α i) fun ω => admissible_ray_of_local_bounds p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.sum_character_prod_type fun q => mem _ q (hγ q.1 q.2)]
  exact D.integrable_character_sum hp (PrimeResidueMeasures.siegel_uniformization_digits hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end PrimeResidueMeasures
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
