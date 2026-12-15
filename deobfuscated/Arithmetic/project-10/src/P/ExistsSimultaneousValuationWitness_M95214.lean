module

public import P.HomogeneousMonomialCircuit_M94873

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

theorem bounded_polar_family_criterion {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, AdditivePairingCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ α, matrix_family_bilinear_form (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_independent_subset_rank_bound Unit (Loc.wei_100 h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    independent_box_cone_estimate h ind.symm (fun α => (flat α).box_cone_generated) hN hx hx' (box_cone_and_is_closed_of_bounded_parameters Z').1.zero (box_cone_and_is_closed_of_bounded_parameters Z').1.zero
  simp only [box_zero_eq_top, bilinear_form_zero_left, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = prime_power_fiber_scaling_finset_sum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (finset_sum_character_eq_zero fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_finset_sum_character c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).sum_character_eq_single (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace PrimeResidueMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) {σ : Type} [Fintype σ]

def exists_simultaneous_valuation_witness (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => reduction_of_interval_quotients T (fun q => a (α, q)) (E α)

theorem simultaneous_witness_unit (E : characteristic_locus → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    exists_simultaneous_valuation_witness T (fun _ : Unit => E) a = reduction_of_interval_quotients T (fun q => a ((), q)) E := by
  rw [exists_simultaneous_valuation_witness, Finset.univ_unique, finset_sum_character_singleton]

variable [DecidableEq σ] [W.IsDense] (h : SeparatedPrimeScales p η Λ) {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
include h hE

theorem quotient_bilinear_form : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α a, reduction_of_interval_quotients T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
    ∀ a b, matrix_family_bilinear_form (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) = ∑ α, matrix_family_bilinear_form (reduction_of_interval_quotients T (fun q => a (α, q)) (E α))
      (reduction_of_interval_quotients T (fun q => b (α, q)) (E α)) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := joint_iff_marginals_and_independence.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    bounded_polar_family_criterion ind (fun α => additive_pairing_cone T (eventually_norm_sub_fderiv_le_second_variable α) h) fun α x hx => polar_and_bounded_of_mem_cone (eventually_norm_sub_fderiv_le_second_variable α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (convex_combination_mem_unit_interval T _ a), hN, fun a b =>
    prod _ _ (fun α => convex_combination_mem_unit_interval T _ _) fun α => convex_combination_mem_unit_interval T _ _⟩

theorem weighted_construction_add (a b : σ × Λ × Fin n → ℝ≥0) : exists_simultaneous_valuation_witness T E (a + b) = exists_simultaneous_valuation_witness T E a ⊞₂ exists_simultaneous_valuation_witness T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := quotient_bilinear_form T h hE
  rw [exists_simultaneous_valuation_witness, exists_simultaneous_valuation_witness, exists_simultaneous_valuation_witness, ← flat.pair_finset_sum (fun α _ => mem α _) fun α _ => mem α _]
  exact finset_sum_character_congr_1 fun α _ => weierstrass_operator_add T ((joint_iff_marginals_and_independence.1 hE).1 α) h _ _

theorem pairing_eq_sum_min_indices (a b : σ × Λ × Fin n → ℝ≥0) : matrix_family_bilinear_form (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := quotient_bilinear_form T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => window_pairing_eq_sum_min T ((joint_iff_marginals_and_independence.1 hE).1 α) h _ _

theorem valuation_witness_reindex_1 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : exists_simultaneous_valuation_witness T E a = exists_simultaneous_valuation_witness T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := quotient_bilinear_form T h hE
  exact flat.sum_character_equiv i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, valuation_witness_zero]

theorem simultaneous_witness_bounds (a : σ × Λ × Fin n → ℝ≥0) : mem_polar_cone_1 (exists_simultaneous_valuation_witness T E a) ∧ bou_100 (fun ω α => E α ω) (exists_simultaneous_valuation_witness T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := quotient_bilinear_form T h hE
  hN _ (flat.finset_sum_mem_cone fun α _ => mem α _)

theorem sum_erase_pair_bound {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : exists_simultaneous_valuation_witness T E a =
    (reduction_of_interval_quotients T (fun q => a (α, q)) (E α) ⊞₂ reduction_of_interval_quotients T (fun q => a (γ, q)) (E γ)) ⊞₂
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase α).erase γ) fun δ => reduction_of_interval_quotients T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := quotient_bilinear_form T h hE
  flat.sum_eq_pair_add_sum_erase e fun δ => mem δ _

omit h [W.IsDense] in
theorem uniformization_pair_of_ne {α γ : σ} (e : α ≠ γ) : siegel_uniformization_1 (exi_114 (E α) (E γ)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem siegel_uniformization_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (prime_condition_of_surjective f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem witness_update_of_weight_le (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, chart_comparison_of_graded_generators (fun q => a (α, q)) l (m + i) ≤ chart_comparison_of_graded_generators (fun q => a (γ, q)) l m) :
    exists_simultaneous_valuation_witness T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = exists_simultaneous_valuation_witness T E a := by
  have two := uniformization_pair_of_ne hE e
  rw [sum_erase_pair_bound T h (siegel_uniformization_update hE e β _) e, sum_erase_pair_bound T h hE e, Function.update_self, Function.update_of_ne e.symm,
    shifted_tail_comparison T h i χ ha _ _ (by simpa using siegel_uniformization_unit_shear two β 0), interval_reduction_scale T _ β (uniform_pair_iff.1 two).1]
  refine congrArg _ (finset_sum_character_congr_1 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem dist_sum_sq_eq {Δ : Type} {Z : characteristic_locus → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : bou_100 Z y) (hy' : bou_100 Z y') :
    dist (exists_simultaneous_valuation_witness T E a ⊞₂ y) (exists_simultaneous_valuation_witness T E b ⊞₂ y') ^ 2 = dist (exists_simultaneous_valuation_witness T E a) (exists_simultaneous_valuation_witness T E b) ^ 2 + dist y y' ^ 2 :=
  (polar_cone_of_indep ind (simultaneous_witness_bounds T h hE a).1 (simultaneous_witness_bounds T h hE b).1 (weighted_construction_add T h hE a b ▸ (simultaneous_witness_bounds T h hE _).1)
    (simultaneous_witness_bounds T h hE a).2 (simultaneous_witness_bounds T h hE b).2 hy hy').1

private theorem valuation_witness_profile_comparison (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, measurable_bounded_on_fundamental_interval p (γ α i)) ∧ SquareCornerBounds Ξ (exists_simultaneous_valuation_witness T E a) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (γ α) (E α)) := by
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => measurable_bounded_zero, square_corner_zero_iff_eq.2 (finset_sum_character_congr_1 fun α _ => ?_)⟩
    rw [reduction_of_interval_quotients, residue_profile_mem, Finset.univ_eq_empty, sum_character_empty, Finset.range_zero, sum_character_empty]
  | succ m =>
    have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
    have digit_zero_one : ∀ α i, linear_combination_digit i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = admissible_ray_of_local_bounds p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
      have d₁ : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [admissible_ray_of_local_bounds, ZMod.val_one]
      funext ω
      simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite (admissible_ray_of_local_bounds p 0), d₀, d₁]
    have frame_vanishing_and_independence : ∀ α i, measurable_bounded_on_fundamental_interval p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • window_indicator η q.1 else 0) :=
      fun α i => measurable_bounded_weighted_sum fun q _ => by
        split_ifs
        exacts [(window_indicator_measurable_bounded_1 _ _).smul _, measurable_bounded_zero]
    have := exists_chart_for_parameter_fiber hE 1 isUnit_one _ frame_vanishing_and_independence (fun α => reduction_of_interval_quotients T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (interval_reduction_equivariant T h _).eqv.exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α))
      (fun α => by rw [one]; exact window_profile_sum_identity T (eventually_norm_sub_fderiv_le_second_variable α) h _) hp
    simp only [digit_zero_one] at this
    exact ⟨_, _, frame_vanishing_and_independence, this⟩

theorem even_moment_double_factorial_bound (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : filtration_integrability_condition (exists_simultaneous_valuation_witness T E a) := by
  obtain ⟨Ξ, γ, hγ, mab_100⟩ := valuation_witness_profile_comparison T h hE hp a
  have digits := siegel_uniformization_digits hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) digits
  have sub := D.integrable_character_sum hp (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.sum_character_prod_type fun q => mem _ q (hγ _ _)] at sub
  rw [finset_sum_character_congr_1 (u := fun α => residue_profile_mem D n (γ α) (E α)) fun α _ =>
    flat.character_sum_range_eq_fin fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at mab_100
  rwa [filtration_integrability_condition, mab_100.exists_computable_theta_level.1, mab_100.exists_computable_theta_level.2.1]

end PrimeResidueMeasures
end Ari_102.PrimeLocalAnalysis
