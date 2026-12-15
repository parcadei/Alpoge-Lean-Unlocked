module

public import P.ExistsComplementOfEquivariant_M30425

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (residue_digits_bijective joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def prime_power_digit_equiv_1 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (residue_digits_bijective n)

theorem digit_equiv_symm_apply {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    admissible_ray_of_local_bounds p i ((prime_power_digit_equiv_1 p n).symm v) = v ⟨i, hi⟩ := by
  simpa [prime_power_digit_equiv_1] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (residue_digits_bijective (p := p) n) v) ⟨i, hi⟩

private theorem indicator_transform_digit (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ (prime_power_digit_equiv_1 p n).symm ∘ E) = D.indicator_transform_at_six (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => digit_equiv_symm_apply hi _)

def weighted_residue_element (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → Fin n → ZMod p) : W.M.F :=
  residue_profile_mem D n γ ((prime_power_digit_equiv_1 p n).symm ∘ E)

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i))
  (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) {E E' : characteristic_locus → Fin n → ZMod p}

omit [W.IsDense] in
theorem weighted_residue_eq_character_sum {E : characteristic_locus → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.indicator_transform_at_six (γ i) (fun ω => E ω i) = u i) :
    weighted_residue_element D γ E = prime_power_fiber_scaling_finset_sum (Finset.range n) u :=
  finset_sum_character_congr_1 fun i hi => (indicator_transform_digit D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem weighted_residue_one (hE : siegel_uniformization_1 E) : weighted_residue_element D (fun _ => 1) E = witt_lift_matrix_condition W E := by
  rw [weighted_residue_element, residue_profile_one (D := D) (hE.comp (uniform_fibers_of_equiv _))]
  unfold witt_lift_matrix_condition; congr 2; ext a b; exact (prime_power_digit_equiv_1 p n).symm.injective.eq_iff

theorem weighted_residue_mem (hE : siegel_uniformization_1 E) : ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → weighted_residue_element D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, h_loc_5357, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, h_loc_5357, fun γ hγ => (box_cone_of_additive_pairing h_loc_5357).prime_power_fiber_scaling_finset_sum fun i hi =>
    (indicator_transform_digit D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem equivariant_filtration_assignment : EquivariantFiltrationAssignment (weighted_residue_element (n := n) D γ) := by
  have h := residue_profile_equivariant (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (uniform_fibers_of_equiv _), fun _ hE => h.preserved_under_nonneg_shift _ (hE.comp (uniform_fibers_of_equiv _))⟩

theorem weighted_residue_neg (hE : siegel_uniformization_1 E) : weighted_residue_element D γ (fun ω => -E ω) = weighted_residue_element D γ E := by
  have hc := ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE).1
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [indicator_transform_digit D γ _ hi, indicator_transform_digit D γ _ hi]
  simpa [neg_one_mul] using D.exists_adjoin_coeffs_of_valuation_cover (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem weighted_residue_element_add (hE : siegel_uniformization_1 E) : weighted_residue_element D (γ + γ') E = weighted_residue_element D γ E ⊞₂ weighted_residue_element D γ' E :=
  (residue_profile_add_smul (D := D) hγ hγ' 0 (hE.comp (uniform_fibers_of_equiv _))).1

theorem indicator_transform_add (hE : siegel_uniformization_1 (exi_114 E E')) : weighted_residue_element D γ E ⊞₂ weighted_residue_element D γ' E' = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i =>
    D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ (prime_power_digit_equiv_1 p n).symm ∘ E) ⊞₂
      D.indicator_transform_at_six (γ' i) (admissible_ray_of_local_bounds p i ∘ (prime_power_digit_equiv_1 p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → characteristic_locus → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : siegel_uniformization_1 fun ω α => F α ω := by
    convert hE.comp
      (uniform_fibers_of_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, h_loc_5357, mem, -, -⟩ := D.flat hF
  refine pair_finset_sum h_loc_5357 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [indicator_transform_digit D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [indicator_transform_digit D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem weighted_residue_mono (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (weighted_residue_element (n := n) D γ) (weighted_residue_element D γ') := by
  intro E E' hE
  have int_109 : siegel_uniformization_1 fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (uniform_fibers_of_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((joint_iff_marginals_and_independence (E := fun α ω => (E ω α, E' ω α))).1 int_109).1
  rw [indicator_transform_add D hγ hγ' (finite_group_coordinate_comparison (siegel_uniformization_sum_transfer hE)), indicator_transform_add D hγ hγ' hE]
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [indicator_transform_digit D γ _ hi, indicator_transform_digit D γ' _ hi, indicator_transform_digit D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem weighted_residue_filtration_bound {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, γ i μ ≤ ϱ) (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (weighted_residue_element D γ E' ⊞₂ weighted_residue_element D γ' fun ω => E ω + E' ω) = weighted_residue_element D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have h_loc_393 : ∀ i, measurable_bounded_on_fundamental_interval p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, measurable_bounded_on_fundamental_interval p ((γ' - δ) i) := fun i => (hγ' i).fg_adjoin_and_is_transcendence_basis (h_loc_393 i).1
  have function_subring_on : ∀ i, measurable_bounded_on_fundamental_interval p ((γ - δ) i) := fun i => (hγ i).fg_adjoin_and_is_transcendence_basis (h_loc_393 i).1
  have pa : ∀ i, measurable_bounded_on_fundamental_interval p (α i) := fun i => (function_subring_on i).smul ϱ⁻¹
  have pc : ∀ i, measurable_bounded_on_fundamental_interval p ((1 - α) i) := fun i => (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (pa i).1
  have hle_121 := uniformization_right hE
  have scaled_matrix_intertwining : ∀ u : characteristic_locus → Fin n → ZMod p, siegel_uniformization_1 u →
      weighted_residue_element D γ' u = weighted_residue_element D δ u ⊞₂ weighted_residue_element D (γ' - δ) u := fun u hu => by
    rw [← weighted_residue_element_add D h_loc_393 pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have valuation_aeval_eq_one_map : weighted_residue_element D γ E' = weighted_residue_element D δ E' ⊞₂ ϱ • weighted_residue_element D α E' := by
    have hs : ϱ • weighted_residue_element D α E' = weighted_residue_element D (ϱ • α) E' :=
      (residue_profile_add_smul (D := D) pa pa ϱ (hle_121.comp (uniform_fibers_of_equiv _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← weighted_residue_element_add D h_loc_393 function_subring_on hle_121]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : characteristic_locus → Fin n → ZMod p) (hu : siegel_uniformization_1 u) : weighted_residue_element D α u ⊞₂ weighted_residue_element D (1 - α) u = witt_lift_matrix_condition W u := by
    rw [← weighted_residue_element_add D pa pc hu, ← weighted_residue_one D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (h_loc_1054 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining _ (uniformization_right (uniformization_add_left hE))]
  refine equivariant_order_comparison (equivariant_filtration_assignment D pa) (equivariant_filtration_assignment D pc) (equivariant_filtration_assignment D h_loc_393) (equivariant_filtration_assignment D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (weighted_residue_mono D pc pc fun _ _ => le_rfl)
    (weighted_residue_mono D h_loc_393 h_loc_393 fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => weighted_residue_neg D h_loc_393 hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← scaled_matrix_intertwining _ hu, ← scaled_matrix_intertwining _ (hu.prime_power_lift_condition_reindex g)]; exact (equivariant_filtration_assignment D hγ').eqv g u hu
  · rw [← scaled_matrix_intertwining _ hu]; exact (equivariant_filtration_assignment D hγ').preserved_under_nonneg_shift u hu
  · dsimp only; rw [← scaled_matrix_intertwining _ (uniformization_right hu)]; exact weighted_residue_mono D h_loc_393 hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, h_loc_5357, m⟩ := weighted_residue_mem D hu
    rw [← compl u hu]; exact (h_loc_5357.add _ (m _ pa) _ (m _ pc) _ (m _ h_loc_393)).le
  · obtain ⟨𝒦, h_loc_5357, m⟩ := weighted_residue_mem D hu
    rw [← compl u hu, h_loc_5357.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (residue_profile_add_smul (D := D) (j := n) pb pa 0 (hu.comp (uniform_fibers_of_equiv (prime_power_digit_equiv_1 p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change matrix_family_bilinear_form (weighted_residue_element D (γ' - δ) u) (weighted_residue_element D α u) = 0 at this
    rw [this, zero_add]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
