module

public import P.ExistsComplementOfEquivariant_M29664

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def prime_power_digit_equiv_1 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (residue_digits_bijective n)
theorem digit_equiv_symm_apply {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : admissible_ray_of_local_bounds p i ((prime_power_digit_equiv_1 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((prime_power_digit_equiv_1 p n).apply_symm_apply v) ⟨i, hi⟩
def weighted_residue_element (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → Fin n → ZMod p) : W.M.F := residue_profile_mem D n γ ((prime_power_digit_equiv_1 p n).symm ∘ E)

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
  {E E' : characteristic_locus → Fin n → ZMod p}
omit [W.IsDense] in
theorem weighted_residue_eq_character_sum {E : characteristic_locus → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.indicator_transform_at_six (γ i) (fun ω => E ω i) = u i) : weighted_residue_element D γ E = prime_power_fiber_scaling_finset_sum (Finset.range n) u :=
  finset_sum_character_congr_1 fun i hi => (congrArg _ (funext fun ω => digit_equiv_symm_apply (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem weighted_residue_one (hE : siegel_uniformization_1 E) : weighted_residue_element D (fun _ => 1) E = witt_lift_matrix_condition W E :=
  (residue_profile_one (siegel_uniformization_comp_equiv hE _)).trans
    (valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg (prime_power_digit_equiv_1 p n).symm e) fun _ _ e => (prime_power_digit_equiv_1 p n).symm.injective e)
theorem weighted_residue_mem (hE : siegel_uniformization_1 E) : ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → weighted_residue_element D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (box_cone_of_additive_pairing flat).prime_power_fiber_scaling_finset_sum fun i hi => ?_⟩
  exact (congrArg (D.indicator_transform_at_six (γ i)) (funext fun ω => digit_equiv_symm_apply (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem equivariant_filtration_assignment : EquivariantFiltrationAssignment (weighted_residue_element (n := n) D γ) :=
  ⟨(residue_profile_equivariant hγ).eqv.comp (uniform_fibers_of_equiv _), fun _ hE => (residue_profile_equivariant hγ).preserved_under_nonneg_shift _ (siegel_uniformization_comp_equiv hE _)⟩
theorem weighted_residue_neg (hE : siegel_uniformization_1 E) : weighted_residue_element D γ (fun ω => -E ω) = weighted_residue_element D γ E := by
  refine weighted_residue_eq_character_sum D fun i => ?_
  have := D.exists_adjoin_coeffs_of_valuation_cover (hγ i) ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (digit_equiv_symm_apply i.2 (E ω)).symm))
include hγ'
theorem weighted_residue_element_add (hE : siegel_uniformization_1 E) : weighted_residue_element D (γ + γ') E = weighted_residue_element D γ E ⊞₂ weighted_residue_element D γ' E :=
  (residue_profile_add_smul hγ hγ' 1 (siegel_uniformization_comp_equiv hE _)).1
theorem indicator_transform_add (hE : siegel_uniformization_1 (exi_114 E E')) : weighted_residue_element D γ E ⊞₂ weighted_residue_element D γ' E' = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i =>
    D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ (prime_power_digit_equiv_1 p n).symm ∘ E) ⊞₂ D.indicator_transform_at_six (γ' i) (admissible_ray_of_local_bounds p i ∘ (prime_power_digit_equiv_1 p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (siegel_uniformization_comp_equiv hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine pair_finset_sum flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.indicator_transform_at_six (γ i)) (funext fun ω => digit_equiv_symm_apply (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.indicator_transform_at_six (γ' i)) (funext fun ω => digit_equiv_symm_apply (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem weighted_residue_mono (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (weighted_residue_element (n := n) D γ) (weighted_residue_element D γ') := fun E E' hE => by
  rw [indicator_transform_add D hγ hγ' hE, indicator_transform_add D hγ hγ' (finite_group_coordinate_comparison (siegel_uniformization_sum_transfer hE))]
  refine finset_sum_character_congr_1 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, digit_equiv_symm_apply hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (uniform_pair_iff.2 ⟨?_, ?_, ?_⟩)
  · exact ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 (siegel_uniformization_fst_of_prod_1 hE)).1 _
  · exact ((joint_iff_marginals_and_independence (E := fun α ω => E' ω α)).1 (uniformization_right hE)).1 _
  · exact (indep_of_joint_uniformization hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem weighted_residue_filtration_bound {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, γ i μ ≤ ϱ) (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (weighted_residue_element D γ E' ⊞₂ weighted_residue_element D γ' fun ω => E ω + E' ω) = weighted_residue_element D (γ' ⊓ γ) E := by
  have base_bound_of_witness : ∀ i, measurable_bounded_on_fundamental_interval p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, measurable_bounded_on_fundamental_interval p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).fg_adjoin_and_is_transcendence_basis (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, measurable_bounded_on_fundamental_interval p ((γ' - γ) i) := fun i => (hγ' i).fg_adjoin_and_is_transcendence_basis (hγ i).1
  have pc : ∀ i, measurable_bounded_on_fundamental_interval p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (h_loc_1054 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have filtration_height_data : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : characteristic_locus → Fin n → ZMod p, siegel_uniformization_1 E →
      weighted_residue_element D (ϱ⁻¹ • (γ - γ')) E ⊞₂ weighted_residue_element D (1 - ϱ⁻¹ • (γ - γ')) E = witt_lift_matrix_condition W E := fun E hE => by
    rw [← weighted_residue_element_add D pa pc hE, ac, weighted_residue_one D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → ∀ E : characteristic_locus → Fin n → ZMod p, siegel_uniformization_1 E →
      matrix_family_bilinear_form (weighted_residue_element D δ E) (witt_lift_matrix_condition W E) = matrix_family_bilinear_form (weighted_residue_element D δ E) (weighted_residue_element D (ϱ⁻¹ • (γ - γ')) E) +
        matrix_family_bilinear_form (weighted_residue_element D δ E) (weighted_residue_element D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := weighted_residue_mem D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : characteristic_locus → Fin n → ZMod p, siegel_uniformization_1 E → weighted_residue_element D (γ' ⊓ γ) E ⊞₂ weighted_residue_element D (γ' - γ) E = weighted_residue_element D γ' E := fun E hE => by
    rw [← weighted_residue_element_add D base_bound_of_witness pb hE, filtration_height_data]
  have := equivariant_order_comparison (equivariant_filtration_assignment D pa) (equivariant_filtration_assignment D pc) (equivariant_filtration_assignment D base_bound_of_witness) (equivariant_filtration_assignment D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.prime_power_lift_condition_reindex g), (equivariant_filtration_assignment D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (equivariant_filtration_assignment D hγ').preserved_under_nonneg_shift E hE⟩
    (weighted_residue_mono D pc pc fun _ _ => le_rfl) (weighted_residue_mono D base_bound_of_witness base_bound_of_witness fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (uniformization_right hE)]
      exact weighted_residue_mono D base_bound_of_witness hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => weighted_residue_neg D base_bound_of_witness hE) compl (fun E hE => (add _ base_bound_of_witness E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (uniformization_right (uniformization_add_left hE)), weighted_residue_element, weighted_residue_element, ← (residue_profile_add_smul pa pa ϱ (siegel_uniformization_comp_equiv (uniformization_right hE) _)).2.1,
      ← (residue_profile_add_smul (γ' := ϱ • ϱ⁻¹ • (γ - γ')) base_bound_of_witness (fun i => (pa i).smul ϱ) 1 (siegel_uniformization_comp_equiv (uniformization_right hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, weighted_residue_element, weighted_residue_element, (residue_profile_add_smul pb pa 1 (siegel_uniformization_comp_equiv hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end Ari_102.PrimeLocalAnalysis.FiniteAverages
