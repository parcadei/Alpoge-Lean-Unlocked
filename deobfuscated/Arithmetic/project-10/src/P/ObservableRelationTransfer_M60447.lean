module

public import P.TendstoOfFlatValuationTransfer_M30314

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
namespace CommonMeasureFamily
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, measurable_bounded_on_fundamental_interval p (β α))
  {E : Option σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def residue_weight (β : σ → ℝ → ℝ≥0) (E : Option σ → characteristic_locus → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ (E none)) (D.polynomial_sum_bound β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem observable_relation_transfer : bou_100 (fun ω α => E (some α) ω) (D.polynomial_sum_bound β fun α => E (some α)) :=
  D.bounded_polynomial_sum hβ (hE.exists_integral_reindexing (Option.some_injective σ))

omit [W.IsDense] in
theorem residue_weight_congr (hγ : measurable_bounded_on_fundamental_interval p γ) {E' : Option σ → characteristic_locus → ZMod p} (hle_121 : siegel_uniformization_1 fun ω o => E' o ω) :
    D.residue_weight β E a γ = D.residue_weight β E' a γ := by
  obtain ⟨g, hg⟩ := hE.exists_disjoint_reindexing hle_121
  rw [residue_weight, ← pairing_integrand_smul g, D.eqv γ hγ g _ (hE.tendsto_of_flat_valuation_transfer none), D.polynomial_sum_bound_reindex g hβ (hE.exists_integral_reindexing (Option.some_injective σ))]
  simp only [hg, residue_weight]

private theorem exists_joint_indicator_representation (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Mri_100.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.indicator_transform_at_six γ (E none)) ∧ Φ.Rep f' (D.indicator_transform_at_six γ' (E none)) ∧ Φ.Rep g (D.polynomial_sum_bound β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_finite_measure_representation hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), rep_finset_sum _ fun α => rep (.inr α)⟩

theorem residue_weight_smul (hγ : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) : D.residue_weight β E a (c • γ) = c ^ 2 * D.residue_weight β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, cusp_norm_bounds, -, weierstrass_invariants_and_torsion_mem⟩ := D.exists_joint_indicator_representation hβ hE hγ hγ
  rw [residue_weight, D.smul hγ (hE.tendsto_of_flat_valuation_transfer none), Mri_100.Flat.filtration_pairing_integrand_smul_left cusp_norm_bounds weierstrass_invariants_and_torsion_mem, residue_weight]

theorem indicator_transform_distance_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    |√(D.residue_weight β E a γ) - √(D.residue_weight β E a γ')| ≤ dist (D.indicator_transform_at_six γ (E none)) (D.indicator_transform_at_six γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, cusp_norm_bounds, h_arg_6015, weierstrass_invariants_and_torsion_mem⟩ := D.exists_joint_indicator_representation hβ hE hγ hγ'
  exact Mri_100.Flat.sqrt_pairing_sub_le_dist cusp_norm_bounds h_arg_6015 weierstrass_invariants_and_torsion_mem a

theorem residue_weight_add (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.residue_weight β E a (γ + γ') = D.residue_weight β E a γ + D.residue_weight β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, cusp_norm_bounds, h_arg_6015, weierstrass_invariants_and_torsion_mem⟩ := D.exists_joint_indicator_representation hβ hE hγ hγ'
  have com_108 := D.observable_relation_transfer hβ hE
  rw [residue_weight, D.add hγ hγ' (hE.tendsto_of_flat_valuation_transfer none)]
  refine D.pairing_zero_comparison hγ (hE.tendsto_of_flat_valuation_transfer none) hE.1 (D.bounded_indicator_transform_of_uniformization hγ' hE none)
    (com_108.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.indicator_pairing_eq_zero hγ hE (fun α => Option.some_ne_none α) com_108) cusp_norm_bounds h_arg_6015 weierstrass_invariants_and_torsion_mem a
  simp only [D.independent_sum_matrix_estimate hγ hγ' (hE.tendsto_of_flat_valuation_transfer none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem residue_weight_one : D.residue_weight β E a 1 = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * Real.log p := by
  rw [residue_weight, D.one _ (hE.tendsto_of_flat_valuation_transfer none),
    Mri_100.pairing_integrand_eq (val_inf_eq_mul_of_dense (hE.indep_of_distinct_indices fun α => Option.some_ne_none α) (D.observable_relation_transfer hβ hE)),
    local_value_sq_eq (hE.tendsto_of_flat_valuation_transfer none).1, (hE.tendsto_of_flat_valuation_transfer none).H, ZMod.card]

private abbrev option_weight (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem residue_weight_comp_scale (hγ : measurable_bounded_on_fundamental_interval p γ) : D.residue_weight β E a (γ ∘ eventually_exists_algebraic_model p √2) = D.residue_weight β E a γ := by
  have hr : measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p √2) := hγ.eventually_exists_algebraic_model (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ o, Fin (option_weight σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.exists_joint_modular_model (option_weight σ) (by rintro (_ | _) <;> simp) hE hle_121
  let i : Fin 2 → Option σ → Σ o, Fin (option_weight σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have eventually_norm_sub_fderiv_le_second_variable := fun l => hle_121.exists_integral_reindexing (hi l)
  set y := D.polynomial_sum_bound β fun α => E' ⟨some α, 0⟩ with hy
  have exists_map_of_commuting_action : bou_100 (fun ω α => E' ⟨some α, 0⟩ ω) y := D.observable_relation_transfer hβ (eventually_norm_sub_fderiv_le_second_variable 0)
  have transfer : D.residue_weight β E a γ = Mri_100.filtration_pairing_integrand ((NNReal.sqrt 2)⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin 2 =>
      D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, l⟩)) y a := by
    have left : Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.polynomial_sum_bound β fun α => E (some α) := by
      rw [map_finset_sum_character_1]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : Fin_101.map_mem_cone_of_maps_generators ψ hψ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [map_finset_sum_character_1]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [prime_power_fiber_scaling_finset_sum] using D.indicator_transform_invariant (hβ α) (hle_121.tendsto_of_flat_valuation_transfer _) (q := 1) (n := 0) rfl
    rw [residue_weight, ← (hx none ⟨γ, hγ⟩).1, ← left, mapped_pairing_integrand, ← mapped_pairing_integrand ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hle_121 id (fun j => j.1.elim (γ ∘ eventually_exists_algebraic_model p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := rep_finset_sum _ fun α => rep ⟨some α, 0⟩
  have reindex_sum_matrix : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := reindex_sum_matrix 0
  have r₁ := reindex_sum_matrix 1
  have function_sum_mem := rep_finset_sum Finset.univ reindex_sum_matrix
  have two : (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin 2 => D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, l⟩)) =
      D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, 0⟩) ⊞₂ D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, 1⟩) :=
    Mri_100.Flat.plane_interpolation_bound (by simpa only [Fin.sum_univ_two] using function_sum_mem) (Φ.add r₀ r₁)
  have ske_100 : matrix_family_bilinear_form (D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, 0⟩)) (D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.indicator_pairing_eq_zero hr hle_121 (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).exists_base_coordinates_of_galois_stable_line (hle_121.tendsto_of_flat_valuation_transfer _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, Mri_100.Flat.filtration_pairing_integrand_smul_left (Φ.add r₀ r₁) ry, D.pairing_zero_comparison hr (hle_121.tendsto_of_flat_valuation_transfer _) hle_121.1 (D.bounded_indicator_transform_of_uniformization hr hle_121 _)
    (exists_map_of_commuting_action.mono fun _ _ e => funext fun α => congrFun e _) ske_100 (D.indicator_pairing_eq_zero hr hle_121 (by simp) exists_map_of_commuting_action) r₀ r₁ ry]
  have e₀ := D.residue_weight_congr hβ hE a hr (eventually_norm_sub_fderiv_le_second_variable 0)
  have e₁ := D.residue_weight_congr hβ hE a hr (eventually_norm_sub_fderiv_le_second_variable 1)
  change _ = _ * (D.residue_weight β (fun o => E' (i 0 o)) a _ + D.residue_weight β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem indicator_norm_sq_eq_measure {I : Set ℝ} (hI : MeasurableSet I) :
    isi_100 (D.indicator_transform_at_six (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p (I.indicator 1) := (measurable_bounded_on_fundamental_interval.const 1).ind_100 hI
  rw [← pairing_self_eq_norm_sq, D.independent_sum_matrix_estimate frame_vanishing_and_independence frame_vanishing_and_independence (hE.tendsto_of_flat_valuation_transfer none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem indicator_pairing_eq_val_mul_measure (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.residue_weight β E a (I.indicator 1) = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * D.m.real I := by
  have := D.finite_model_measure
  have frame_vanishing_and_independence : ∀ {I : Set ℝ}, MeasurableSet I → measurable_bounded_on_fundamental_interval p (I.indicator 1) := (measurable_bounded_on_fundamental_interval.const 1).ind_100
  have le : ∀ I, MeasurableSet I → D.residue_weight β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (Mri_100.filtration_pairing_integrand_le _ _ _).trans_eq (D.indicator_norm_sq_eq_measure hE hI)
  obtain ⟨ν, _, hν⟩ := exists_measure_of_dominated_additive_function D.m (fun I => D.residue_weight β E a (I.indicator 1))
    (fun _ _ => Mri_100.filtration_pairing_integrand_nonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.residue_weight_add hβ hE a (frame_vanishing_and_independence hI) (frame_vanishing_and_independence hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.residue_weight_one hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.polynomial_sum_bound β fun α => E (some α)).step a) = s := ⟨⟨_, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.measure_compl_ico_eq_zero)) measureReal_nonneg)
  have inv : ν.map (eventually_exists_algebraic_model p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_parameter_map _) hI, hν _ (measurable_parameter_map _ hI), hν _ hI,
      ← D.residue_weight_comp_scale hβ hE a (frame_vanishing_and_independence hI)]
    rfl)
  have eq := invariant_interval_measure_unique hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_parameter_map _).aemeasurable, inv])
  rw [D.measure_eq_real_line hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem indicator_transform_norm_sq_bound (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.residue_weight β E a f = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * isi_100 (D.indicator_transform_at_six f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p (I.indicator 1) := (measurable_bounded_on_fundamental_interval.const 1).ind_100 hI
    rw [e, D.residue_weight_smul hβ hE a frame_vanishing_and_independence, D.smul frame_vanishing_and_independence (hE.tendsto_of_flat_valuation_transfer none), gauss_valuation_smul, mul_pow, D.indicator_norm_sq_eq_measure hE hI,
      D.indicator_pairing_eq_val_mul_measure hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : measurable_bounded_on_fundamental_interval p f := simple_func_measurable_bounded f
    have function_subring_on : measurable_bounded_on_fundamental_interval p g := simple_func_measurable_bounded g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.residue_weight_add hβ hE a pf function_subring_on zero, hf, hg, D.add pf function_subring_on (hE.tendsto_of_flat_valuation_transfer none), norm_add_sq_1,
      D.independent_sum_matrix_estimate pf function_subring_on (hE.tendsto_of_flat_valuation_transfer none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem residue_weight_square_formula (hp : 3 ≤ p) (hγ : measurable_bounded_on_fundamental_interval p γ) :
    D.residue_weight β E a γ = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * isi_100 (D.indicator_transform_at_six γ (E none)) ^ 2 := by
  have := D.finite_model_measure
  obtain ⟨f, hf⟩ := hγ.exists_simple_func_sq_error_tendsto_zero D.measure_compl_ico_eq_zero
  have mab_100 : Tendsto (fun n => dist (D.indicator_transform_at_six (f n) (E none)) (D.indicator_transform_at_six γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.frame_dist_sq_eq_integral (simple_func_measurable_bounded _) hγ (hE.tendsto_of_flat_valuation_transfer none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have h_loc_14690 : Tendsto (fun n => √(D.residue_weight β E a (f n))) atTop (𝓝 √(D.residue_weight β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.indicator_transform_distance_bound hβ hE a (simple_func_measurable_bounded _) hγ) mab_100)
  have h_loc_23599 := ((((tendsto_iff_dist_tendsto_zero.2 mab_100).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.polynomial_sum_bound β fun α => E (some α)).step a))).sqrt
  simp only [D.indicator_transform_norm_sq_bound hβ hE a hp] at h_loc_14690
  exact (Real.sqrt_inj (Mri_100.filtration_pairing_integrand_nonneg _ _ _) (mul_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) (sq_nonneg _))).1
    (tendsto_nhds_unique h_loc_14690 h_loc_23599)
end CommonMeasureFamily

end Ari_102.PrimeLocalAnalysis
