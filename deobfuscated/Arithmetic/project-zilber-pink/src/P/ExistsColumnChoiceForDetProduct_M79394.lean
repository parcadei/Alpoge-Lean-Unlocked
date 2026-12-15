module

public import P.ScaledFiltrationEquivariantLe_M07581
public import P.ScaledFiltrationEquivariantLe_M61727

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteCountingMeasure_1
open UltrafilterScale EquivariantCone

variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then top n t p.2 else 0

theorem kernel_only [DecidableEq σ] {Z : σ → prime_residue_family} (h : Inv_100 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) :=
  W.kernel_single_coordinate h α (top R.n t)

theorem invariant_family_action_mem_range {Z : σ → prime_residue_family} (h : Inv_100 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, kernel_only W h t α⟩

theorem pairing_scaled_generators_zero {Z : σ → prime_residue_family} (h : Inv_100 R Z) {α γ : σ} (eva_108 : α ≠ γ) (s t : ℝ≥0) :
    matrix_family_bilinear_form (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← kernel_only W h s α, ← kernel_only W h t γ, W.bilinear_form_eq_sum_min h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp_all [only]

theorem pair_kernel_eq_sum {X Y : prime_residue_family} (h : Inv_100 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y :=
  W.binary_kernel_sum_eq h _

theorem update_first_shear (X V : prime_residue_family) (β : prime_measure_index_1) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : prime_measure_index_1) • ![X, V] 1) = ![V + β • X, V] := by
  funext j
  fin_cases j <;> simp [add_comm]

private theorem exists_independent_lifting_coefficients : R.finite_family_count_condition 1 := ⟨0, Eventually.of_forall fun i => by simp⟩

theorem invariant_family_of_shear {X V : prime_residue_family} (h : Inv_100 R ![X, V]) {β : prime_measure_index_1} (hβ : R.finite_family_count_condition β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.locus_weight_bound (V + β • X) z) :
    Inv_100 R ![V + β • X, V] := by
  have := h.finite_polynomial_system_estimate (α := 0) (γ := 1) (by decide) (χ := 1) hβ h0 ⟨z, by simpa [add_comm] using hs⟩
  rwa [update_first_shear] at this

theorem zeta_add_smul_join {X V : prime_residue_family} (h : Inv_100 R ![X, V]) {β : prime_measure_index_1} (hβ : R.finite_family_count_condition β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.locus_weight_bound (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← pair_kernel_eq_sum W (invariant_family_of_shear h hβ h0 hs) t, ← pair_kernel_eq_sum W h t, ← update_first_shear X V β]
  exact W.distinct_residue_family_estimate _ 0 1 β 1 _ (by decide) h.1 h.2 hβ exists_independent_lifting_coefficients h0
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem transition_smul_left {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (t : ℝ≥0) (z x : W.X) :
    W.smooth_transition_chain_rule 𝔭 (t • z) x = t * W.smooth_transition_chain_rule 𝔭 z x := by
  simp only [smooth_transition_chain_rule, W.bound_smul 𝔭 t z _ h_prime_4, MetricConeWithPairing.bilinear_form_smul_right]
  ring

theorem valuation_square_error_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {x' x'' ω : W.X} (h : matrix_family_bilinear_form x' ω ≤ matrix_family_bilinear_form x'' ω)
    {δ : ℝ} (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * isi_100 ω + 4 * δ ^ 2 + 8 * W.smooth_transition_chain_rule 𝔭 ω x' := by
  nlinarith [W.bilinear_distance_estimate h_prime_4 x' x'' ω h,
    mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ isi_100 ω),
    pow_le_pow_left₀ dist_nonneg hδ 2]

structure ResidueScaleEstimates (R : UltrafilterScale) (𝔭 : PadicComplexValuation) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : prime_residue_family) (prime_parameter_2 residue_subspace_element : ℕ → ℝ)
    (β : prime_measure_index_1) : Prop where
  measure_condition_3 : R.locus_weight_bound X prime_parameter_2
  prime_measure_condition_30 : R.locus_weight_bound L residue_subspace_element
  local_data : ∀ i, Loc (Y i)
  exp : R.finite_family_count_condition β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.residue_family_compatible L (β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y)
  below : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i
  exi_138 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (prime_parameter_2 i) ≤ Real.exp (z 0 i)

variable {𝔭 : PadicComplexValuation} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : prime_residue_family} {prime_parameter_2 residue_subspace_element : ℕ → ℝ}
  {β : prime_measure_index_1}

theorem ResidueScaleEstimates.exists_column_choice_for_det_product (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.measure_condition_3.1 () i, d.prime_measure_condition_30.1 () i, d.local_data i]

theorem ResidueScaleEstimates.residue_condition_add_smul (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β) (hV : R.locus_weight_bound V (z 0))
    (hi : R.joint_vs_product_residue_error V ![X, L, Y]) : R.locus_weight_bound (V + β • X) (z 0) ∧ R.joint_vs_product_residue_error (V + β • X) ![X, L, Y] := by
  refine locus_weight_bound_add_smul hV d.exists_column_choice_for_det_product hi β 0 (filtered_lift_smul d.measure_condition_3.rank_preserving_evaluation_bound ?_)
  filter_upwards [d.exi_138, index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rw [le_div_iff₀ blo_104]
  push_cast at hi ⊢
  linarith

theorem ResidueScaleEstimates.residue_family_compatible_with_correction (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β) (V : prime_residue_family) :
    R.residue_family_compatible (V + L) (V + β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y) := by
  rw [add_assoc]
  exact residue_compatible_add_left V d.form

theorem ResidueScaleEstimates.residue_perturbation_weight_bound (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β) (hl : W.admissible_sequence_family 𝔭 𝔖 r z)
    (hV : R.locus_weight_bound V (z 0)) (hi : R.joint_vs_product_residue_error V ![X, L, Y]) :
    R.locus_weight_bound (V + β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y) (z 0) := by
  obtain ⟨hs, hn⟩ := d.residue_condition_add_smul hV hi
  refine (locus_weight_bound_add_smul hs d.exists_column_choice_for_det_product hn (𝔭.encard_ge_of_short_vector ^ r) 2 (filtered_lift_smul d.below ?_)).1
  filter_upwards [eventually_pow_mul_exp_le (short_vector_count_nonneg 𝔭) fun α hα => (hl.2 α hα).2,
    index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi blo_104.le

private theorem local_degree_add {A B : prime_residue_family} (hA : ∀ i, Loc (A i)) (hB : ∀ i, Loc (B i)) (i : ℕ) :
    Loc ((A + B) i) :=
  ((hA i).exi_114 (hB i)).comp fun p : ℤ × ℤ => p.1 + p.2

theorem ResidueScaleEstimates.con_101 (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β) (h_prime_4 : 𝔭.AffineRelationSystem R) (hc : W.valuation_sequence_condition_1 𝔭 𝔖)
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hV : R.locus_weight_bound V (z 0)) (hi : R.joint_vs_product_residue_error V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype + 8 * r * W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hs, hn⟩ := d.residue_condition_add_smul hV hi
  have hS := d.residue_perturbation_weight_bound W hl hV hi
  have h_subset_62 : R.locus_weight_bound (V + (1 : prime_measure_index_1) • L) (z 0) := by
    rw [one_smul]
    exact locus_weight_bound_of_compatible hS (local_degree_add (fun i => hV.1 () i) fun i => d.prime_measure_condition_30.1 () i)
      (d.residue_family_compatible_with_correction V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : prime_measure_index_1) i ≠ 0 := .of_forall fun _ => one_ne_zero
  have hX : Inv_100 R ![X, V] := Inv_100.invariant_siegel_family_of_specialization (prime_residue_bounds_swap (prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi 0 d.measure_condition_3))
  have hL : Inv_100 R ![L, V] := Inv_100.invariant_siegel_family_of_specialization (prime_residue_bounds_swap (prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi 1 d.prime_measure_condition_30))
  have eA : W.ζ r (V + (1 : prime_measure_index_1) • L) = W.ζ r (V + β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y) :=
    W.kernel_eq_of_local_equiv _ _ _ (fun _ => ⟨_, h_subset_62⟩) (fun _ i => hS.1 () i) fun _ => by
      rw [one_smul]
      exact d.residue_family_compatible_with_correction V
  have def_101 := pairing_scaled_generators_zero W (invariant_family_of_shear hX d.exp d.ne hs) (α := 0) (γ := 1) (by decide) r r
  have ist_100 := pairing_scaled_generators_zero W (invariant_family_of_shear hL exists_independent_lifting_coefficients h1 h_subset_62) (α := 0) (γ := 1) (by decide) r r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eA] at def_101 ist_100
  have key := valuation_square_error_bound W h_prime_4 (def_101.trans ist_100.symm).le
    (W.weighted_valuation_sequence h_prime_4 hc hl hs d.local_data (joint_law_eq_product (fun i => hs.1 () i) d.exists_column_choice_for_det_product hn 2) d.below)
  rw [zeta_add_smul_join W hX d.exp d.ne hs, ← eA, zeta_add_smul_join W hL exists_independent_lifting_coefficients h1 h_subset_62, W.zeta_size_eq_mul_sqrt hV, W.zeta_eq_smul_one hV r,
    transition_smul_left W h_prime_4, NNReal.coe_natCast] at key
  rw [W.zeta_eq_smul_one hV r]
  have hz := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg R.n) W.quadratic_bound.le)
  exact key.trans_eq (by unfold determinant_product_equations_of_fintype; linear_combination (32 * R.n * r + 64 * R.n ^ 2 : ℝ) * hz)

theorem transition_shifted_residue_eq (h_prime_4 : 𝔭.AffineRelationSystem R) {V' : prime_residue_family} {v} (h : R.prime_residue_bounds ![V, X] ![v, prime_parameter_2])
    (h' : R.prime_residue_bounds ![V', X] ![v, prime_parameter_2]) (hs : R.locus_weight_bound (V + β • X) v) (t : ℝ≥0) :
    W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.exi_104 h.1 h'.1 (h.residue_compatible_of_uniformization h')
  have e1 := hg (ρ := Unit) (fun _ _ y => y 0) (fun _ => ⟨v, h.specialization_add_smul 0⟩) fun p => top R.n 1 p.2
  have e2 := hg (ρ := Unit) (fun _ i y => y 0 + β i * y 1) (fun _ => ⟨v, hs⟩) fun p => top R.n t p.2
  calc W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.smooth_transition_chain_rule 𝔭 (g • W.ζ 1 V) (g • W.ζ t (V + β • X)) :=
        (congrArg₂ (W.smooth_transition_chain_rule 𝔭) e1 e2).symm
    _ = _ := W.transition_smul_invariant h_prime_4 g _ _

theorem valuation_locus_measure_estimate (h_prime_4 : 𝔭.AffineRelationSystem R) (hc : W.valuation_sequence_condition_1 𝔭 𝔖) (hX : R.locus_weight_bound X prime_parameter_2) (hL : R.locus_weight_bound L residue_subspace_element)
    (hX' : prime_parameter_2 ∈ 𝔖) (hL' : residue_subspace_element ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (wed_100 : R.max_valuation_eq_pow_mul_max_valuation v) (hv' : v ∈ 𝔖)
    (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.locus_weight_bound V v → R.joint_vs_product_residue_error V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := by
    intro α i
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.exists_invariant_siegel_families h_prime_4 _ _ e (t * √W.determinant_product_equations_of_fintype) fun m => ?_
  obtain ⟨C, hC, hind, ring_hom_ext_of_surjective_mod⟩ := exists_residue_family_realization l (τ := Fin m) (w := fun _ => v) fun _ => wed_100
  have total_degree_X_and_coeff_le_one := ring_hom_ext_of_surjective_mod (ρ := Unit) (fun _ _ y => y 0) (fun _ => prime_parameter_2) hX
  have extension_set_of_finset := ring_hom_ext_of_surjective_mod (ρ := Unit) (fun _ _ y => y 1) (fun _ => residue_subspace_element) hL
  have variable_mem_family := Inv_100.invariant_siegel_family_of_specialization total_degree_X_and_coeff_le_one
  have fL := Inv_100.invariant_siegel_family_of_specialization extension_set_of_finset
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun k => only R.n t (.inr k), fun k => only R.n t (.inr k), variable_mem_family, fL,
    hc _ _ total_degree_X_and_coeff_le_one (Sum.forall.2 ⟨fun _ => hX', fun _ => hv'⟩),
    hc _ _ extension_set_of_finset (Sum.forall.2 ⟨fun _ => hL', fun _ => hv'⟩),
    kernel_only W variable_mem_family t _, kernel_only W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [kernel_only W variable_mem_family, kernel_only W fL]
    rfl
  · rw [kernel_only W variable_mem_family]
    exact (W.zeta_size_eq_mul_sqrt (hC.specialization_add_smul k) t).le
  · dsimp only
    rw [kernel_only W variable_mem_family, kernel_only W variable_mem_family]
    exact pairing_scaled_generators_zero W variable_mem_family (by simpa using hk) t t
  · dsimp only
    rw [W.kernel_add_eq_convolution variable_mem_family, W.kernel_add_eq_convolution fL, kernel_only W variable_mem_family, kernel_only W variable_mem_family, kernel_only W fL, kernel_only W fL]
    exact h (C k) (hC.specialization_add_smul k) (residue_family_of_realization (fun i => hC.1 k i) l fun i =>
      (hind i).comp (measurable_pi_apply k) measurable_id)

end Ari_102.number_field_zeta_condition.FiniteCountingMeasure_1
