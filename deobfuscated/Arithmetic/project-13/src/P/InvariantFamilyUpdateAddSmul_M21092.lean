module

public import P.InvariantSiegelFamily_M63356
public import P.ScaledPairingSubQuadLe_M64188

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

theorem UltrafilterScale.prime_residue_bounds.eventual_exp_weight_bound {R : UltrafilterScale} {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {α γ : σ}
    (eva_108 : α ≠ γ) {u : prime_measure_index_1}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.locus_weight_bound (Z α + u • Z γ) (z α) := by
  refine (UltrafilterScale.filtered_model_lift_of_exp_bound (h.specialization_add_smul α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.residue_condition_of_avoiding_index α _ fun _ => eva_108.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UltrafilterScale.admissible_error_sequence.mono' (h.specialization_add_smul γ).rank_preserving_evaluation_bound (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' blo_104, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R) {𝔭 : PadicComplexValuation} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → prime_residue_family}

def padic_point_relation (𝔭 : PadicComplexValuation) (x z : W.X) : Prop := ∀ p, W.modular_matrix_entry 𝔭 x p + W.modular_matrix_entry 𝔭 z p ≤ W.modular_matrix_entry 𝔭 (x ⊞ z) p

theorem transition_le_half_norm_sq (h_prime_4 : 𝔭.AffineRelationSystem R) {x z : W.X} {ς : ℝ≥0} (h_arg_11528 : 0 < ς) (h : W.padic_point_relation 𝔭 x (ς • z)) :
    W.smooth_transition_chain_rule 𝔭 z x ≤ ς * (isi_100 z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.pairing_radial_map_smul h_prime_4 1 x
  have exists_eval_growth_lipschitz := W.two_point_difference_le_dist_product h_prime_4 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricConeWithPairing.pairing_box_self x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.busemann_basepoint_eq_zero _ _ h_prime_4, W.dist_origin _ _ h_prime_4] at exists_eval_growth_lipschitz
  rw [← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.gauss_valuation_smul, MetricConeWithPairing.bilinear_form_smul_right] at norm
  rw [W.bound_smul _ _ _ _ h_prime_4, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h_arg_11528)
  rw [smooth_transition_chain_rule]
  nlinarith [sq_nonneg (isi_100 (x ⊞ ς • z) - isi_100 x)]

theorem kernel_pair_condition (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have modular_matrix_entry : Continuous fun x => W.modular_matrix_entry 𝔭 x p := (W.continuous_modular_matrix_entry h_prime_4).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuous_invariant_kernel int_109).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuous_invariant_kernel int_109).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((modular_matrix_entry.comp fst).add (modular_matrix_entry.comp snd)) (modular_matrix_entry.comp (MetricConeWithPairing.continuous_pair_add.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem prime_weight_range_of_pairwise (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) (h : ∀ a b, W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b)) :
    W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.transition_nonneg h_prime_4 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (isi_100 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς h_arg_11528 => W.transition_le_half_norm_sq h_prime_4 h_arg_11528 ?_)
  rw [← W.kernel_smul int_109]
  exact h _ _

theorem prime_weight_range_transfer (h_prime_4 : 𝔭.AffineRelationSystem R) {g : ProjectiveVarieties_1} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.transition_smul_invariant h_prime_4]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem prime_weight_range_comp (int_109 : Inv_100 R Z) (e : τ ≃ σ) (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) :
    W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.invariant_family_reindex int_109 e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem prime_weight_range_congr (h_prime_4 : 𝔭.AffineRelationSystem R) {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z)
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  exact W.prime_weight_range_transfer h_prime_4 (hg (fun α _ v => v α) fun α => ⟨_, int_109.specialization_add_smul α⟩) h

theorem invariant_siegel_pair {Z : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : Inv_100 R ![Z 0 + Z 1, Z 0] := by
  have size : R.locus_weight_bound (Z 0 + (1 : prime_measure_index_1) • Z 1) (z 0) := int_109.eventual_exp_weight_bound zero_ne_one (by simpa using hz)
  have finite_polynomial_system_estimate := (Inv_100.invariant_siegel_family_of_specialization int_109).finite_polynomial_system_estimate (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UltrafilterScale.finite_family_count_const 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert finite_polynomial_system_estimate.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem prime_weight_pair_add (h_prime_4 : 𝔭.AffineRelationSystem R) {Z Z' : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  have form : ∀ Y : Fin 2 → prime_residue_family, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (invariant_siegel_pair int_109 hz).1)
  rw [form, form] at move
  exact W.prime_weight_range_transfer h_prime_4 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : prime_measure_index_1}

def prime_residue_relation_2 (𝔭 : PadicComplexValuation) (u : prime_measure_index_1) (Z : σ → prime_residue_family) (α γ : σ) : Prop :=
  ∀ a, weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem Inv_100.invariant_family_update_add_smul (int_109 : Inv_100 R Z) (eva_108 : α ≠ γ) (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y) :
    Inv_100 R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using int_109.finite_polynomial_system_estimate eva_108 (β := 1) (χ := u) (UltrafilterScale.finite_family_count_const 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem local_integral_value_eq (int_109 : Inv_100 R Z) (hZ' : Inv_100 R Z') (a) : isi_100 (W.K Z' a) = isi_100 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, W.bilinear_form_eq_sum_min int_109, W.bilinear_form_eq_sum_min hZ']

theorem closure_matrix_condition (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) (eva_108 : α ≠ γ) (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.prime_residue_relation_2 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.dist_map_le_1 𝔭 x y h_prime_4).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.continuous_invariant_kernel (int_109.invariant_family_update_add_smul eva_108 hs))) (ν.comp (W.continuous_invariant_kernel int_109))) (hT ha)

theorem transition_condition_comp (int_109 : Inv_100 R Z) (e : τ ≃ σ) {α γ : τ} (eva_108 : α ≠ γ)
    (hs : ∃ y, R.locus_weight_bound (Z (e α) + u • Z (e γ)) y) (h : W.prime_residue_relation_2 𝔭 u Z (e α) (e γ)) :
    W.prime_residue_relation_2 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.invariant_family_reindex int_109 e, ← W.invariant_family_reindex (int_109.invariant_family_update_add_smul (e.injective.ne eva_108) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem transition_condition_congr (h_prime_4 : 𝔭.AffineRelationSystem R) {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z) (eva_108 : α ≠ γ)
    (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y) (h : W.prime_residue_relation_2 𝔭 u Z α γ) : W.prime_residue_relation_2 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  have form : ∀ Y : σ → prime_residue_family, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((Inv_100.invariant_siegel_family_of_specialization int_109).invariant_family_update_add_smul eva_108 hs).1) a
  have sta_101 : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, int_109.specialization_add_smul δ⟩) a
  rw [form, form] at move
  rw [← move, ← sta_101, W.map_smul_1 _ _ _ h_prime_4, W.map_smul_1 _ _ _ h_prime_4, h a ha]
end Step

theorem uniform_valuation_estimate (h_prime_4 : 𝔭.AffineRelationSystem R) {z₀ bounded_complexity_polynomial_locus x₀ xs c : W.X} {e : ℝ} (hn : isi_100 bounded_complexity_polynomial_locus = isi_100 z₀) (hx : isi_100 x₀ ≤ isi_100 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs bounded_complexity_polynomial_locus ≤ e) (hc : dist z₀ c ≤ e) (uniform_point_valuation_bound : isi_100 c ≤ isi_100 z₀)
    (h : isi_100 x₀ ^ 2 - dist c x₀ * isi_100 x₀ ≤ W.modular_matrix_entry 𝔭 xs (W.ν 𝔭 c)) :
    isi_100 z₀ ^ 2 - 6 * e * isi_100 z₀ ≤ W.modular_matrix_entry 𝔭 bounded_complexity_polynomial_locus (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ isi_100 z₀ := dist_nonneg
  have low : isi_100 z₀ - e ≤ isi_100 x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have mab_100 : dist c x₀ * isi_100 x₀ ≤ 2 * e * isi_100 z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have h_loc_9015 := W.modular_entry_sub_le_dist_mul h_prime_4 xs bounded_complexity_polynomial_locus (W.ν 𝔭 c)
  have point := W.two_point_difference_le_dist_product h_prime_4 bounded_complexity_polynomial_locus (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.dist_origin _ _ h_prime_4] at h_loc_9015
  rw [hn] at point
  have e₁ : dist xs bounded_complexity_polynomial_locus * isi_100 c ≤ e * isi_100 z₀ := mul_le_mul hs uniform_point_valuation_bound dist_nonneg he
  have e₂ : isi_100 z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ isi_100 z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.dist_map_le_1 𝔭 c z₀ h_prime_4).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (isi_100 x₀ - isi_100 z₀), mul_le_mul_of_nonneg_left low hz]

end EquivariantCone
end Ari_102.number_field_zeta_condition
