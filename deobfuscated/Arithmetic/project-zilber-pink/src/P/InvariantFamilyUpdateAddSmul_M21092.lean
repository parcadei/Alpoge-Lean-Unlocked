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
  classical
  have small : R.rooted_direction_relation (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.specialization_add_smul γ).rank_preserving_evaluation_bound.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ blo_104] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨finite_index_condition_3, -⟩ := UltrafilterScale.filtered_model_exponential_bound h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ eva_108.symm)) ⟨1, small⟩
  have hs := finite_index_condition_3.specialization_add_smul α
  rw [Function.update_self] at hs
  exact hs

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R) {𝔭 : PadicComplexValuation} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → prime_residue_family}

def padic_point_relation (𝔭 : PadicComplexValuation) (x z : W.X) : Prop := ∀ p, W.modular_matrix_entry 𝔭 x p + W.modular_matrix_entry 𝔭 z p ≤ W.modular_matrix_entry 𝔭 (x ⊞ z) p

theorem transition_le_half_norm_sq (h_prime_4 : 𝔭.AffineRelationSystem R) {x z : W.X} {ς : ℝ≥0} (h_arg_11528 : 0 < ς) (h : W.padic_point_relation 𝔭 x (ς • z)) :
    W.smooth_transition_chain_rule 𝔭 z x ≤ ς * (isi_100 z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.bound_smul 𝔭 ς z _ h_prime_4] at hs
  have hx : W.modular_matrix_entry 𝔭 x (W.ν 𝔭 x) = isi_100 x ^ 2 := by simpa using W.pairing_radial_map_smul h_prime_4 1 x
  have up := W.two_point_difference_le_dist_product h_prime_4 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.busemann_basepoint_eq_zero 𝔭 _ h_prime_4, sub_zero, W.dist_origin 𝔭 x h_prime_4] at up
  have sq : isi_100 (x ⊞ ς • z) ^ 2 = isi_100 x ^ 2 + ς ^ 2 * isi_100 z ^ 2 + 2 * (ς * matrix_family_bilinear_form x z) := by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, ← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.gauss_valuation_smul, MetricConeWithPairing.bilinear_form_smul_right,
      mul_pow]
  have am : isi_100 (x ⊞ ς • z) * isi_100 x ≤ isi_100 x ^ 2 + ς * matrix_family_bilinear_form x z + ς ^ 2 * isi_100 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (isi_100 (x ⊞ ς • z) - isi_100 x)]
  have split : W.modular_matrix_entry 𝔭 z (W.ν 𝔭 x) = W.smooth_transition_chain_rule 𝔭 z x + matrix_family_bilinear_form x z := by
    rw [smooth_transition_chain_rule]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.smooth_transition_chain_rule 𝔭 z x ≤ ς * (ς * (isi_100 z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 h_arg_11528)

theorem kernel_pair_condition (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.continuous_modular_matrix_entry h_prime_4
  have hK := W.continuous_invariant_kernel int_109
  have h_loc_979 : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.modular_matrix_entry 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.modular_matrix_entry 𝔭 (W.K Z q.1) p + W.modular_matrix_entry 𝔭 (W.K Z q.2) p - W.modular_matrix_entry 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((h_loc_979 _ (hK.comp continuous_fst)).add (h_loc_979 _ (hK.comp continuous_snd))).sub
      (h_loc_979 _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.modular_matrix_entry 𝔭 (W.K Z q.1) p + W.modular_matrix_entry 𝔭 (W.K Z q.2) p - W.modular_matrix_entry 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.kernel_add_eq_convolution int_109] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.kernel_add_eq_convolution int_109] at this

theorem prime_weight_range_of_pairwise (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) (h : ∀ a b, W.padic_point_relation 𝔭 (W.K Z a) (W.K Z b)) :
    W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.transition_nonneg h_prime_4 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.smooth_transition_chain_rule 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (isi_100 (W.K Z b) ^ 2 / 2) :=
    fun ς h_arg_11528 =>
    W.transition_le_half_norm_sq h_prime_4 h_arg_11528 (by rw [← W.kernel_smul int_109]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (isi_100 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (isi_100 (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς h_arg_11528 => bound ς h_arg_11528)

theorem prime_weight_range_transfer (h_prime_4 : 𝔭.AffineRelationSystem R) {g : ProjectiveVarieties_1} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.transition_smul_invariant h_prime_4]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem kernel_reindex (int_109 : Inv_100 R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.invariant_family_reindex int_109 e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem prime_weight_range_comp (int_109 : Inv_100 R Z) (e : τ ≃ σ) (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) :
    W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.kernel_reindex int_109, W.kernel_reindex int_109]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem prime_weight_range_congr (h_prime_4 : 𝔭.AffineRelationSystem R) {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z)
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  exact W.prime_weight_range_transfer h_prime_4 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, int_109.specialization_add_smul δ⟩) a) h

theorem invariant_siegel_pair {Z : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : Inv_100 R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.locus_weight_bound (Z 0 + (1 : prime_measure_index_1) • Z 1) (z 0) :=
    int_109.eventual_exp_weight_bound (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (Inv_100.invariant_siegel_family_of_specialization int_109).finite_polynomial_system_estimate (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.finite_family_count_const 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.finite_polynomial_system_estimate (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.finite_family_count_const (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert int_109.specialization_add_smul 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem prime_weight_pair_add (h_prime_4 : 𝔭.AffineRelationSystem R) {Z Z' : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → prime_residue_family, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.locus_weight_bound (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (invariant_siegel_pair int_109 hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.prime_weight_range_transfer h_prime_4 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : prime_measure_index_1}

def prime_residue_relation_2 (𝔭 : PadicComplexValuation) (u : prime_measure_index_1) (Z : σ → prime_residue_family) (α γ : σ) : Prop :=
  ∀ a, weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem Inv_100.invariant_family_update_add_smul (int_109 : Inv_100 R Z) (eva_108 : α ≠ γ) (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y) :
    Inv_100 R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : prime_measure_index_1) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := int_109.finite_polynomial_system_estimate eva_108 (β := 1) (χ := u) (R.finite_family_count_const 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem local_integral_value_eq (int_109 : Inv_100 R Z) (hZ' : Inv_100 R Z') (a) : isi_100 (W.K Z' a) = isi_100 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, W.bilinear_form_eq_sum_min int_109, W.bilinear_form_eq_sum_min hZ']

theorem closure_matrix_condition (h_prime_4 : 𝔭.AffineRelationSystem R) (int_109 : Inv_100 R Z) (eva_108 : α ≠ γ) (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.prime_residue_relation_2 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.dist_map_le_1 𝔭 x y h_prime_4).continuous
  have closed :=
    isClosed_eq (hν.comp (W.continuous_invariant_kernel (int_109.invariant_family_update_add_smul eva_108 hs))) (hν.comp (W.continuous_invariant_kernel int_109))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem transition_condition_comp (int_109 : Inv_100 R Z) (e : τ ≃ σ) {α γ : τ} (eva_108 : α ≠ γ)
    (hs : ∃ y, R.locus_weight_bound (Z (e α) + u • Z (e γ)) y) (h : W.prime_residue_relation_2 𝔭 u Z (e α) (e γ)) :
    W.prime_residue_relation_2 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne eva_108
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.kernel_reindex (int_109.invariant_family_update_add_smul hne' hs), W.kernel_reindex int_109]
  exact h _ (by simpa using ha)

theorem transition_condition_congr (h_prime_4 : 𝔭.AffineRelationSystem R) {z} (int_109 : R.prime_residue_bounds Z z) (hZ' : R.prime_residue_bounds Z' z) (eva_108 : α ≠ γ)
    (hs : ∃ y, R.locus_weight_bound (Z α + u • Z γ) y) (h : W.prime_residue_relation_2 𝔭 u Z α γ) : W.prime_residue_relation_2 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.exi_104 int_109.1 hZ'.1 (int_109.residue_compatible_of_uniformization hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → prime_residue_family, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.locus_weight_bound (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((Inv_100.invariant_siegel_family_of_specialization int_109).invariant_family_update_add_smul eva_108 hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, int_109.specialization_add_smul δ⟩) a
  rw [← h₁, ← h₀, W.map_smul_1 𝔭 g _ h_prime_4, W.map_smul_1 𝔭 g _ h_prime_4, h a ha]
end Step

theorem uniform_valuation_estimate (h_prime_4 : 𝔭.AffineRelationSystem R) {z₀ bounded_complexity_polynomial_locus x₀ xs c : W.X} {e : ℝ} (hn : isi_100 bounded_complexity_polynomial_locus = isi_100 z₀) (hx : isi_100 x₀ ≤ isi_100 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs bounded_complexity_polynomial_locus ≤ e) (hc : dist z₀ c ≤ e) (uniform_point_valuation_bound : isi_100 c ≤ isi_100 z₀)
    (h : isi_100 x₀ ^ 2 - dist c x₀ * isi_100 x₀ ≤ W.modular_matrix_entry 𝔭 xs (W.ν 𝔭 c)) :
    isi_100 z₀ ^ 2 - 6 * e * isi_100 z₀ ≤ W.modular_matrix_entry 𝔭 bounded_complexity_polynomial_locus (W.ν 𝔭 z₀) := by
  set N := isi_100 z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have is_compatible_lie_extension : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ isi_100 x₀ := dist_nonneg
  have h_loc_1714 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.dist_origin 𝔭 z₀ h_prime_4
  have low : -(N * N) ≤ W.modular_matrix_entry 𝔭 bounded_complexity_polynomial_locus (W.ν 𝔭 z₀) := by
    have := W.two_point_difference_le_dist_product h_prime_4 bounded_complexity_polynomial_locus (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.busemann_basepoint_eq_zero 𝔭 bounded_complexity_polynomial_locus h_prime_4, dist_comm (W.ν 𝔭 0), h_loc_1714, hn] at this
    linarith
  have l₁ := W.modular_entry_sub_le_dist_mul h_prime_4 xs bounded_complexity_polynomial_locus (W.ν 𝔭 z₀)
  rw [h_loc_1714] at l₁
  have l₂ := W.two_point_difference_le_dist_product h_prime_4 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have h_le_4498 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.dist_map_le_1 𝔭 c z₀ h_prime_4).trans (by rw [dist_comm]; exact hc)
  have t₁ : isi_100 xs ≤ dist xs bounded_complexity_polynomial_locus + isi_100 bounded_complexity_polynomial_locus := dist_triangle xs bounded_complexity_polynomial_locus 0
  have t₂ : N ≤ dist z₀ x₀ + isi_100 x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : isi_100 xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) h_le_4498 dist_nonneg (by linarith)
  have p₂ : dist xs bounded_complexity_polynomial_locus * N ≤ e * N := mul_le_mul_of_nonneg_right hs is_compatible_lie_extension
  have p₃ : dist c x₀ * isi_100 x₀ ≤ 2 * e * isi_100 x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (isi_100 x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - isi_100 x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle is_compatible_lie_extension]

end EquivariantCone
end Ari_102.number_field_zeta_condition
