module

public import P.InvariantSiegelFamily_M63356
public import P.ScaledPairingSubQuadLe_M64188
import P.FinitePolynomialSystemEstimate_M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace EquivariantCone
open UltrafilterScale FiniteMeasures L2
variable {R : UltrafilterScale} (W : EquivariantCone R)

private theorem exists_siegel_combination_matrix {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} (h : Inv_100 R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : ConeGramRealization W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.linear_combination_of_unit_det fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem exists_invariant_siegel_families {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → prime_residue_family) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), Inv_100 R Z ∧ Inv_100 R Z' ∧ W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z)) ∧
      W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, isi_100 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => matrix_family_bilinear_form (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.exists_bounded_orthogonal_family h_prime_4 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', int_109, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exists_siegel_combination_matrix int_109 a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exists_siegel_combination_matrix hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.kernel_add_eq_convolution int_109, W.kernel_add_eq_convolution hZ', ← hb] at this

private def paired_weight_1 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem residue_point_dist_le {X Y : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (paired_weight_1 R.n r)) (W.ζ r X) ≤ R.n * √W.determinant_product_equations_of_fintype := by
  have hF := Inv_100.invariant_siegel_family_of_specialization h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.kernel_single_coordinate hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.quadratic_bound.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.pairing_eq_sum_min hF, mul_pow, Real.sq_sqrt (by unfold determinant_product_equations_of_fintype; positivity)]
  simp only [paired_weight_1, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => weighted_min_sum_le_cube_div_three R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, determinant_product_equations_of_fintype]
  linarith

private def scaled_filtration_equivariant_le {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def block_coordinate_weight_1 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def block_coordinate_weight (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => paired_weight_1 n r (α, p.2)) 0

private def large_degree_power_bounds (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem approximation_mem {𝔭 : PadicComplexValuation} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, large_degree_power_bounds z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem weight_sequence_estimate {𝔭 : PadicComplexValuation} {𝔖 r z} (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    weighted_witt_matrix_condition W 𝔭 (large_degree_power_bounds z r m) (block_coordinate_weight R.n r m + block_coordinate_weight_1 R.n r l) (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) := by
  have h := weight_subsequence_estimate (a := block_coordinate_weight R.n r m + block_coordinate_weight_1 R.n r l) hl (W.approximation_mem hl m) (scaled_filtration_equivariant_le r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [scaled_filtration_equivariant_le, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold scaled_filtration_equivariant_le
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold scaled_filtration_equivariant_le
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold scaled_filtration_equivariant_le
    split_ifs with h₀ h₁
    · simp [block_coordinate_weight, block_coordinate_weight_1, paired_weight_1, h₀]
    · simp [block_coordinate_weight, block_coordinate_weight_1]
    · simp [block_coordinate_weight, block_coordinate_weight_1, paired_weight_1, show k = r by omega]

private theorem paired_weight_orthogonality {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z) (l l' : Fin m) :
    matrix_family_bilinear_form (W.K Z (block_coordinate_weight_1 R.n r l)) (W.K Z (block_coordinate_weight_1 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.bilinear_form_eq_sum_min h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ eva_108 => by simp [block_coordinate_weight_1, eva_108]) (by simp)]
  split_ifs with hl <;> simp [block_coordinate_weight_1, hl]

private theorem block_weight_eq_paired_weight {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z) :
    W.K Z (block_coordinate_weight R.n r m) = W.K (Z ∘ .inl) (paired_weight_1 R.n r) :=
  W.restrict_weights_to_embedding Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [block_coordinate_weight])

private theorem prime_residue_chain_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family} (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (paired_weight_1 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] (paired_weight_1 R.n r)) := by
  have weighted_product_bound_2 : ∀ m : ℕ, ∃ V : Fin m × Fin r → prime_residue_family, R.prime_residue_bounds (Sum.elim ![Z, Y] V) (large_degree_power_bounds z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_residue_family_realization h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have paired_bounds_of_iterate_le : ∀ {m : ℕ} (V : Fin m × Fin r → prime_residue_family),
      finite_polynomial_system_estimate (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := weighted_product_bound_2 1
    exact paired_bounds_of_iterate_le V ▸ (W.weight_sequence_estimate hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.exists_invariant_siegel_families h_prime_4 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := weighted_product_bound_2 (m + 1)
  have hV' := (W.weight_sequence_estimate hr hl 0 _ hV).1
  have hF := Inv_100.invariant_siegel_family_of_specialization hV
  have hF' := Inv_100.invariant_siegel_family_of_specialization hV'
  refine ⟨_, inferInstance, _, _, block_coordinate_weight R.n r (m + 1), block_coordinate_weight R.n r (m + 1), fun l => block_coordinate_weight_1 R.n r l.succ,
    fun l => block_coordinate_weight_1 R.n r l.succ, hF, hF', hc _ _ hV (W.approximation_mem hl _), hc _ _ hV' (W.approximation_mem hl _),
    W.block_weight_eq_paired_weight hF, by rw [W.block_weight_eq_paired_weight hF', paired_bounds_of_iterate_le], fun l => W.kernel_congr_on_support hF hF' _ ?_, fun l => ?_, fun l l' eva_108 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [finite_polynomial_system_estimate]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, W.paired_weight_orthogonality hF, ite_eq_left rfl]
  · exact (W.paired_weight_orthogonality hF _ _).trans (ite_eq_right fun e => eva_108 (Fin.succ_injective _ e))
  · rw [(W.weight_sequence_estimate hr hl l.succ _ hV).2, dist_self]

theorem residue_shift_dist_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z)
    {Z Y : prime_residue_family} (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤ 2 * R.n * √W.determinant_product_equations_of_fintype := by
  obtain ⟨h', e⟩ := W.prime_residue_chain_bound h_prime_4 hc hr hl h
  have d := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le h r)
  have d' := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (paired_weight_1 R.n r)))]

private theorem residue_family_of_local {Z Y : prime_residue_family} (int_109 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))) :
    R.joint_vs_product_residue_error Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_loc (int_109 i)).prodMk (measurable_of_loc (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_loc (hY i))] at this

private theorem prime_residue_bounds_pair {X Y : prime_residue_family} {x y} (hX : R.locus_weight_bound X x) (hY : R.locus_weight_bound Y y)
    (h : R.joint_vs_product_residue_error Y fun _ : Unit => X) : R.prime_residue_bounds ![X, Y] ![x, y] := by
  have := (prime_residue_bounds.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem weighted_valuation_sequence {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family}
    (int_109 : R.locus_weight_bound Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤ 4 * R.n * √W.determinant_product_equations_of_fintype := by
  have small : R.rooted_direction_relation ((𝔭.encard_ge_of_short_vector ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine filtered_lift_smul hb _ ?_
    filter_upwards [eventually_pow_mul_exp_le hl r le_rfl, FinitePrimeMeasures.eventually_index_pos] with i h blo_104
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (short_vector_count_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) blo_104.le
  have hZ' : R.locus_weight_bound (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y) (z 0) :=
    (filtered_model_lift_of_exp_bound int_109 (fun _ => hY) (residue_family_of_local (int_109.1 ()) hY hi) (fun i y => (𝔭.encard_ge_of_short_vector ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.zeta_eq_smul_one int_109, W.zeta_eq_smul_one hZ', Nat.cast_zero, MetricConeWithPairing.zero_smul', MetricConeWithPairing.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [int_109.1 (), hY]
  obtain ⟨T, hT, hind⟩ := scaled_box_comparison l (hl.1 r le_rfl).2
  have hTi := residue_family_of_realization (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_loc_16010⟩ := filtered_model_lift_of_exp_bound hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.prime_residue_bounds ![Z, T + Y] ![z 0, z r] :=
    prime_residue_bounds_pair int_109 hT' (h_loc_16010.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, T] ![z 0, z r] :=
    prime_residue_bounds_pair hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.encard_ge_of_short_vector ^ r) i * x 1)
  have d₁ := W.residue_shift_dist_bound h_prime_4 hc hr hl c₁
  have d₂ := W.residue_shift_dist_bound h_prime_4 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y + (𝔭.encard_ge_of_short_vector ^ r) • T)))]
end EquivariantCone

end Ari_102.number_field_zeta_condition
