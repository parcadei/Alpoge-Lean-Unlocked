module
public import P.SumFiltrationIncrementsCongr_M91076
public import P.RayZeroEqCast_M16766
public import P.ModularEstimateOfDomination_M58996
public import P.PathSubspaceLeSup_M03426
public import P.ResidueComparisonOfFamilyBound_M78649
public import P.ProjectionBoundOfMeasurable_M82234

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 com_125.PrimeWeight_1 com_125.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

private theorem initial_residue_mul (hn : 0 < n) (x y : ZMod (p ^ n)) : admissible_ray_of_local_bounds p 0 (x * y) = admissible_ray_of_local_bounds p 0 x * admissible_ray_of_local_bounds p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [ray_zero_eq_cast, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem initial_digit_add (hn : 0 < n) (x y : ZMod (p ^ n)) : admissible_ray_of_local_bounds p 0 (x + y) = admissible_ray_of_local_bounds p 0 x + admissible_ray_of_local_bounds p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [ray_zero_eq_cast, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem initial_digit_sub (hn : 0 < n) (x y : ZMod (p ^ n)) : admissible_ray_of_local_bounds p 0 (x - y) = admissible_ray_of_local_bounds p 0 x - admissible_ray_of_local_bounds p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [ray_zero_eq_cast, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem unit_reduction_ne_zero (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : admissible_ray_of_local_bounds p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := initial_residue_mul hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, ray_zero_eq_cast, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem uniformization_linear_combination {X Y : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    siegel_uniformization_1 (exi_114 (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine siegel_uniformization_1.siegel_uniformization_of_ker_eq h fun ω ω' => ?_
  simp only [exi_114, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem uniformization_of_basis_images {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    siegel_uniformization_1 (exi_114 (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', dif_105⟩ := matrix_action_projective_decomposition g hg E₁ E₂ (0 : ZMod p)
  have h := uniformization_linear_combination (uniformization_projective_transform (p := p) hE (0 : ZMod p)).1 dif_105
  rw [show polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂] = _ from funext hL, show polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem compare_dominated_families (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) (hy : nonnegative_function_family_bound n y)
    (hyx : ∀ i, ∀ μ ∈ ima_100 p, y i μ ≤ x i μ) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ projective_direction_relation E₁ E₂ w (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) :
    matrix_family_bilinear_form (sum_filtration_increments S n x (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ sum_filtration_increments S n y (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) (projective_residue_weight S n b e E₁ E₂ w) =
      sum_100 p n x e + sum_100 p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', dif_105⟩ := matrix_action_projective_decomposition g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply is_unit_of_residue_ne_zero
    intro h0
    apply hw
    have hα : admissible_ray_of_local_bounds p 0 α ≠ 0 := by
      intro hα0
      apply unit_reduction_ne_zero hn dif_105
      rw [initial_digit_sub hn, initial_residue_mul hn, initial_residue_mul hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, initial_digit_add hn, initial_residue_mul hn, initial_residue_mul hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := projective_linear_combination E₁ E₂ w with hX
  set Y := projective_cases E₁ E₂ w with hY
  have hXY : siegel_uniformization_1 (exi_114 X Y) := (uniformization_projective_transform hE w).1
  obtain ⟨Δ, hΔ⟩ := dif_105
  rw [show polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂] = _ from funext hL, show polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : characteristic_locus → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : characteristic_locus → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with h_loc_20888
  have h_le_5375 : siegel_uniformization_1 (exi_114 X Λ) := by
    have h := uniformization_linear_combination hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have h_loc_2043 : siegel_uniformization_1 (exi_114 Λ' Λ) := by
    refine uniformization_linear_combination hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have h_loc_24849 : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have h_loc_15675 : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * h_loc_15675
  have s1 := filtration_sum_of_shift_le S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) h_loc_2043
  rw [h_loc_24849] at s1
  have h_loc_558 : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := filtration_sum_of_shift_le S he hb 0 (fun m μ hμ => by simpa using h_loc_19195 m μ hμ) hβ.unit α hXY.swap
  rw [h_loc_558] at s2
  have coefficient_linear_map_3 : projective_residue_weight S n b e E₁ E₂ w = sum_filtration_increments S n e Λ ⊞₂ sum_filtration_increments S n b X := by
    show sum_filtration_increments S n b X ⊞₂ sum_filtration_increments S n e Y = _
    rw [binary_sum_comm, s2]
  rw [coefficient_linear_map_3, binary_sum_comm (sum_filtration_increments S n x Λ) (sum_filtration_increments S n y Λ'), ← s1, binary_sum_comm (sum_filtration_increments S n y X)]
  have hU : siegel_uniformization_1 (exi_114 Λ X) := h_le_5375.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : characteristic_locus → ZMod (p ^ n)}, nonnegative_function_family_bound n d → siegel_uniformization_1 Z →
      mem_polar_cone_1 (sum_filtration_increments S n d Z) ∧ bou_100 Z (sum_filtration_increments S n d Z) := fun hd int_109 => (S.cone_additive_and_bounded int_109).2 _ (cone_of_nonnegative_family S hd)
  have hxe : mem_polar_cone_1 (sum_filtration_increments S n x Λ ⊞₂ sum_filtration_increments S n e Λ) :=
    ((S.cone_additive_and_bounded hU.exists_level_three_translate).2 _ (Cone.box (cone_of_nonnegative_family S hx) (cone_of_nonnegative_family S he))).1
  rw [(polar_cone_of_indep hU.alg_100 (fix hx hU.exists_level_three_translate).1 (fix he hU.exists_level_three_translate).1 hxe (fix hx hU.exists_level_three_translate).2 (fix he hU.exists_level_three_translate).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, bilinear_sum_filtration_increments S hx he hU.exists_level_three_translate, bilinear_sum_filtration_increments S hy hb hU.snd]

omit [W.IsDense] in
private theorem sum_filtration_increments_zero (d : ℕ → ℝ → ℝ≥0) (F : characteristic_locus → ZMod (p ^ 0)) : sum_filtration_increments S 0 d F = 0 := by
  simp [sum_filtration_increments, prime_power_fiber_scaling_finset_sum]

private theorem prime_pair_projection_sum_bound (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (sum_100 p n (pri_103 (max j j') (prime_pair_weight p a c j j')) e + sum_100 p n (pri_103 (min j j') (prime_pair_weight p a c j j')) b) =
      sum_100 p n (a + c) e + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (b m - e m)) := by
  exact prime_pair_bound_of_marginals ha hc hb he h_loc_19195 (fun i μ => prime_pair_left_tail ha hc i μ) (fun i μ => prime_pair_right_tail ha hc i μ)
    (fun i μ => prime_pair_joint_tail ha hc i μ)

private theorem exists_subset_of_card_ge_three {x y : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) (hy : nonnegative_function_family_bound n y)
    (hyx : ∀ i, ∀ μ ∈ ima_100 p, y i μ ≤ x i μ) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    sum_100 p n x e + sum_100 p n y b ≤
      matrix_family_bilinear_form (sum_filtration_increments S n x (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ sum_filtration_increments S n y (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])) (projective_residue_weight S n b e E₁ E₂ w) := by
  have h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [sum_100, Finset.range_zero, Finset.sum_empty, add_zero, projective_residue_weight, scaled_pair_sum]
    rw [sum_filtration_increments_zero S, sum_filtration_increments_zero S, sum_filtration_increments_zero S, sum_filtration_increments_zero S, zero_box_add_1]
    simp
  by_cases hF : projective_direction_relation E₁ E₂ w (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂])
  · rw [uniformized_line_comparison S hb he hint hE hF]
    have hU := uniformization_of_basis_images hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : characteristic_locus → ZMod (p ^ n)}, nonnegative_function_family_bound n d → siegel_uniformization_1 Z →
        mem_polar_cone_1 (sum_filtration_increments S n d Z) ∧ bou_100 Z (sum_filtration_increments S n d Z) := fun hd int_109 => (S.cone_additive_and_bounded int_109).2 _ (cone_of_nonnegative_family S hd)
    have hxb : mem_polar_cone_1 (sum_filtration_increments S n x (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) ⊞₂ sum_filtration_increments S n b (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂])) :=
      ((S.cone_additive_and_bounded hU.exists_level_three_translate).2 _ (Cone.box (cone_of_nonnegative_family S hx) (cone_of_nonnegative_family S hb))).1
    rw [(polar_cone_of_indep hU.alg_100 (fix hx hU.exists_level_three_translate).1 (fix hb hU.exists_level_three_translate).1 hxb (fix hx hU.exists_level_three_translate).2 (fix hb hU.exists_level_three_translate).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, bilinear_sum_filtration_increments S hx hb hU.exists_level_three_translate, bilinear_sum_filtration_increments S hy he hU.snd]
    exact crossed_profile_pairing_bound hx hy hb he hyx h_loc_19195
  · exact (compare_dominated_families S hn hx hy hyx hb he h_loc_19195 hE g hg hF).ge

private theorem sum_pair_increments_left (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    (prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j E) =
      sum_filtration_increments S n a E := by
  have hγ : ∀ j j', InseparableResidueComparison p (prime_pair_weight p a c j j') := prime_pair_residue_comparison ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), InseparableResidueComparison p γ → l ≤ n → ∀ E : characteristic_locus → ZMod (p ^ n),
      Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.cone_additive_and_bounded hE).1
  rw [sum_character_range_succ hK (g := fun j => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j E) n
    fun j hj => finset_sum_mem hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [PrimeIndexedMeasures.finset_sum_character_zero (s := Finset.range (n + 1)) (u := fun j' => S.G (prime_pair_weight p a c 0 j') n 0 E)
    fun j' _ => S.residue_sum_zero_index (hγ _ _) hE, zero_box_add_1]
  unfold sum_filtration_increments
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [sum_pair_weight_row ha hc m, S.character_map_sum (fun j' _ => hγ _ _) (by omega) hE]

private theorem sum_pair_increments_right (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    (prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j' => S.G (prime_pair_weight p a c j j') n j' E) =
      sum_filtration_increments S n c E := by
  have hγ : ∀ j j', InseparableResidueComparison p (prime_pair_weight p a c j j') := prime_pair_residue_comparison ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), InseparableResidueComparison p γ → l ≤ n → ∀ E : characteristic_locus → ZMod (p ^ n),
      Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.cone_additive_and_bounded hE).1
  rw [finset_sum_comm hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (prime_pair_weight p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [sum_character_range_succ hK (g := fun j' => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j => S.G (prime_pair_weight p a c j j') n j' E) n
    fun j' hj' => finset_sum_mem hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [PrimeIndexedMeasures.finset_sum_character_zero (s := Finset.range (n + 1)) (u := fun j => S.G (prime_pair_weight p a c j 0) n 0 E)
    fun j _ => S.residue_sum_zero_index (hγ _ _) hE, zero_box_add_1]
  unfold sum_filtration_increments
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [sum_pair_weight_column ha hc m, S.character_map_sum (fun j _ => hγ _ _) (by omega) hE]

private theorem joint_filtration_increment_bound (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {L L' : characteristic_locus → ZMod (p ^ n)}
    (hU : siegel_uniformization_1 (exi_114 L L')) :
    sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L' = prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun j => prime_power_fiber_scaling_finset_sum (Finset.range (n + 1))
      fun j' => S.G (prime_pair_weight p a c j j') n j L ⊞₂ S.G (prime_pair_weight p a c j j') n j' L' := by
  obtain ⟨ℒ, h_arg_13434, h₁, h₂⟩ := normalized_action_comparison_1 S hU
  have hγ : ∀ j j', InseparableResidueComparison p (prime_pair_weight p a c j j') := prime_pair_residue_comparison ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (prime_pair_weight p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (prime_pair_weight p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← sum_pair_increments_left S ha hc hU.exists_level_three_translate, ← sum_pair_increments_right S ha hc hU.snd,
    ← AdditivePairingCone.pair_finset_sum h_arg_13434 (fun j hj => finset_sum_mem h_arg_13434 fun j' _ => m₁ j hj j')
      (fun j _ => finset_sum_mem h_arg_13434 fun j' hj' => m₂ j' hj' j)]
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun j hj => ?_
  exact (AdditivePairingCone.pair_finset_sum h_arg_13434 (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem prime_pair_weight_fixed (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (j j' : ℕ) :
    com_125.mat_100 p (prime_pair_weight p a c j j') = prime_pair_weight p a c j j' := by
  funext μ
  rw [local_correction_apply]
  split_ifs with hμ
  · rfl
  · exact ((prime_pair_residue_comparison ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem family_bound_component {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : nonnegative_function_family_bound n (pri_103 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold pri_103; split_ifs
    · exact hm
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB μ
    · simp
  · unfold pri_103; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold pri_103; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem valuation_dist_of_prime_selection {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    pri_103 j' γ i μ ≤ pri_103 j γ i μ := by
  unfold pri_103; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem one_point_weight_bound (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    sum_100 p n (a + c) e + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (b m - e m)) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (projective_residue_weight S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := uniformization_of_basis_images hE g hg
  have h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [joint_filtration_increment_bound S ha hc hU, matrix_family_pairing_comm, ← prime_pair_projection_sum_bound ha hc hb he h_loc_19195]
  refine le_trans ?_ (sum_bilinear_form_le _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (sum_bilinear_form_le _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have h_le_3720 : Measurable (prime_pair_weight p a c j j') := (prime_pair_residue_comparison (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have noe_100 : ∀ μ, prime_pair_weight p a c j j' μ ≤ B := fun μ =>
    calc prime_pair_weight p a c j j' μ ≤ local_pair_weight p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ local_pair_weight p a c 0 μ := local_pair_weight_antitone ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [local_pair_weight, ↓reduceIte]
        exact max_le_max ((path_subspace_le_sup _ μ).trans (hA 0 μ)) ((path_subspace_le_sup _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : characteristic_locus → ZMod (p ^ n)}, k ≤ n → siegel_uniformization_1 F →
      S.G (prime_pair_weight p a c j j') n k F = sum_filtration_increments S n (pri_103 k (prime_pair_weight p a c j j')) F := fun hk hF => by
    rw [projection_filtration_eq S h_le_3720 ⟨B, noe_100⟩ hk hF, prime_pair_weight_fixed ha hc]
  rw [matrix_family_pairing_comm, hbl (by omega) hU.exists_level_three_translate, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact exists_subset_of_card_ge_three S (family_bound_component h_le_3720 noe_100 (by omega)) (family_bound_component h_le_3720 noe_100 (by omega))
      (fun i μ _ => valuation_dist_of_prime_selection h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, binary_sum_comm]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact exists_subset_of_card_ge_three S (family_bound_component h_le_3720 noe_100 (by omega)) (family_bound_component h_le_3720 noe_100 (by omega))
      (fun i μ _ => valuation_dist_of_prime_selection h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem interlaced_filtration_bound (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hca : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)}
    (hF : projective_direction_relation E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    matrix_family_bilinear_form (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (projective_residue_weight S n b e E₁ E₂ w) =
      sum_100 p n (a + c) e + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [sum_100, Finset.range_zero, Finset.sum_empty, add_zero, projective_residue_weight, scaled_pair_sum]
    rw [sum_filtration_increments_zero S, sum_filtration_increments_zero S, sum_filtration_increments_zero S, sum_filtration_increments_zero S, zero_box_add_1]
    simp
  have hnot : ¬ projective_direction_relation E₁ E₂ w (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂]) (polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, h_loc_20566⟩ := projective_change_of_coordinates (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := exists_joint_residue_preimage (uniformization_projective_transform (p := p) hE v).1 0 1
    have shifted_commutator_sandwich_eq_zero := hu ω
    have mul_106 := hu' ω
    have hz : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ n)) = 0 := by simp [ray_zero_eq_cast]
    rw [h1, hz, mul_zero] at shifted_commutator_sandwich_eq_zero
    rw [h_loc_20566] at mul_106
    simp only [h1, h2, mul_one, mul_zero, add_zero] at mul_106
    rw [shifted_commutator_sandwich_eq_zero] at mul_106
    exact (mul_ne_zero u'.ne_zero (unit_reduction_ne_zero hn β.isUnit)) mul_106.symm
  rw [compare_dominated_families S hn ha hc hca hb he h_loc_19195 hE g hg hnot]
  exact crossed_pairing_identity ha hc hb he hca h_loc_19195

end com_125.Cone
