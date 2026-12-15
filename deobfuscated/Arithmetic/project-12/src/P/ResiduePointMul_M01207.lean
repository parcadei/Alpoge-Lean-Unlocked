module

public import P.RationalUltrascale_M69931
import P.ExistsColumnChoiceForDetProduct_M79394
import P.ScaledFiltrationEquivariantLe_M04441
import P.CharacterCoordinateEqIte_M80738

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition
open UltrafilterConeEstimates

theorem transition_weight_succ_1 {n : ℕ} (o : Fin n) (i : ℕ) : weight_vector_condition (transition_weight o (i + 1)) (transition_weight o i) := by
  have up : ∀ l, norm_kronecker_eq_mul (transition_weight o (i + 1)) l ≤ norm_kronecker_eq_mul (transition_weight o i) l + 1 := fun l => by
    rw [transition_weight_succ, second_derivative_add, character_coordinate_eq_ite]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [transition_weight_succ, second_derivative_add]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := kronecker_bound_add_single (transition_weight o i) ⟨l, by omega⟩
      rw [transition_weight, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [transition_weight_vanishes o _ (by omega)]
      exact zero_le

theorem character_weight_mono {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : norm_kronecker_eq_mul (exists_character_of_lie_compatibility o t) l ≤ norm_kronecker_eq_mul (exists_character_of_lie_compatibility o t') l := by
  rw [character_coordinate_eq_ite, character_coordinate_eq_ite]
  split_ifs
  exacts [h, le_rfl]

namespace EquivariantCone
open UltrafilterScale
variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem residue_point_mul {X z} (h : R.locus_weight_bound X z) (s t : ℝ≥0) : W.residue_family_point o (s * t) X = s • W.residue_family_point o t X := by
  rw [residue_family_point, residue_family_point, ← W.kernel_smul (Inv_100.invariant_siegel_family_of_specialization h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [exists_character_of_lie_compatibility]

theorem residue_point_norm_sq {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : isi_100 (W.residue_family_point o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, residue_family_point, W.bilinear_form_eq_sum_min (Inv_100.invariant_siegel_family_of_specialization h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, sum_single_weight_mul, min_self]
  ring

theorem residue_point_norm_le {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : isi_100 (W.residue_family_point o t X) ≤ t * √W.determinant_product_equations_of_fintype := by
  have hκ := W.quadratic_bound.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.residue_point_norm_sq h, mul_pow, Real.sq_sqrt (by unfold determinant_product_equations_of_fintype; positivity), determinant_product_equations_of_fintype]
  gcongr

theorem residue_point_mem_range {Z : σ → prime_residue_family} (h : Inv_100 R Z) (t : ℝ≥0) (α : σ) : W.residue_family_point o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.kernel_single_coordinate h α (exists_character_of_lie_compatibility o t)⟩

theorem residue_point_split_coordinate [DecidableEq σ] {Z : σ → prime_residue_family} (h : Inv_100 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = exists_character_of_lie_compatibility o t j) :
    W.K Z a = W.residue_family_point o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      matrix_family_bilinear_form (W.residue_family_point o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then exists_character_of_lie_compatibility o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [residue_family_point, ← W.kernel_single_coordinate h α (exists_character_of_lie_compatibility o t), ← W.kernel_add_eq_convolution h, ← split, W.bilinear_form_eq_sum_min h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem residue_point_dist_le {X Y : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (paired_weight_1 (transition_weight o) r)) (W.residue_family_point o r X) ≤ (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  have hF := Inv_100.invariant_siegel_family_of_specialization h
  have hζ : W.residue_family_point o r X = W.K ![X, Y] fun p => exists_character_of_lie_compatibility o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.kernel_single_coordinate hF 0 (exists_character_of_lie_compatibility o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [exists_character_of_lie_compatibility]
  have hκ := W.quadratic_bound.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.pairing_eq_sum_min hF, mul_pow, Real.sq_sqrt (by unfold determinant_product_equations_of_fintype; positivity)]
  simp only [paired_weight_1, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => weighted_difference_le_1 o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, determinant_product_equations_of_fintype]
  ring

theorem residue_point_dist_translate {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z)
    {Z Y : prime_residue_family} (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  obtain ⟨h', e⟩ := prime_residue_chain_bound (transition_weight_succ_1 o) h_prime_4 hc hr hl h
  have d := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le (o := o) h r)
  have d' := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (paired_weight_1 (transition_weight o) r)))]

theorem admissible_valuation_error_sequence {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family}
    (int_109 : R.locus_weight_bound Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  have small : R.rooted_direction_relation ((𝔭.encard_ge_of_short_vector ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine FiniteMeasures.filtered_lift_smul hb _ ?_
    filter_upwards [FiniteMeasures.eventually_pow_mul_exp_le hl r le_rfl, FinitePrimeMeasures.eventually_index_pos] with i h blo_104
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (FiniteMeasures.short_vector_count_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) blo_104.le
  have hZ' : R.locus_weight_bound (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y) (z 0) :=
    (filtered_model_lift_of_exp_bound int_109 (fun _ => hY) (residue_family_of_local (int_109.1 ()) hY hi) (fun i y => (𝔭.encard_ge_of_short_vector ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.residue_point_mul int_109, W.residue_point_mul hZ', MetricConeWithPairing.zero_smul', MetricConeWithPairing.zero_smul', dist_self]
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
  have d₁ := W.residue_point_dist_translate (o := o) h_prime_4 hc hr hl c₁
  have d₂ := W.residue_point_dist_translate (o := o) h_prime_4 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y)))
    (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y + (𝔭.encard_ge_of_short_vector ^ r) • T)))]

theorem prime_residue_bound_update [DecidableEq σ] {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {Z : σ → prime_residue_family} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : prime_residue_family} (h : R.prime_residue_bounds Z z) (h' : R.prime_residue_bounds (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = exists_character_of_lie_compatibility o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.residue_family_point o t (Z α))) (W.ν 𝔭 (W.residue_family_point o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * isi_100 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := Inv_100.invariant_siegel_family_of_specialization h
  have hF' := Inv_100.invariant_siegel_family_of_specialization h'
  set com_108 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with h_mem_588
  have sta_101 : W.K (Function.update Z α Z') com_108 = W.K Z com_108 := W.kernel_congr_on_support hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.residue_point_split_coordinate hF a α ha
  obtain ⟨e', p'⟩ := W.residue_point_split_coordinate hF' a α ha
  rw [← h_mem_588] at e p
  rw [← h_mem_588, sta_101, Function.update_self] at e' p'
  have hcd : W.smooth_transition_chain_rule 𝔭 (W.K Z com_108) (W.residue_family_point o t (Z α)) = 0 := hc Z z h hz _ (W.residue_point_mem_range hF t α) _ ⟨com_108, rfl⟩
  have h4 := FiniteCountingMeasure_1.valuation_square_error_bound W h_prime_4 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : isi_100 (W.K Z com_108) ≤ isi_100 (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricConeWithPairing.norm_sq_eq_step_sum (W.K Z a), e, MetricConeWithPairing.pairing_box_self, p, ← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum]
    linarith [sq_nonneg (isi_100 (W.residue_family_point o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end EquivariantCone
end Ari_102.number_field_zeta_condition
