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

theorem transition_weight_succ_1 {n : ℕ} (o : Fin n) (i : ℕ) : weight_vector_condition (transition_weight o (i + 1)) (transition_weight o i) :=
    fun l => by
  rw [transition_weight_succ, second_derivative_add, second_derivative_add, character_coordinate_eq_ite, character_coordinate_eq_ite]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : transition_weight o i ⟨l, hn⟩ = 1 := by
      simp [transition_weight, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := kronecker_bound_add_single (transition_weight o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [transition_weight_vanishes o i (by omega)]
    simp

theorem character_weight_mono {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    norm_kronecker_eq_mul (exists_character_of_lie_compatibility o t) l ≤ norm_kronecker_eq_mul (exists_character_of_lie_compatibility o t') l := by
  rw [character_coordinate_eq_ite, character_coordinate_eq_ite]
  split_ifs
  exacts [h, le_rfl]

namespace EquivariantCone
open UltrafilterScale
variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem residue_point_mul {X z} (h : R.locus_weight_bound X z) (s t : ℝ≥0) : W.residue_family_point o (s * t) X = s • W.residue_family_point o t X := by
  rw [residue_family_point, residue_family_point, ← W.kernel_smul (Inv_100.invariant_siegel_family_of_specialization h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [exists_character_of_lie_compatibility, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem residue_point_norm_sq {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) :
    isi_100 (W.residue_family_point o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, residue_family_point, W.bilinear_form_eq_sum_min (Inv_100.invariant_siegel_family_of_specialization h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [exists_character_of_lie_compatibility, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [exists_character_of_lie_compatibility, hj]) (by simp)]
  simp only [exists_character_of_lie_compatibility, ite_true, min_self]
  ring

theorem residue_point_norm_le {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : isi_100 (W.residue_family_point o t X) ≤ t * √W.determinant_product_equations_of_fintype := by
  have hz : 0 ≤ W.determinant_product_equations_of_fintype := mul_nonneg (Nat.cast_nonneg _) W.quadratic_bound.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.residue_point_norm_sq h, mul_pow, Real.sq_sqrt hz, determinant_product_equations_of_fintype]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.quadratic_bound.le) (sq_nonneg _)

theorem residue_point_mem_range {Z : σ → prime_residue_family} (h : Inv_100 R Z) (t : ℝ≥0) (α : σ) :
    W.residue_family_point o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.kernel_single_coordinate h α (exists_character_of_lie_compatibility o t)⟩

theorem residue_point_split_coordinate [DecidableEq σ] {Z : σ → prime_residue_family} (h : Inv_100 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = exists_character_of_lie_compatibility o t j) :
    W.K Z a = W.residue_family_point o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      matrix_family_bilinear_form (W.residue_family_point o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.residue_family_point o t (Z α) = W.K Z fun p => if p.1 = α then exists_character_of_lie_compatibility o t p.2 else 0 :=
    (W.kernel_single_coordinate h α _).symm
  have hsum : a = (fun p => if p.1 = α then exists_character_of_lie_compatibility o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.kernel_add_eq_convolution h, ← hsum], ?_⟩
  rw [hs, W.bilinear_form_eq_sum_min h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem residue_point_dist_le {X Y : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (paired_weight_1 (transition_weight o) r)) (W.residue_family_point o r X) ≤ (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  have hF := Inv_100.invariant_siegel_family_of_specialization h
  have hs : W.residue_family_point o r X = W.K ![X, Y] fun p => if p.1 = 0 then exists_character_of_lie_compatibility o r p.2 else 0 :=
    (W.kernel_single_coordinate hF 0 _).symm
  have hz : 0 ≤ W.determinant_product_equations_of_fintype := mul_nonneg (Nat.cast_nonneg _) W.quadratic_bound.le
  have s0 : ∀ j, exists_character_of_lie_compatibility o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [exists_character_of_lie_compatibility]
  have e0 := mul_le_mul_of_nonneg_right (weighted_difference_le_1 o r) W.quadratic_bound.le
  have e1 := mul_le_mul_of_nonneg_right (weighted_difference_le_1 o 0) W.quadratic_bound.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.pairing_eq_sum_min hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, determinant_product_equations_of_fintype]
  simp only [paired_weight_1, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem residue_point_dist_translate {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family} (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  obtain ⟨h', sta_101⟩ := prime_residue_chain_bound (W := W) (transition_weight_succ_1 o) h_prime_4 hc hr hl h
  have d := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le (o := o) h r)
  have d' := (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (W.residue_point_dist_le (o := o) h' r)
  rw [← sta_101] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem admissible_valuation_error_sequence {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z}
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family} (int_109 : R.locus_weight_bound Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.residue_family_point o r Z)) (W.ν 𝔭 (W.residue_family_point o r (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.determinant_product_equations_of_fintype := by
  have small : R.rooted_direction_relation ((𝔭.encard_ge_of_short_vector ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine FiniteMeasures.filtered_lift_smul hb _ ?_
    filter_upwards [FiniteMeasures.eventually_pow_mul_exp_le hl r le_rfl, FinitePrimeMeasures.eventually_index_pos]
      with i hi blo_104
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (FiniteMeasures.short_vector_count_nonneg 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) blo_104.le
  have hZ' : R.locus_weight_bound (Z + (𝔭.encard_ge_of_short_vector ^ r) • Y) (z 0) :=
    (filtered_model_lift_of_exp_bound int_109 (fun _ => hY) (residue_family_of_local (int_109.1 ()) hY hi)
      (fun i y => (𝔭.encard_ge_of_short_vector ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.residue_point_mul int_109, W.residue_point_mul hZ', MetricConeWithPairing.zero_smul',
      MetricConeWithPairing.zero_smul', dist_self]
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
  have d₁ := W.residue_point_dist_translate h_prime_4 hc hr hl c₁ (o := o)
  have d₂ := W.residue_point_dist_translate h_prime_4 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem prime_residue_bound_update [DecidableEq σ] {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖)
    {Z : σ → prime_residue_family} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : prime_residue_family} (h : R.prime_residue_bounds Z z)
    (h' : R.prime_residue_bounds (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = exists_character_of_lie_compatibility o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.residue_family_point o t (Z α))) (W.ν 𝔭 (W.residue_family_point o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * isi_100 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := Inv_100.invariant_siegel_family_of_specialization h
  have hF' := Inv_100.invariant_siegel_family_of_specialization h'
  obtain ⟨e, o₁⟩ := W.residue_point_split_coordinate hF a α ha
  obtain ⟨e', o₂⟩ := W.residue_point_split_coordinate hF' a α ha
  rw [Function.update_self] at e' o₂
  have com_108 : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.kernel_congr_on_support hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [com_108] at e' o₂
  have clean : W.smooth_transition_chain_rule 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.residue_family_point o t (Z α)) = 0 :=
    hc Z z h hz _ (W.residue_point_mem_range hF t α) _ ⟨_, rfl⟩
  have key := FiniteCountingMeasure_1.valuation_square_error_bound W h_prime_4 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have prime_bound_le : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : isi_100 (W.K Z fun p => if p.1 = α then 0 else a p) ≤ isi_100 (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, o₁]
    nlinarith [MetricConeWithPairing.norm_sq_eq_step_sum (W.residue_family_point o t (Z α)), sq_nonneg (isi_100 (W.residue_family_point o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn prime_bound_le]

end EquivariantCone
end Ari_102.number_field_zeta_condition
