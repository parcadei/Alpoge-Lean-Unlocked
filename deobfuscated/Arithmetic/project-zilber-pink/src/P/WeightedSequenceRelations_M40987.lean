module
public import P.FinitePolynomialSystemEstimate_M61676
import P.JointLawEqProduct_M64699
import P.ExistsSiegelCombinationMatrix_M67877

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace UltrafilterScale
open FinitePrimeMeasures FiniteMeasureSpaces
variable {R : UltrafilterScale} {κ τ : Type} [Fintype κ] [Fintype τ]
structure WeightedSequenceRelations (R : UltrafilterScale) (X Y : κ → prime_residue_family) (W : τ → prime_residue_family) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  finite_index_condition_3 : R.prime_residue_bounds (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  binary_component : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  pair_condition_1 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.hom_100 fun i => Real.log (u i)
  pointwise_measure_bound : R.max_valuation_eq_pow_mul_max_valuation y
  size : R.max_valuation_eq_pow_mul_max_valuation fun i => x i + Real.log (u i)
variable {X Y : κ → prime_residue_family} {W : τ → prime_residue_family} {x y w u}
private theorem WeightedSequenceRelations.weighted_log_limit (h : R.WeightedSequenceRelations X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.pointwise_measure_bound.2
  refine tendsto_ultrafilter_of_bounded (C := c) ?_
  filter_upwards [h.pair_condition_1, hc, eventually_one_le_log (R := R), eventually_index_pos] with i hu hy hl blo_104
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 blo_104.le), div_le_iff₀ blo_104]
  linarith [hu.2]
private theorem WeightedSequenceRelations.normalized_weighted_limit (h : R.WeightedSequenceRelations X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 y)) := by
  have := h.pointwise_measure_bound.tendsto_of_controlled_product.add ((tendsto_log_div_scale (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.binary_component] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem WeightedSequenceRelations.shifted_weighted_log_limit (h : R.WeightedSequenceRelations X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.hom_100 fun i => Real.log (u i))) :=
  (hz.add h.weighted_log_limit).congr fun _ => (add_div _ _ _).symm
private theorem WeightedSequenceRelations.tendsto_weighted_log_difference (h : R.WeightedSequenceRelations X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.hom_100 fun i => Real.log (u i))) :=
  (hz.sub h.weighted_log_limit).congr fun _ => (sub_div _ _ _).symm
private theorem WeightedSequenceRelations.exists_same_power_classes_generated (h : R.WeightedSequenceRelations X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.pair_condition_1, h.binary_component, eventually_index_pos, eventually_one_le_log] with i hu hx blo_104 hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log blo_104] at h1
  refine ⟨blo_104, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log blo_104, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log blo_104, sq]
private theorem WeightedSequenceRelations.eventually_exp_bounds_right (h : R.WeightedSequenceRelations X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.exists_same_power_classes_generated] with i ⟨blo_104, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem WeightedSequenceRelations.eventually_exp_bounds_left (h : R.WeightedSequenceRelations X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.weighted_log_limit.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (tendsto_log_div_scale (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.hom_100 fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.exists_same_power_classes_generated, h1, h2] with i ⟨blo_104, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ blo_104] at h1
  rw [div_lt_iff₀ blo_104] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log blo_104]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem WeightedSequenceRelations.valuation_condition_add_log (h : R.WeightedSequenceRelations X Y W x y w u) : R.max_valuation_eq_pow_mul_max_valuation fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.pointwise_measure_bound.1, h.exists_same_power_classes_generated] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.binary_component, h.exists_same_power_classes_generated] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem constant_one_smul (Z : prime_residue_family) : algebraic_relation_of_cofinite_specializations (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem WeightedSequenceRelations.weighted_bound_of_sequence_relations (h : R.WeightedSequenceRelations X Y W x y w u) (k : κ) :
    R.locus_weight_bound (X k + algebraic_relation_of_cofinite_specializations u • Y k) fun i => y i + Real.log (u i) := by
  have := eventually_coprime_residue_bound h.finite_index_condition_3 (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_exp_bounds_left h.valuation_condition_add_log
  rw [constant_one_smul, add_comm] at this
  exact this
theorem WeightedSequenceRelations.locus_weight_smul_add (h : R.WeightedSequenceRelations X Y W x y w u) (k : κ) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := eventually_coprime_residue_bound h.finite_index_condition_3 (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.eventually_exp_bounds_right h.size
  rw [constant_one_smul] at this
  exact this
theorem WeightedSequenceRelations.weighted_sequence_vanishing_bounds (h : R.WeightedSequenceRelations X Y W x y w u) : R.hom_100 (fun i => Real.log (u i)) ≤ R.hom_100 y ∧ R.hom_100 x = R.hom_100 y ∧
    R.hom_100 (fun i => x i + Real.log (u i)) = R.hom_100 y + R.hom_100 (fun i => Real.log (u i)) ∧
    R.hom_100 (fun i => y i + Real.log (u i)) = R.hom_100 y + R.hom_100 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product ?_, padic_limit_eq_of_congruent h.normalized_weighted_limit,
    padic_limit_eq_of_congruent (h.shifted_weighted_log_limit h.normalized_weighted_limit), padic_limit_eq_of_congruent (h.shifted_weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product)⟩
  filter_upwards [h.pair_condition_1, h.exists_same_power_classes_generated] with i hu ⟨blo_104, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) blo_104.le
theorem WeightedSequenceRelations.homogeneous_difference_bound (h : R.WeightedSequenceRelations X Y W x y w u) :
    R.PeriodIsogenyData (Sum.elim (fun k => X k + algebraic_relation_of_cofinite_specializations u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.hom_100 y + R.hom_100 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.hom_100 y - R.hom_100 fun i => Real.log (u i)) fun β => R.hom_100 (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.prime_residue_bounds (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.finite_index_condition_3.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := weighted_residue_sum_bound_1 hc h.eventually_exp_bounds_left (h.shifted_weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product) (h.tendsto_weighted_log_difference h.normalized_weighted_limit)
  rw [show (fun k => X k + algebraic_relation_of_cofinite_specializations u • Y k) = fun k => algebraic_relation_of_cofinite_specializations u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem WeightedSequenceRelations.homogeneous_residue_difference (h : R.WeightedSequenceRelations X Y W x y w u) :
    R.PeriodIsogenyData (Sum.elim (fun k => algebraic_relation_of_cofinite_specializations u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.hom_100 y + R.hom_100 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.hom_100 y - R.hom_100 fun i => Real.log (u i)) fun β => R.hom_100 (w β))) :=
  weighted_residue_sum_bound_1 h.finite_index_condition_3 h.eventually_exp_bounds_right (h.shifted_weighted_log_limit h.normalized_weighted_limit) (h.tendsto_weighted_log_difference h.pointwise_measure_bound.tendsto_of_controlled_product)
theorem eventually_pairwise_coprime {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i))
    (eval_sum_elim_eq_algebra_map_mul : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.residue_family_compatible_1 Z fun α i => ∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b i) :
    ∃ H : κ → Set ProjectiveVarieties_1, projective_family_condition H ∧ ∀ b, ∀ g ∈ H b, ∀ α, eval_sum_elim_eq_algebra_map_mul α = c b → R.SubmodulePreorder (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : ProjectiveVarieties_1 := fun i => if hi : P i then (exists_siegel_combination_matrix eval_sum_elim_eq_algebra_map_mul c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset prime_measure_index := fun b i => {α | eval_sum_elim_eq_algebra_map_mul α = c b}.toFinset.image fun α => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : configuration_permutation_subgroup).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine admissible_error_sequence.mono' (admissible_error_sequence.expansion_const_mul hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (exists_siegel_combination_matrix eval_sum_elim_eq_algebra_map_mul c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (exists_siegel_combination_matrix eval_sum_elim_eq_algebra_map_mul c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end UltrafilterScale

end Ari_102.number_field_zeta_condition
