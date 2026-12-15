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
  refine (finite_family_count_condition.tendsto_log_ratio_and_nonneg ⟨c, ?_⟩).1
  filter_upwards [hc, h.pair_condition_1, eventually_one_le_log] with i hc hu blo_104
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem WeightedSequenceRelations.normalized_weighted_limit (h : R.WeightedSequenceRelations X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 y)) := by
  have := h.pointwise_measure_bound.tendsto_of_controlled_product.add (tendsto_log_div_scale.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.binary_component.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem WeightedSequenceRelations.shifted_weighted_log_limit (h : R.WeightedSequenceRelations X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.hom_100 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.weighted_log_limit

private theorem WeightedSequenceRelations.tendsto_weighted_log_difference (h : R.WeightedSequenceRelations X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.hom_100 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.weighted_log_limit

private theorem WeightedSequenceRelations.eventually_exp_bounds_right (h : R.WeightedSequenceRelations X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.binary_component, h.pair_condition_1, eventually_one_le_log, eventually_index_pos] with i hx hu hl blo_104
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log blo_104, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem WeightedSequenceRelations.eventually_exp_bounds_left (h : R.WeightedSequenceRelations X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_log_div_scale (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.binary_component, h.pair_condition_1, eventually_one_le_log, eventually_index_pos, h3.eventually_lt h.weighted_log_limit h.depth]
    with i hx hu hl blo_104 hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right blo_104] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log blo_104, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem WeightedSequenceRelations.valuation_condition_add_log (h : R.WeightedSequenceRelations X Y W x y w u) : R.max_valuation_eq_pow_mul_max_valuation fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.pointwise_measure_bound.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.binary_component, eventually_one_le_log] with i h₁ h₂ h₃
    linarith

private theorem constant_one_smul (Z : prime_residue_family) : algebraic_relation_of_cofinite_specializations (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem WeightedSequenceRelations.weighted_bound_of_sequence_relations (h : R.WeightedSequenceRelations X Y W x y w u) (k : κ) :
    R.locus_weight_bound (X k + algebraic_relation_of_cofinite_specializations u • Y k) fun i => y i + Real.log (u i) := by
  have := eventually_coprime_residue_bound h.finite_index_condition_3 (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_exp_bounds_left h.valuation_condition_add_log
  rwa [constant_one_smul, add_comm] at this
theorem WeightedSequenceRelations.locus_weight_smul_add (h : R.WeightedSequenceRelations X Y W x y w u) (k : κ) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := eventually_coprime_residue_bound h.finite_index_condition_3 (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_exp_bounds_right h.size
  rwa [constant_one_smul] at this
theorem WeightedSequenceRelations.weighted_sequence_vanishing_bounds (h : R.WeightedSequenceRelations X Y W x y w u) : R.hom_100 (fun i => Real.log (u i)) ≤ R.hom_100 y ∧ R.hom_100 x = R.hom_100 y ∧
    R.hom_100 (fun i => x i + Real.log (u i)) = R.hom_100 y + R.hom_100 (fun i => Real.log (u i)) ∧
    R.hom_100 (fun i => y i + Real.log (u i)) = R.hom_100 y + R.hom_100 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product ?_, padic_limit_eq_of_congruent h.normalized_weighted_limit,
    padic_limit_eq_of_congruent (h.shifted_weighted_log_limit h.normalized_weighted_limit), padic_limit_eq_of_congruent (h.shifted_weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product)⟩
  filter_upwards [h.pair_condition_1, eventually_one_le_log, eventually_index_pos] with i hu hl blo_104
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) blo_104.le
theorem WeightedSequenceRelations.homogeneous_difference_bound (h : R.WeightedSequenceRelations X Y W x y w u) :
    R.PeriodIsogenyData (Sum.elim (fun k => X k + algebraic_relation_of_cofinite_specializations u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.hom_100 y + R.hom_100 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.hom_100 y - R.hom_100 fun i => Real.log (u i)) fun β => R.hom_100 (w β))) := by
  have hswap : R.prime_residue_bounds (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.finite_index_condition_3.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    weighted_residue_sum_bound_1 hswap h.eventually_exp_bounds_left (h.shifted_weighted_log_limit h.pointwise_measure_bound.tendsto_of_controlled_product) (h.tendsto_weighted_log_difference h.normalized_weighted_limit)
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
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset prime_measure_index := fun b i => Finset.univ.image fun α => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    exists_siegel_combination_matrix eval_sum_elim_eq_algebra_map_mul c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (admissible_error_sequence.expansion_const_mul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end UltrafilterScale

end Ari_102.number_field_zeta_condition
