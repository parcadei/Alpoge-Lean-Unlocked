module

public import P.ThresholdIndexedPath_M70938
public import P.ExistsBoundAfterMatrixMap_M41170
public import P.FlatConditionTranspose_M42797

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration
variable {I : Finset indexed_three_by_three_matrix} {j : ℕ}

structure LogarithmicProductDecomposition (c : RelationChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : CMFieldProperties_1 I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = relation_term_bound (c.Y i.castSucc) I j - relation_term_bound (c.Y i.succ) I j
  scaled_pair_sum : ∀ m ω ω', ω.scaled_pair_sum (c.Y m) = ω'.scaled_pair_sum (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_normalized_relation_term (I : Finset indexed_three_by_three_matrix) (Y : RelationTerm indexed_three_by_three_matrix) :
    Tendsto (fun j => relation_term_bound Y I j / 2 ^ j) atTop (𝓝 (exists_uniform_residue_bound I Y)) := by
  obtain ⟨C, hC⟩ := exists_uniform_relation_error I
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : relation_term_bound Y I j / 2 ^ j - exists_uniform_residue_bound I Y = (relation_term_bound Y I j - 2 ^ j * exists_uniform_residue_bound I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem constant_family_condition_iff (c : RelationChain I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (LogarithmicProductDecomposition c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (LogarithmicProductDecomposition c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := linear_independent_of_local_matrix hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendsto_normalized_relation_term I (c.Y i.castSucc)).sub (tendsto_normalized_relation_term I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem double_block_eq_zero_of_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : double_block_equiv) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem mem_convex_hull_horizontal_segment {S : Set double_block_equiv} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with analytic_polynomial_condition_of_special_linear | analytic_polynomial_condition_of_special_linear
  · obtain rfl : a = 0 := le_antisymm (analytic_polynomial_condition_of_special_linear ▸ hab) ha
    rw [double_block_eq_zero_of_eq_zero rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha analytic_polynomial_condition_of_special_linear.le, div_le_one_of_le₀ hab analytic_polynomial_condition_of_special_linear.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace LogarithmicProductDecomposition
variable {c : RelationChain I} {n : Fin c.q → ℕ} (R : LogarithmicProductDecomposition c j n) {x : configuration_space indexed_three_by_three_matrix} {ξ : Fin c.q → ℝ}
include R

theorem relation_term_bound_eq_log_tail (m : Fin (c.q + 1)) :
    relation_term_bound (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, relation_bound_top]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show relation_term_bound (c.Y k.castSucc) I j = relation_term_bound (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem relation_integral_rescaling (h : c.ThresholdIndexedPath x ξ) : configuration_statistic x I j = det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      relation_term_bound (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.relation_term_bound_eq_log_tail]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [configuration_statistic, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem configuration_relation_transfer (h : c.ThresholdIndexedPath x ξ) (hx : x.EventualResidueModel) : ((product_index_transfer n j ξ).exi_108 R.e).labelled_configuration_relation (configuration_valuation_transfer I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ exists_uniform_witnesses x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.positive_coordinate_mem_levels (configuration_level_of_eventual hx))
  refine ((weightless_product_index n j ξ).exi_108 R.e).prime_degree_bounds_map_cast_int_matrix (configuration_weightless_point_mass I j x (exists_uniform_witnesses x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (double_block_eq_zero_of_eq_zero h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -configuration_statistic x I j
    rw [R.relation_integral_rescaling h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (double_block_eq_zero_of_eq_zero h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((configuration_level_of_eventual hx).1 _ hm)
        refine (R.scaled_pair_sum m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem product_index_transfer_compatible (h : c.ThresholdIndexedPath x ξ) : (configuration_valuation_transfer I j x).valuation_transfer_compatible ((product_index_transfer n j ξ).exi_108 R.e) := by
  classical
  have hb := witnesses_subset_level h.level_condition_positive_image
  let M : exists_uniform_witnesses x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let scaled_pair_sum : ∀ p, CMFieldProperties_1 I j → M p := fun p ω => some (R.e ω p.2)
  let q : exists_uniform_witnesses x × Fin c.q → double_block_equiv := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * det_scaled_evaluations_eq_smul j, 0]
  refine ⟨exists_uniform_witnesses x × Fin c.q, inferInstance, M, inferInstance, scaled_pair_sum, q, ?_, fun p => ?_⟩
  · refine (configuration_weightless_point_mass I j x (exists_uniform_witnesses x)).prime_degree_bounds_map_cast_int_matrix (((weightless_product_index n j ξ).exi_108 R.e).weightless_point_mass_sum M scaled_pair_sum q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv) = !₂[ξ i * det_scaled_evaluations_eq_smul j, 0]
        rw [min_self]
    · show -configuration_statistic x I j ≤ -(det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.relation_integral_rescaling h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.scaled_pair_sum (x t) = ω'.scaled_pair_sum (x t)
        rw [hm, R.scaled_pair_sum]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv) = !₂[t * det_scaled_evaluations_eq_smul j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact mem_convex_hull_horizontal_segment ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((weightless_product_index n j ξ).exi_108 R.e).eq_of_point_mass_ne_zero hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem sta_101 (h : c.ThresholdIndexedPath x ξ) (hx : x.EventualResidueModel) : SamePowerClasses (configuration_valuation_transfer I j x) ((product_index_transfer n j ξ).exi_108 R.e) := by
  exact ⟨R.product_index_transfer_compatible h, (R.configuration_relation_transfer h hx).valuation_compatible_of_labelled⟩

end LogarithmicProductDecomposition

section glue
variable {q q' : ℕ}

def flat_bound_of_surjective_tests {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem append_apply_fin_sum_equiv {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    flat_bound_of_surjective_tests f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [flat_bound_of_surjective_tests]

theorem smul_flat_bound (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • flat_bound_of_surjective_tests f g = flat_bound_of_surjective_tests (y • f) (y • g) := by
  funext i
  simp only [flat_bound_of_surjective_tests, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_fin_add_split (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def prod_pi_equiv_pi_sum : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (flat_bound_of_surjective_tests n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem fin_sum_coordinate_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    prod_pi_equiv_pi_sum n n' ω i = prod_pi_equiv_pi_sum n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem product_index_transfer_eq (j : ℕ) (ξ : Fin q → ℝ) (coordinate_values : Fin q' → ℝ) :
    ((product_index_transfer n j ξ).mul (product_index_transfer n' j coordinate_values)).Eqv
      ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')) := by
  have hd := (weightless_product_index n j ξ).mul (weightless_product_index n' j coordinate_values)
  have hg := (weightless_product_index (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')
  have wei_121 : ((product_index_transfer n j ξ).mul (product_index_transfer n' j coordinate_values)).wei_121 =
      ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')).wei_121 := by
    simp only [product_index_transfer, Moc_101.mul, Moc_101.exi_108, sum_fin_add_split, append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[flat_bound_of_surjective_tests ξ coordinate_values (finSumFinEquiv p) * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv) =
      !₂[Sum.elim ξ coordinate_values p * det_scaled_evaluations_eq_smul j, 0] := fun p => by rw [append_apply_fin_sum_equiv]
  have g : ∀ p ω ω', prod_pi_equiv_pi_sum n n' ω (finSumFinEquiv p) = prod_pi_equiv_pi_sum n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [fin_sum_coordinate_eq_iff, Equiv.symm_apply_apply]
  refine ⟨hd.prime_degree_bounds_map_cast_int_matrix hg ?_ wei_121.le ?_, hg.prime_degree_bounds_map_cast_int_matrix hd ?_ wei_121.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((prod_pi_equiv_pi_sum n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((prod_pi_equiv_pi_sum n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (prod_pi_equiv_pi_sum n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem LogarithmicProductDecomposition.backward_orbit_coordinate_compatibility {I' : Finset indexed_three_by_three_matrix} {c : RelationChain I} {c' : RelationChain I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : LogarithmicProductDecomposition c j n) (R' : LogarithmicProductDecomposition c' j n') {x x' : configuration_space indexed_three_by_three_matrix} {ξ : Fin c.q → ℝ} {coordinate_values : Fin c'.q → ℝ}
    (h : c.ThresholdIndexedPath x ξ) (h' : c'.ThresholdIndexedPath x' coordinate_values) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ e, SamePowerClasses ((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')) e ∧
      SamePowerClasses e ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108
        ((R.e.prodCongr R'.e).trans (prod_pi_equiv_pi_sum n n'))) := by
  refine ⟨_, (R.sta_101 h hx).mul (R'.sta_101 h' hx'), ?_⟩
  have H := product_index_transfer_eq n n' j ξ coordinate_values
  exact ⟨(H.1.exi_108 (Prod.map R.e R'.e)).valuation_compatible_of_labelled, (H.2.exi_108 (Prod.map R.e R'.e)).valuation_compatible_of_labelled⟩

end Ari_102.FiniteConfigurations.MatrixIntegration
