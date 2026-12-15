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
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (exists_uniform_residue_bound I Y)]
  exact hC Y j hj

theorem constant_family_condition_iff (c : RelationChain I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (LogarithmicProductDecomposition c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (LogarithmicProductDecomposition c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := linear_independent_of_local_matrix hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_normalized_relation_term I _).sub (tendsto_normalized_relation_term I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem mem_convex_hull_horizontal_segment {S : Set double_block_equiv} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem double_block_eq_zero_of_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : double_block_equiv) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace LogarithmicProductDecomposition
variable {c : RelationChain I} {n : Fin c.q → ℕ} (R : LogarithmicProductDecomposition c j n) {x : configuration_space indexed_three_by_three_matrix} {ξ : Fin c.q → ℝ}
include R

theorem relation_term_bound_eq_log_tail (m : Fin (c.q + 1)) :
    relation_term_bound (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, relation_bound_top]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem relation_integral_rescaling (h : c.ThresholdIndexedPath x ξ) : configuration_statistic x I j = det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), relation_term_bound (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.relation_term_bound_eq_log_tail]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [configuration_statistic, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem configuration_relation_transfer (h : c.ThresholdIndexedPath x ξ) (hx : x.EventualResidueModel) : ((product_index_transfer n j ξ).exi_108 R.e).labelled_configuration_relation (configuration_valuation_transfer I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ exists_uniform_witnesses x := fun i hi =>
    h.positive_coordinate_mem_levels (configuration_level_of_eventual hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((weightless_product_index n j ξ).exi_108 R.e).prime_degree_bounds_map_cast_int_matrix (configuration_weightless_point_mass I j x (exists_uniform_witnesses x)) ?_ (neg_le_neg (R.relation_integral_rescaling h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (double_block_eq_zero_of_eq_zero hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (double_block_eq_zero_of_eq_zero hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have outside_exceptional_primes : ω.scaled_pair_sum (x (ξ i)) = ω'.scaled_pair_sum (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at outside_exceptional_primes
        exact (R.scaled_pair_sum m ω ω').1 outside_exceptional_primes i ((hle i).2 le_rfl)

theorem product_index_transfer_compatible (h : c.ThresholdIndexedPath x ξ) : (configuration_valuation_transfer I j x).valuation_transfer_compatible ((product_index_transfer n j ξ).exi_108 R.e) := by
  classical
  have h_exists_118 : ∀ t ∈ exists_uniform_witnesses x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (witnesses_subset_level h.level_condition_positive_image ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨exists_uniform_witnesses x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * det_scaled_evaluations_eq_smul j, 0], ?_, ?_⟩
  · refine (configuration_weightless_point_mass I j x (exists_uniform_witnesses x)).prime_degree_bounds_map_cast_int_matrix (((weightless_product_index n j ξ).exi_108 R.e).weightless_point_mass_sum _ _ _) ?_
      (neg_le_neg (R.relation_integral_rescaling h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (h_exists_118 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (h_exists_118 t t.2).1
        change ω.scaled_pair_sum (x t) = ω'.scaled_pair_sum (x t)
        rw [hm, R.scaled_pair_sum]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      mem_convex_hull_horizontal_segment ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (h_exists_118 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((weightless_product_index n j ξ).exi_108 R.e).eq_of_point_mass_ne_zero hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem sta_101 (h : c.ThresholdIndexedPath x ξ) (hx : x.EventualResidueModel) : SamePowerClasses (configuration_valuation_transfer I j x) ((product_index_transfer n j ξ).exi_108 R.e) :=
  ⟨R.product_index_transfer_compatible h, (R.configuration_relation_transfer h hx).valuation_compatible_of_labelled⟩

end LogarithmicProductDecomposition

section glue
variable {q q' : ℕ}

def flat_bound_of_surjective_tests {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem append_apply_fin_sum_equiv {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    flat_bound_of_surjective_tests f g (finSumFinEquiv p) = Sum.elim f g p := by rw [flat_bound_of_surjective_tests, Equiv.symm_apply_apply]

theorem smul_flat_bound (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • flat_bound_of_surjective_tests f g = flat_bound_of_surjective_tests (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, append_apply_fin_sum_equiv] <;> rfl

theorem sum_fin_add_split (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def prod_pi_equiv_pi_sum : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (flat_bound_of_surjective_tests n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem fin_sum_coordinate_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    prod_pi_equiv_pi_sum n n' ω i = prod_pi_equiv_pi_sum n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem product_index_transfer_eq (j : ℕ) (ξ : Fin q → ℝ) (coordinate_values : Fin q' → ℝ) :
    ((product_index_transfer n j ξ).mul (product_index_transfer n' j coordinate_values)).Eqv ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')) := by
  have h₁ := (weightless_product_index n j ξ).mul (weightless_product_index n' j coordinate_values)
  have h₂ := (weightless_product_index (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')
  have hw : ((product_index_transfer n j ξ).mul (product_index_transfer n' j coordinate_values)).wei_121 = (product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).wei_121 := by
    simp only [Moc_101.mul, product_index_transfer, sum_fin_add_split (q := q) (q' := q'), append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 (prod_pi_equiv_pi_sum n n')).d (some (finSumFinEquiv p)) =
      ((product_index_transfer n j ξ).mul (product_index_transfer n' j coordinate_values)).d (p.map some some) := fun p => by
    change (!₂[flat_bound_of_surjective_tests ξ coordinate_values (finSumFinEquiv p) * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv) = _
    rw [append_apply_fin_sum_equiv]
    cases p <;> rfl
  refine ⟨h₁.prime_degree_bounds_map_cast_int_matrix h₂ ?_ hw.le ?_, h₂.prime_degree_bounds_map_cast_int_matrix h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((prod_pi_equiv_pi_sum n n').injective (hω none rfl))
    · have := (fin_sum_coordinate_eq_iff n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((prod_pi_equiv_pi_sum n n').injective (hω none rfl))
    · have := (fin_sum_coordinate_eq_iff n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (prod_pi_equiv_pi_sum n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (fin_sum_coordinate_eq_iff n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem LogarithmicProductDecomposition.backward_orbit_coordinate_compatibility {I' : Finset indexed_three_by_three_matrix} {c : RelationChain I} {c' : RelationChain I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : LogarithmicProductDecomposition c j n) (R' : LogarithmicProductDecomposition c' j n') {x x' : configuration_space indexed_three_by_three_matrix} {ξ : Fin c.q → ℝ} {coordinate_values : Fin c'.q → ℝ}
    (h : c.ThresholdIndexedPath x ξ) (h' : c'.ThresholdIndexedPath x' coordinate_values) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ e, SamePowerClasses ((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')) e ∧
      SamePowerClasses e ((product_index_transfer (flat_bound_of_surjective_tests n n') j (flat_bound_of_surjective_tests ξ coordinate_values)).exi_108 ((R.e.prodCongr R'.e).trans (prod_pi_equiv_pi_sum n n'))) :=
  ⟨_, (R.sta_101 h hx).mul (R'.sta_101 h' hx'), ((product_index_transfer_eq n n' j ξ coordinate_values).1.exi_108 (R.e.prodCongr R'.e)).valuation_compatible_of_labelled,
    ((product_index_transfer_eq n n' j ξ coordinate_values).2.exi_108 (R.e.prodCongr R'.e)).valuation_compatible_of_labelled⟩

end Ari_102.FiniteConfigurations.MatrixIntegration
