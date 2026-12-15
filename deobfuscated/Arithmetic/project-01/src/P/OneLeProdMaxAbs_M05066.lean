import P.PointTransferHypotheses_M36082
import P.LogSupDiscrepancyBound_M16935
import P.DerivationMemAdjoin_M09898
import P.OneLeProdMaxAbs_M73914
import P.LogProdMaxOneEqSumPosLog_M26874
import P.ValuationComparisonOfLinearForms_M79718

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module w_arith.dyadic_derivation_condition.FinitePlaces_1

namespace w_arith.dyadic_derivation_condition.ExtendedAbsoluteValues

def operator_constants {k K : Type} {p M c s : ℕ} : ValuationOperatorBounds k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem valuation_comparison_of_point {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have h_loc_23187 : z.val 0 = 0 := by rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [h_loc_23187, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem valuation_comparison_of_local_agreement_1 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (valuation_comparison_of_point z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem one_le_prod_max_abs {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem prod_max_one_mono {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_prod_max_abs w S₁ g)) (one_le_prod_max_abs w _ g)

end w_arith.dyadic_derivation_condition.ExtendedAbsoluteValues

namespace w_arith.dyadic_derivation_condition

open ExtendedAbsoluteValues

theorem theta_valuation_of_bombieri_lang_and_valuation : point_transfer_theta_valuation_condition := by
  intro compactness number_field_valuation_6 relative_arithmetic_height k K _ _ _ _ Y Δ p m τ f hlo_133
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, h_loc_13832⟩ := relative_arithmetic_height k K Y Δ p m τ f hlo_133
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have h_loc_16015 := exists_nonzero_homogeneous_auxiliary Δ D (E : Set K) m f h_loc_13832
  obtain ⟨s, hs⟩ := compactness K (The_100 Δ (p := p)) (theta_value_support Δ D E m f) (bounded_coordinate_set Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := h_loc_16015 O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_mem_1312, h_mem_1062, -⟩ := h_loc_13832 ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ bounded_coordinate_set Δ D E c, O.valuation b < 1) → theta_value_entry_nonvanishing Δ D E c := by
    intro O c hB
    by_contra wed_100
    have := hB 1 (by simp [bounded_coordinate_set, wed_100])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (theta_value_entry_nonvanishing Δ D E)).biUnion fun c => (valuation_comparison_of_linear_forms Δ c).toFinset) with h_arg_1752
  have hU : ∀ u ∈ U, complement_jacobian D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [h_arg_1752, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨h_mem_1062, h_mem_1312⟩
    · exact theta_table_valuation Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_mem_1970 : ∀ c ∈ s, ∀ u, theta_value_entry_nonvanishing Δ D E c → valuation_comparison_of_linear_forms Δ c = some u → u ∈ U := fun c hc u wed_100 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, wed_100⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set eva_110 : Fin U.card → Fin p → K := fun β => (e.symm β).1 with h_arg_8130
  have h_ne_zero_489 : ∀ β, complement_jacobian D (eva_110 β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have h_mem_2095 : ∀ β i, eva_110 β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have h_ne_zero_433 : ∀ β i, eva_110 β i ≠ 0 := by
    intro β i h0
    apply h_ne_zero_489 β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have h_le_8273 : ∀ β, complement_jacobian D (eva_110 β) ∈ E := fun β => derivations_on_algebraic_coordinates τ f D hD halg (eva_110 β) (h_mem_2095 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / complement_jacobian D (eva_110 β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have wed_100 := hvalid O c hB
    have hsome := theta_table_valuation_condition Δ D (E : Set K) hk wed_100 hB
    have hu : valuation_comparison_of_linear_forms Δ c = some ((valuation_comparison_of_linear_forms Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, h_mem_1970 c hc _ wed_100 hu⟩, ?_⟩
    simp only [h_arg_8130, Equiv.symm_apply_apply]
    exact valuation_bound_of_coordinates Δ D (E : Set K) m f wed_100 hu hA hB i
  choose Sc valuation_intertwining_error_le aeval_tower_eq_eval_map h_loc_10337 h_arg_9182 using fun i => exists_finite_bound_of_valuation_cover (k := k) (fun β => complement_jacobian D (eva_110 β) ^ m) (f i)
    (fun β => pow_ne_zero _ (h_ne_zero_489 β)) (hdom i)
  set regular_level_log_bounds : Finset k := (s.filter (theta_value_entry_nonvanishing Δ D E)).biUnion operator_constants
  have hconst : ∀ a ∈ regular_level_log_bounds, ∃ c ∈ s, theta_value_entry_nonvanishing Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [operator_constants, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [operator_constants] at ha
  have h_ne_zero_15 : ∀ a ∈ regular_level_log_bounds, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, wed_100, rfl⟩ := hconst a ha
    exact wed_100
  set S : Finset k := regular_level_log_bounds ∪ regular_level_log_bounds.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have h_subset_48 : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have h_mem_621 : ∀ a ∈ regular_level_log_bounds, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have h_mem_895 : ∀ a ∈ regular_level_log_bounds, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {complement_jacobian D (eva_110 β), (complement_jacobian D (eva_110 β))⁻¹} ∪ Finset.univ.image (eva_110 β) ∪
      Finset.univ.image (fun i => (eva_110 β i)⁻¹)) ∪ S.image (algebraMap k K) with h_arg_2184
  set G : Finset K := s.biUnion fun c => theta_value_support Δ D E m f c ∪ bounded_coordinate_set Δ D E c
  set transform_compatible : ℕ := ∏ i, valuation_intertwining_error_le i
  have h_loc_20771 : (1 : ℝ) ≤ transform_compatible := by
    have : 1 ≤ transform_compatible := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => h_loc_10337 i
    exact_mod_cast this
  have h_loc_4677 : ∀ i, (valuation_intertwining_error_le i : ℝ) ≤ transform_compatible := by
    intro i
    have : valuation_intertwining_error_le i ∣ transform_compatible := Finset.dvd_prod_of_mem valuation_intertwining_error_le (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := h_loc_20771; exact_mod_cast (zero_lt_one.trans_le this)) this
  set SplitInvariantFrame : ℕ := ∑ i, aeval_tower_eq_eval_map i
  have h_le_3379 : ∀ i, aeval_tower_eq_eval_map i ≤ SplitInvariantFrame := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_lt_325 : 0 ≤ Real.log transform_compatible := Real.log_nonneg h_loc_20771
  refine ⟨D, U.card, eva_110, G, G₀, S, Real.log transform_compatible + SplitInvariantFrame + m, hD, fun β => ⟨h_ne_zero_489 β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [h_arg_2184, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact h_le_8273 β
    · exact inv_mem (h_le_8273 β)
    · exact h_mem_2095 β i
    · exact inv_mem (h_mem_2095 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T h_mem_1416 hG₀ hlo_168
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have generator_lattice_pairs : ∀ β, ∀ a ∈ ({complement_jacobian D (eva_110 β), (complement_jacobian D (eva_110 β))⁻¹} ∪ Finset.univ.image (eva_110 β) ∪
      Finset.univ.image (fun i => (eva_110 β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have h_mem_952 : ∀ β, complement_jacobian D (eva_110 β) ∈ z.A := fun β => generator_lattice_pairs β _ (by simp)
  have h_mem_1933 : ∀ β, (complement_jacobian D (eva_110 β))⁻¹ ∈ z.A := fun β => generator_lattice_pairs β _ (by simp)
  have mu : ∀ β i, eva_110 β i ∈ z.A := fun β i => generator_lattice_pairs β _ (by simp)
  have mu' : ∀ β i, (eva_110 β i)⁻¹ ∈ z.A := fun β i => generator_lattice_pairs β _ (by simp)
  have power_series_ideal_1 : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ theta_value_support Δ D E m f c ∪ bounded_coordinate_set Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by
    intro h0
    apply hlo_133.2.1.1
    simp [exists_joint_modular_model, h0]
  set J : Fin U.card → F := fun β => z.val (complement_jacobian D (eva_110 β)) with h_loc_2352
  set weight_sequence_coordinate : Fin U.card → Fin p → F := fun β i => z.val (eva_110 β i) with h_arg_10219
  have h_loc_4412 : ∀ β, J β ≠ 0 := fun β => specialization_bound_of_alg_size z (h_mem_952 β) (h_mem_1933 β) (h_ne_zero_489 β)
  have hUne : ∀ β i, weight_sequence_coordinate β i ≠ 0 := fun β i => specialization_bound_of_alg_size z (mu β i) (mu' β i) (h_ne_zero_433 β i)
  have h_ne_zero_139 : z.val (f 0) ≠ 0 := specialization_bound_of_alg_size z (matrix_coordinate_polynomial_of_nondegenerate 0) (mf' 0) eq_zero_of_rat_mul_integral
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_arg_6613 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose local_valuation_ring h_loc_11557 using fun w : FinitePlace F => number_field_valuation_6 K F z w.1 (hna w)
  choose bounded_weighted_family_estimate h_arg_10908 h_arg_10440 h_arg_5864 using fun w => hs (local_valuation_ring w)
  have h_loc_4947 : ∀ w, theta_value_entry_nonvanishing Δ D E (bounded_weighted_family_estimate w) := fun w => hvalid _ _ (h_arg_5864 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ regular_level_log_bounds, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (valuation_comparison_of_linear_forms Δ (bounded_weighted_family_estimate w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := theta_table_local_bound Δ (Option.not_isSome_iff_eq_none.1 hn)
    have wed_100 := h_loc_4947 w
    have hmem : a ∈ regular_level_log_bounds := Finset.mem_biUnion.2 ⟨bounded_weighted_family_estimate w, Finset.mem_filter.2 ⟨h_arg_10908 w, wed_100⟩, by
      rw [ha]; simp [operator_constants]⟩
    rw [ha] at wed_100
    have hB : algebraMap k K a ∈ bounded_coordinate_set Δ D E (bounded_weighted_family_estimate w) := by
      rw [ha]; simp [bounded_coordinate_set, wed_100, theta_constraint_entries]
    have h1 := (h_loc_11557 w _ (power_series_ideal_1 a (h_mem_621 a hmem))).2.1 (h_arg_5864 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set joint_relation_ideal : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(valuation_comparison_of_linear_forms Δ (bounded_weighted_family_estimate w)).get (hsome w hg), h_mem_1970 _ (h_arg_10908 w) _ (h_loc_4947 w) (Option.some_get _).symm⟩ else h_arg_6613 w
    with h_arg_12115
  set ThetaTransformationLaw : FinitePlace F → ℝ := fun w => Real.log (w (J (joint_relation_ideal w))) -
    if ∃ i, w (weight_sequence_coordinate (joint_relation_ideal w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_arg_5712
  have h_finite_34 : ThetaTransformationLaw.support.Finite := by
    convert finite_place_log_correction J weight_sequence_coordinate h_loc_4412 hUne joint_relation_ideal
  have h_loc_23489 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have adj_101 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ regular_level_log_bounds, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, eva_108⟩ := this
      rcases eva_108.lt_or_gt with hlt | hgt
      · have hA := power_series_ideal_1 a (h_mem_621 a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact power_series_ideal_1 _ (h_mem_895 a ha)
        have h_ne_zero_207 : z.val (algebraMap k K a) ≠ 0 :=
          specialization_bound_of_alg_size z hA hA' ((map_ne_zero (algebraMap k K)).2 (h_ne_zero_15 a ha))
        have h_lt_797 : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, map_inv_of_mem z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 h_ne_zero_207) |>.2 hlt
        have h1 := log_norm_le_pos_log w h_lt_797
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_mem_895 a ha)
        linarith
      · have h1 := log_norm_le_pos_log w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_mem_621 a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := log_norm_le_pos_log w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * ThetaTransformationLaw w +
      (SplitInvariantFrame + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have adj_101 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have h_loc_3361 : (0 : ℝ) ≤ SplitInvariantFrame + m := by positivity
    by_cases hg : good w
    · set u := (valuation_comparison_of_linear_forms Δ (bounded_weighted_family_estimate w)).get (hsome w hg) with h_arg_9824
      have hu : valuation_comparison_of_linear_forms Δ (bounded_weighted_family_estimate w) = some u := (Option.some_get _).symm
      have h_loc_14671 : eva_110 (joint_relation_ideal w) = u := by simp [h_arg_12115, hg, h_arg_8130, h_arg_9824]
      have hA : ∀ a ∈ theta_value_support Δ D E m f (bounded_weighted_family_estimate w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        valuation_comparison_of_point z (local_valuation_ring w) w.1 (h_loc_11557 w) (h_mem_1416 a (mG _ (h_arg_10908 w) a (Finset.mem_union_left _ ha))) (h_arg_10440 w a ha)
      have hB : ∀ b ∈ bounded_coordinate_set Δ D E (bounded_weighted_family_estimate w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        valuation_comparison_of_local_agreement_1 z (local_valuation_ring w) w.1 (h_loc_11557 w) (h_mem_1416 b (mG _ (h_arg_10908 w) b (Finset.mem_union_right _ hb))) (h_arg_5864 w b hb)
      have key := galois_embedding_estimate Δ D (E : Set K) m f z w (bounded_weighted_family_estimate w) u (h_loc_4947 w) hu hA hB matrix_coordinate_polynomial_of_nondegenerate h_ne_zero_139 (h_loc_14671 ▸ h_mem_952 (joint_relation_ideal w))
        (h_loc_14671 ▸ h_mem_1933 (joint_relation_ideal w)) (fun i => h_loc_14671 ▸ ⟨mu (joint_relation_ideal w) i, mu' (joint_relation_ideal w) i⟩) (hlo_168 w hg.1)
      have hT : ThetaTransformationLaw w = Real.log (w (z.val (complement_jacobian D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_arg_5712, h_loc_2352, h_arg_10219, h_loc_14671]
      rw [hT]
      nlinarith
    · have h_loc_14671 : joint_relation_ideal w = h_arg_6613 w := by simp [h_arg_12115, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := one_le_prod_max_abs w.1 S _
      have h_loc_16021 : 0 < w (J (h_arg_6613 w)) := FinitePlace.pos_iff.2 (h_loc_4412 _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ SplitInvariantFrame * w (J (h_arg_6613 w)) ^ m := by
        intro i
        have h := (h_arg_9182 i F z (matrix_coordinate_polynomial_of_nondegenerate i) (mf' i) (fun β => pow_mem (h_mem_952 β) m) (fun a ha => power_series_ideal_1 a (h_subset_48 i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (complement_jacobian D (eva_110 β) ^ m))) ≤ w (J (h_arg_6613 w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [valuation_bound_of_curve_expansion z (h_mem_952 β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ aeval_tower_eq_eval_map i ≤ P ^ SplitInvariantFrame :=
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_prod_max_abs w.1 _ _)) (prod_max_one_mono w.1 _ (h_subset_48 i))
            _).trans (pow_le_pow_right₀ hP1 (h_le_3379 i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := log_sup_discrepancy_bound w.1 (fun i => z.val (f i)) h_ne_zero_139 one_pos (by positivity) h_loc_16021 m hb
      have h_le_110 : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        log_prod_max_one_eq_sum_pos_log w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, h_le_110] at key
      have hT : Real.log (w (J (h_arg_6613 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ThetaTransformationLaw w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (one_lt_abs_norm_height_one w)).le
        simp only [h_arg_5712, h_loc_14671]
        split_ifs <;> linarith
      have hN := h_loc_23489 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have commutator_of_weight_vector : Real.log (⨆ i, w (z.val (f i))) ≤
          SplitInvariantFrame * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (h_arg_6613 w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have spe_100 := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log transform_compatible +
      SplitInvariantFrame * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := one_le_prod_max_abs v.1 S _
    have h_loc_16021 : 0 < v (J (aI v)) := v.pos_iff.2 (h_loc_4412 _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (transform_compatible * P ^ SplitInvariantFrame) * v (J (aI v)) ^ m := by
      intro i
      have h := (h_arg_9182 i F z (matrix_coordinate_polynomial_of_nondegenerate i) (mf' i) (fun β => pow_mem (h_mem_952 β) m) (fun a ha => power_series_ideal_1 a (h_subset_48 i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (complement_jacobian D (eva_110 β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [valuation_bound_of_curve_expansion z (h_mem_952 β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ aeval_tower_eq_eval_map i ≤ P ^ SplitInvariantFrame :=
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_prod_max_abs v.1 _ _)) (prod_max_one_mono v.1 _ (h_subset_48 i))
          _).trans (pow_le_pow_right₀ hP1 (h_le_3379 i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (h_loc_4677 i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := log_sup_discrepancy_bound v.1 (fun i => z.val (f i)) h_ne_zero_139 one_pos (by positivity) h_loc_16021 m hb
    have h_le_110 : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      log_prod_max_one_eq_sum_pos_log v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, h_le_110] at key
    exact key
  have h_le_4222 := finite_place_support_estimate (fun i => z.val (f i)) h_ne_zero_139 (fun v => Real.log (v (J (aI v)))) ThetaTransformationLaw h_finite_34 S
    (fun a => z.val (algebraMap k K a)) T (Real.log transform_compatible) SplitInvariantFrame m h_lt_325 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, joint_relation_ideal, h_le_4222.trans_eq ?_⟩
  simp only [adelic_height, h_arg_5712, h_loc_2352, h_arg_10219]

end w_arith.dyadic_derivation_condition
