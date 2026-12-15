module

public import P.ExistsAdditiveLpIsometry_M03889
public import P.SquareCornerBounds_M16123

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def split_permuted_configuration (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : CMFieldProperties_1 (I ∪ I') j) :
    CMFieldProperties_1 I j × CMFieldProperties_1 I' j :=
  ((g c).1 • ω.exists_residue_specialization subset_union_left, (g c).2 • ω.exists_residue_specialization subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_configuration_injective (c : Fin m) : Function.Injective (split_permuted_configuration g c : CMFieldProperties_1 (I ∪ I') j → _) := fun _ _ h =>
  CMFieldProperties_1.split_injective subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem scaled_pair_eq_smul_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : RelationTerm indexed_three_by_three_matrix) (ω ω' : CMFieldProperties_1 I j) :
    (σ • ω).scaled_pair_sum Y = (σ • ω').scaled_pair_sum Y ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y := by
  rw [CMFieldProperties_1.scaled_pair_sum_smul, CMFieldProperties_1.scaled_pair_sum_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem split_configuration_coordinate_eq (hx : configuration_constraint I x) (hx' : configuration_constraint I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : CMFieldProperties_1 (I ∪ I') j) :
    ω.scaled_pair_sum (x.add x' e) = ω'.scaled_pair_sum (x.add x' e) ↔ (split_permuted_configuration g c ω).1.scaled_pair_sum (x e) = (split_permuted_configuration g c ω').1.scaled_pair_sum (x e) ∧
      (split_permuted_configuration g c ω).2.scaled_pair_sum (x' e) = (split_permuted_configuration g c ω').2.scaled_pair_sum (x' e) := by
  rw [add_apply_of_pos he, CMFieldProperties_1.scaled_pair_sum_specialization_eq subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (scaled_pair_eq_smul_iff _ _ _ _).symm (scaled_pair_eq_smul_iff _ _ _ _).symm

def exists_kernel_vector_or_bounded_multiplier (E : Finset ℝ) (j : ℕ) (e : E) : double_block_equiv := !₂[e * det_scaled_evaluations_eq_smul j, 0]

structure AuxiliarySizeBounds (I I' : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (x x' : configuration_space indexed_three_by_three_matrix) : Prop where
  on : configuration_constraint I x
  finset_condition_4 : configuration_constraint I' x'
  sub : exists_uniform_witnesses x ⊆ E
  sub' : exists_uniform_witnesses x' ⊆ E
  sub_add : exists_uniform_witnesses (x.add x') ⊆ E

private theorem configuration_transfer_compatible (hx : x.EventualResidueModel) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    SquareCornerBounds (R * det_scaled_evaluations_eq_smul j) (configuration_transfer I j x E) (configuration_valuation_transfer I j x) :=
  exists_compatible_configuration_transfer hx (configuration_level_of_eventual hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (coordinate_weight_pos_1 j).le

private theorem configuration_transfer_bound_2 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (configuration_transfer I j x E).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j :=
  configuration_cover_le hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem configuration_transfer_bound_1 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((configuration_transfer I j x E).mul (configuration_transfer I' j x' E)).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j :=
  (Moc_101.combined_cover_eq_max _ _).trans_le (max_le (configuration_transfer_bound_2 hR hE) (configuration_transfer_bound_2 hR hE))

private theorem inverse_split_injection_bound (h : AuxiliarySizeBounds I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties_1 I j × CMFieldProperties_1 I' j) × Fin n → CMFieldProperties_1 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, split_permuted_configuration g (φ β).2 (φ β).1 = β.1)
    (hδ : |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤ δ) (c : ℝ) :
    local_transfer_comparison φ (Fin m) (exists_kernel_vector_or_bounded_multiplier E j) δ (R * det_scaled_evaluations_eq_smul j) (((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')).up c)
      ((configuration_valuation_transfer (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((configuration_transfer_labelled h.sub).mul (configuration_transfer_labelled h.sub')).up le_rfl, ?_,
    (configuration_transfer_compatible (h.on.add h.finset_condition_4).1.1 hE).up c, configuration_transfer_bound_1 hR hE, configuration_transfer_bound_2 (x := x.add x') (I := I ∪ I') hR hE⟩
  refine weightless_point_mass_transfer_1 hφ (fun β => (φ β).2) _ (((configuration_weightless_point_mass _ _ _ _).mul (configuration_weightless_point_mass _ _ _ _)).up c)
    ((configuration_weightless_point_mass _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.scaled_pair_sum (x.add x' e) = (φ β').1.scaled_pair_sum (x.add x' e) →
        β.1.1.scaled_pair_sum (x e) = β'.1.1.scaled_pair_sum (x e) ∧ β.1.2.scaled_pair_sum (x' e) = β'.1.2.scaled_pair_sum (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (split_configuration_coordinate_eq h.on h.finset_condition_4 (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -configuration_statistic x I j + -configuration_statistic x' I' j + c ≤ -configuration_statistic (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem split_injection_bound (h : AuxiliarySizeBounds I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties_1 (I ∪ I') j × Fin m → (CMFieldProperties_1 I j × CMFieldProperties_1 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = split_permuted_configuration g β.2 β.1)
    (hδ : |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤ δ) (c : ℝ) :
    local_transfer_comparison φ (Fin m) (exists_kernel_vector_or_bounded_multiplier E j) δ (R * det_scaled_evaluations_eq_smul j) ((configuration_valuation_transfer (I ∪ I') j (x.add x')).up c)
      (((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')).up c) := by
  refine ⟨_, _, (configuration_transfer_labelled h.sub_add).up le_rfl, ?_,
    ((configuration_transfer_compatible h.on.1.1 hE).mul (configuration_transfer_compatible h.finset_condition_4.1.1 hE)).up c, configuration_transfer_bound_2 (x := x.add x') (I := I ∪ I') hR hE,
    configuration_transfer_bound_1 hR hE⟩
  refine weightless_point_mass_transfer_1 hφ (fun β => β.2) _ ((configuration_weightless_point_mass _ _ _ _).up c)
    (((configuration_weightless_point_mass _ _ _ _).mul (configuration_weightless_point_mass _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (split_configuration_coordinate_eq (g := g) h.on h.finset_condition_4 (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -configuration_statistic (x.add x') (I ∪ I') j + c ≤ -configuration_statistic x I j + -configuration_statistic x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem exists_uniform_auxiliary_bounds (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)
    (hz : ∀ i, configuration_constraint I (z i).1 ∧ configuration_constraint I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AuxiliarySizeBounds I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |configuration_statistic ((z i).1.add (z i).2) (I ∪ I') j -
        (configuration_statistic (z i).1 I j + configuration_statistic (z i).2 I' j)| ≤ C * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  choose C hC using fun i => filtration_of_disjoint_union hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => exists_uniform_witnesses (z i).1 ∪ exists_uniform_witnesses (z i).2 ∪ exists_uniform_witnesses ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => exists_uniform_witnesses (z i).1 ∪ exists_uniform_witnesses (z i).2 ∪ exists_uniform_witnesses ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact pos_of_mem_uniform_witnesses hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := coordinate_weight_pos_1 j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_abs_sub_neg_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_mul_of_le_pow {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem exponential_growth_estimate_1 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (det_scaled_evaluations_eq_smul j * (j + 1))) +
      2 * Real.pi * (R * det_scaled_evaluations_eq_smul j) * (C' * (j + 1)) + 14 * (R * det_scaled_evaluations_eq_smul j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_linear_coeff_mul_zero.const_mul (2 * C))).add
    (tendsto_linear_coeff_mul_zero.const_mul (2 * Real.pi * R * C'))).add (tendsto_linear_coefficient_zero.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem disjoint_configuration_matrix_bound (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b k).c.2) (ha : ∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (configuration_valuation_transfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (homogeneous_zero_of_linear_tests 1 (fun k => ((configuration_valuation_transfer I j (b k).c.1).mul (configuration_valuation_transfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((configuration_valuation_transfer I j (a i).c.1).mul (configuration_valuation_transfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, h_loc_15316⟩ := exists_uniform_auxiliary_bounds hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := exists_bounded_permutation_pairs (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have mat_110 : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using mat_110.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (mat_110.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), exponential_growth_estimate_1 hη f₁ C R C' L,
    exponential_growth_estimate_1 hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := CMFieldProperties_1.nonempty_blowup_comparison hj'
  have := CMFieldProperties_1.nonempty_blowup_comparison ((card_le_card subset_union_left).trans hj')
  have := CMFieldProperties_1.nonempty_blowup_comparison ((card_le_card subset_union_right).trans hj')
  let S : CMFieldProperties_1 I j × CMFieldProperties_1 I' j → Finset (Fin n) := fun y => {c | ∃ ω, split_permuted_configuration g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, split_permuted_configuration g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : CMFieldProperties_1 I j × CMFieldProperties_1 I' j := Classical.arbitrary _
  have mul_vec_mem_kernel : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have form_nonneg_of_mem : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 mul_vec_mem_kernel
  have := Fin.pos_iff_nonempty.1 form_nonneg_of_mem
  have h_loc_17074 : 0 ≤ R * det_scaled_evaluations_eq_smul j := mul_nonneg hR (coordinate_weight_pos_1 j).le
  have hq : ∀ e, ‖exists_kernel_vector_or_bounded_multiplier E j e‖ ≤ R * det_scaled_evaluations_eq_smul j := fun e => (norm_pair_zero _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (coordinate_weight_pos_1 j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (coordinate_weight_pos_1 j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_mul_of_le_pow form_nonneg_of_mem hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_label_of_upper_bound (split_permuted_configuration g) split_configuration_injective S hS fun y => (hcov' y).2
    refine (block_transfer_uniform_bound F hφ h_loc_17074 hq
      (fun k => split_injection_bound (h_loc_15316 (.inl k)).1 hR hE hφ hg ((h_loc_15316 (.inl k)).2 j hj') _)
      (fun i => split_injection_bound (h_loc_15316 (.inr i)).1 hR hE hφ hg ((h_loc_15316 (.inr i)).2 j hj') _) m
      (log_abs_sub_neg_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (FiniteVariableFamily.ex_nonneg _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_lift_of_lower_bound (split_permuted_configuration g) S hS fun y => (hcov' y).1
    refine (block_transfer_uniform_bound F hφ h_loc_17074 hq
      (fun k => inverse_split_injection_bound (h_loc_15316 (.inl k)).1 hR hE hφ hg ((h_loc_15316 (.inl k)).2 j hj') _)
      (fun i => inverse_split_injection_bound (h_loc_15316 (.inr i)).1 hR hE hφ hg ((h_loc_15316 (.inr i)).2 j hj') _) m
      (log_abs_sub_neg_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (FiniteVariableFamily.ex_nonneg _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end Ari_102.FiniteConfigurations.PeriodMatrix
