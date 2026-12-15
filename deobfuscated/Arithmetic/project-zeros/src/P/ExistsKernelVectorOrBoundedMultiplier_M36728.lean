module

public import P.ExistsAdditiveLpIsometry_M03889
public import P.SquareCornerBounds_M16123

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def split_permuted_configuration (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : CMFieldProperties_1 (I ∪ I') j) : CMFieldProperties_1 I j × CMFieldProperties_1 I' j :=
  ((g c).1 • ω.exists_residue_specialization subset_union_left, (g c).2 • ω.exists_residue_specialization subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_configuration_injective (c : Fin m) :
    Function.Injective (split_permuted_configuration g c : CMFieldProperties_1 (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [split_permuted_configuration, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact CMFieldProperties_1.split_injective subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem scaled_pair_eq_smul_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : RelationTerm indexed_three_by_three_matrix) (ω ω' : CMFieldProperties_1 I j) :
    (σ • ω).scaled_pair_sum Y = (σ • ω').scaled_pair_sum Y ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y := by
  rw [CMFieldProperties_1.scaled_pair_sum_smul, CMFieldProperties_1.scaled_pair_sum_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem split_configuration_coordinate_eq (hx : configuration_constraint I x) (hx' : configuration_constraint I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : CMFieldProperties_1 (I ∪ I') j) : ω.scaled_pair_sum (x.add x' e) = ω'.scaled_pair_sum (x.add x' e) ↔
      (split_permuted_configuration g c ω).1.scaled_pair_sum (x e) = (split_permuted_configuration g c ω').1.scaled_pair_sum (x e) ∧
      (split_permuted_configuration g c ω).2.scaled_pair_sum (x' e) = (split_permuted_configuration g c ω').2.scaled_pair_sum (x' e) := by
  rw [add_apply_of_pos he,
    CMFieldProperties_1.scaled_pair_sum_specialization_eq subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [split_permuted_configuration, scaled_pair_eq_smul_iff]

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

private theorem configuration_transfer_bound_2 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (configuration_transfer I j x E).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j :=
  configuration_cover_le hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem configuration_transfer_bound_1 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((configuration_transfer I j x E).mul (configuration_transfer I' j x' E)).inv_product_pos_and_le_inv_mul_pow ≤ R * det_scaled_evaluations_eq_smul j := by
  rw [Moc_101.combined_cover_eq_max]
  exact max_le (configuration_transfer_bound_2 hR hE) (configuration_transfer_bound_2 hR hE)

private theorem inverse_split_injection_bound (h : AuxiliarySizeBounds I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties_1 I j × CMFieldProperties_1 I' j) × Fin n → CMFieldProperties_1 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, split_permuted_configuration g (φ β).2 (φ β).1 = β.1)
    (hδ : |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤ δ) (c : ℝ) :
    local_transfer_comparison φ (Fin m) (exists_kernel_vector_or_bounded_multiplier E j) δ (R * det_scaled_evaluations_eq_smul j) (((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')).up c)
      ((configuration_valuation_transfer (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (Moc_101.labelled_configuration_relation.mul (configuration_transfer_labelled h.sub) (configuration_transfer_labelled h.sub')).up le_rfl,
    weightless_point_mass_transfer_1 hφ (fun β => (φ β).2) _ (((configuration_weightless_point_mass ..).mul (configuration_weightless_point_mass ..)).up c)
      ((configuration_weightless_point_mass ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (configuration_transfer_compatible ⟨_, (configuration_constraint.add h.on h.finset_condition_4).2⟩ hE).up c, configuration_transfer_bound_1 hR hE,
    configuration_transfer_bound_2 (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (split_configuration_coordinate_eq (g := g) h.on h.finset_condition_4 (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [Moc_101.up, Moc_101.mul, configuration_transfer]; linarith [(abs_le.1 hδ).2]

private theorem split_injection_bound (h : AuxiliarySizeBounds I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties_1 (I ∪ I') j × Fin m → (CMFieldProperties_1 I j × CMFieldProperties_1 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = split_permuted_configuration g β.2 β.1)
    (hδ : |configuration_statistic (x.add x') (I ∪ I') j - (configuration_statistic x I j + configuration_statistic x' I' j)| ≤ δ) (c : ℝ) :
    local_transfer_comparison φ (Fin m) (exists_kernel_vector_or_bounded_multiplier E j) δ (R * det_scaled_evaluations_eq_smul j) ((configuration_valuation_transfer (I ∪ I') j (x.add x')).up c)
      (((configuration_valuation_transfer I j x).mul (configuration_valuation_transfer I' j x')).up c) := by
  refine ⟨_, _, (configuration_transfer_labelled h.sub_add).up le_rfl,
    weightless_point_mass_transfer_1 hφ (fun β => β.2) _ ((configuration_weightless_point_mass ..).up c)
      (((configuration_weightless_point_mass ..).mul (configuration_weightless_point_mass ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((configuration_transfer_compatible ⟨_, h.on.2⟩ hE).mul (configuration_transfer_compatible ⟨_, h.finset_condition_4.2⟩ hE)).up c,
    configuration_transfer_bound_2 (I := I ∪ I') (x := x.add x') hR hE, configuration_transfer_bound_1 hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.scaled_pair_sum (x e) = (φ β').1.1.scaled_pair_sum (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.scaled_pair_sum (x' e) = (φ β').1.2.scaled_pair_sum (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (split_configuration_coordinate_eq (g := g) h.on h.finset_condition_4 (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [Moc_101.up, Moc_101.mul, configuration_transfer]; linarith [(abs_le.1 hδ).1]

private theorem exists_uniform_auxiliary_bounds (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix) (hz : ∀ i, configuration_constraint I (z i).1 ∧ configuration_constraint I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AuxiliarySizeBounds I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |configuration_statistic ((z i).1.add (z i).2) (I ∪ I') j - (configuration_statistic (z i).1 I j + configuration_statistic (z i).2 I' j)| ≤
          C * (det_scaled_evaluations_eq_smul j * (j + 1)) := by
  classical
  choose C hC using fun i => filtration_of_disjoint_union hd (hz i).1 (hz i).2
  let B i := exists_uniform_witnesses (z i).1 ∪ exists_uniform_witnesses (z i).2 ∪ exists_uniform_witnesses ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (coordinate_weight_pos_1 j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact pos_of_mem_uniform_witnesses he

private theorem log_abs_sub_neg_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_mul_of_le_pow {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem exponential_growth_estimate_1 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (det_scaled_evaluations_eq_smul j * (j + 1))) +
      2 * Real.pi * (R * det_scaled_evaluations_eq_smul j) * (C' * (j + 1)) + 14 * (R * det_scaled_evaluations_eq_smul j) * L) ≤ η := by
  have hw := tendsto_linear_coeff_mul_zero
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (det_scaled_evaluations_eq_smul j * (j + 1))) +
      2 * Real.pi * R * C' * (det_scaled_evaluations_eq_smul j * (j + 1)) + 14 * R * L * det_scaled_evaluations_eq_smul j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendsto_linear_coefficient_zero.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem disjoint_configuration_matrix_bound (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b k).c.2) (ha : ∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (configuration_valuation_transfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (homogeneous_zero_of_linear_tests 1 (fun k => ((configuration_valuation_transfer I j (b k).c.1).mul (configuration_valuation_transfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((configuration_valuation_transfer I j (a i).c.1).mul (configuration_valuation_transfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    exists_uniform_auxiliary_bounds hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := exists_bounded_permutation_pairs subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [exponential_growth_estimate_1 hη hhi C R C₂ L, exponential_growth_estimate_1 hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j h_loc_23651 hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, hle_130, hm, nonvanishing_on_closed_ball_of_frequently, hch, hS⟩ := hC₂ j hj
  have h_le_1637 : #(I ∪ I') ≤ j := by omega
  have := CMFieldProperties_1.nonempty_blowup_comparison ((card_le_card (subset_union_left (s₂ := I'))).trans h_le_1637)
  have := CMFieldProperties_1.nonempty_blowup_comparison ((card_le_card (subset_union_right (s₁ := I))).trans h_le_1637)
  have := CMFieldProperties_1.nonempty_blowup_comparison h_le_1637
  let S : CMFieldProperties_1 I j × CMFieldProperties_1 I' j → Finset (Fin m') := fun y => {c | ∃ ω, split_permuted_configuration g c ω = y}
  have h_loc_22687 : ∀ y c, c ∈ S y ↔ ∃ ω, split_permuted_configuration g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (CMFieldProperties_1 I j × CMFieldProperties_1 I' j) := inferInstance
  have hm0 : 0 < m' := hle_130.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * det_scaled_evaluations_eq_smul j := mul_nonneg hR (coordinate_weight_pos_1 j).le
  have hq : ∀ p, ‖exists_kernel_vector_or_bounded_multiplier E j p‖ ≤ R * det_scaled_evaluations_eq_smul j := fun p => by
    rw [exists_kernel_vector_or_bounded_multiplier, norm_pair_zero, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (coordinate_weight_pos_1 j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (coordinate_weight_pos_1 j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_le_mul_of_le_pow hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_label_of_upper_bound (split_permuted_configuration g) split_configuration_injective S h_loc_22687 fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, hle_130.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (block_transfer_uniform_bound F hφ hR' hq
      (fun k => split_injection_bound (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_le_1637) (-(b k).h))
      (fun i => split_injection_bound (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_le_1637) (a i).h) m
      (log_abs_sub_neg_le (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right h_loc_23651 (FiniteVariableFamily.ex_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_lift_of_lower_bound (split_permuted_configuration g) S h_loc_22687 fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, hle_130⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (block_transfer_uniform_bound F hφ hR' hq
      (fun k => inverse_split_injection_bound (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_le_1637) (-(b k).h))
      (fun i => inverse_split_injection_bound (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_le_1637) (a i).h) m
      (log_abs_sub_neg_le (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (FiniteVariableFamily.ex_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at nonvanishing_on_closed_ball_of_frequently ⊢; linarith

end Ari_102.FiniteConfigurations.PeriodMatrix
