module
public import P.PrimeFamilyEstimate_M49943
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def residue_fiber_map (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def assemble_residue (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem residue_add_mul_lt_block_end (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem assemble_residue_val (c : ZMod m × Fin (q / m)) : (assemble_residue c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold assemble_residue
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((residue_add_mul_lt_block_end c).trans_le (Nat.div_mul_le_self q m))]

private theorem residue_digits_iff_eq_assemble {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = assemble_residue c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [assemble_residue_val, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have wed_100 := assemble_residue_val (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [wed_100, ZMod.val_natCast, e1]
    · simp only [wed_100, e2]

omit [NeZero m] in
private theorem card_residue_class_lt_multiple : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_residue_tail_1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_residue_class_lt_multiple, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem root_fiber_cardinality (c : ZMod m × Fin (q / m)) : Fintype.card {p // residue_fiber_map p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if residue_fiber_map (x, u) = c then 1 else 0) =
      (if x = assemble_residue c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), residue_fiber_map (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [residue_fiber_map, h]
      simp only [hx, residue_digits_iff_eq_assemble h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have eva_108 : x ≠ assemble_residue c := by
        rintro rfl; exact h (by rw [assemble_residue_val]; exact residue_add_mul_lt_block_end c)
      have hx : ∀ u : ZMod m × Fin (q / m), residue_fiber_map (x, u) = u := fun u => by simp [residue_fiber_map, h]
      simp [hx, eva_108, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, card_residue_tail_1, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def residue_block_coordinates {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => residue_fiber_map (p.1 α, p.2 α)

private theorem residue_coordinates_padic {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    padic_coefficient_condition (residue_block_coordinates (q := q) (m := m)) := by
  intro c
  let e : {p // residue_block_coordinates (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // residue_fiber_map r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, root_fiber_cardinality, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem uniformization_of_indep_local {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → characteristic_locus → ZMod m) (Q : (α : σ) → characteristic_locus → Fin (q α / m)),
      siegel_uniformization_1 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨base_point_ideal, hIX⟩ := hX.1
  obtain ⟨h_arg_12089, h_loc_2342⟩ := int_109
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, blo_104, hU, h_le_1487⟩ := finsupp_dual_coordinate_relation ((α : σ) → ZMod m × Fin (q α / m)) (base_point_ideal ∪ h_arg_12089)
  have pairwise_disjoint_1 := FiniteMeasureModels.depends_on_of_finite_support h_le_1487
  have h_le_5808 : Indep (fun o α => X α o) U :=
    indep_of_disjoint_supports hIX pairwise_disjoint_1 (Finset.disjoint_of_subset_left Finset.subset_union_left blo_104)
  have h_loc_22063 : Indep U (exi_114 (fun o α => X α o) Z) :=
    indep_of_disjoint_supports pairwise_disjoint_1 (FiniteMeasureModels.depends_on_pair_union hIX h_loc_2342) blo_104.symm
  have h_loc_16432 : Indep (exi_114 U (fun o α => X α o)) Z := (Indep.indep_pair_reassoc h_loc_22063 hXZ).1
  have hF : siegel_uniformization_1 (residue_block_coordinates ∘ exi_114 (fun o α => X α o) U) := (uniform_pair_iff.2 ⟨hX, hU, h_le_5808⟩).comp residue_coordinates_padic
  refine ⟨fun α o => (residue_block_coordinates ((fun α => X α o), U o) α).1, fun α o => (residue_block_coordinates ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine h_loc_16432.mono ?_ (FiniteMeasureModels.random_variable_relation_refl Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (fun o => (residue_block_coordinates ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((residue_block_coordinates ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : residue_block_coordinates ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [residue_block_coordinates, residue_fiber_map, hlt]
      simp only [exists_uniform_adjoint_residual_bound, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have h_loc_2332 : siegel_uniformization_1 (X α) := ((joint_iff_marginals_and_independence.1 hX).1 α)
    calc thi_100 (fun o => exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (fun o => (residue_block_coordinates ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((residue_block_coordinates ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ thi_100 (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [FiniteMeasureModels.uniform_event_pullback_eq h_loc_2332 (fun x => ¬ x.val < q α / m * m)]
        unfold complex_function_condition_2.thi_100
        rw [ZMod.card]
        congr 2
        convert card_residue_tail_1 (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem uniformization_of_encoding_bounds {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q) {X : (α : σ) → characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun o α => X α o) : SublatticeShiftAndTailConditions ω S n a fun α => exists_uniform_adjoint_residual_bound (X α) := by
  obtain ⟨hA, hcard, exh_100⟩ := hst
  obtain ⟨base_point_ideal, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.smooth_curve_pair_function (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [exists_uniform_adjoint_residual_bound, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, exh_100 P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have parabolic_lie_automorphism_iff_real : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_mem_1963 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, h_le_784, -, hpr⟩ := uniformization_of_indep_local hX (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) parabolic_lie_automorphism_iff_real
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : siegel_uniformization_1 (exi_114 (fun o α => E α o) (fun o α => Q α o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 e
  refine ⟨E, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound (X α)) o} ⊆
      {o | exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [derivation_residue_set]
    rw [heq]
    simp only [exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have tan_101 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_loc_15316 := (hq α).2 P hP
  calc thi_100 (fun o => E α o ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound (X α)) o)
      ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ local_component_lifting S := by
      rw [div_le_iff₀ tan_101, local_component_lifting, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_mem_1963 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end com_125
