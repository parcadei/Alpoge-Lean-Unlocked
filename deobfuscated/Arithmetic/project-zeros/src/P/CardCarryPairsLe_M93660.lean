module
public import P.SiegelScaleEstimate_M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.ModularMeasureBounds
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private def residue_fiber_map (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem residue_fiber_map_of_lt {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    residue_fiber_map Q m (a, z) = (a.val : ZMod m) := by
  simp [residue_fiber_map, h]

private theorem card_residue_tail (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem card_residue_class_lt_multiple (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have global_bound_of_local_estimates_1 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 global_bound_of_local_estimates_1
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem card_residue_fiber (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => residue_fiber_map Q m p = c).card = Q := by
  classical
  have global_bound_of_local_estimates_1 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have combine_arithmetic_bounds : ∀ a : ZMod Q, (∑ z : ZMod m, if residue_fiber_map Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [residue_fiber_map, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [residue_fiber_map, hb, hc, ZMod.card]
      · simp [residue_fiber_map, hb]
  simp_rw [combine_arithmetic_bounds]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, card_residue_tail,
    card_residue_class_lt_multiple Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem residue_fiber_coefficient_condition (Q m : ℕ) [NeZero Q] [NeZero m] : padic_coefficient_condition (residue_fiber_map Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_residue_fiber, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem padic_coefficient_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : padic_coefficient_condition f) (hg : padic_coefficient_condition g) : padic_coefficient_condition (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem padic_coefficient_pi {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, padic_coefficient_condition (f α)) :
    padic_coefficient_condition (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
private theorem residue_tail_measure_le {Q m : ℕ} [NeZero Q] [NeZero m] {V : characteristic_locus → ZMod Q} (hV : siegel_uniformization_1 V) :
    thi_100 (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have global_bound_of_local_estimates_1 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [uniform_event_pullback_eq hV (fun x : ZMod Q => Q / m * m ≤ x.val), complex_function_condition_2.thi_100, ZMod.card]
  have hc := card_residue_tail Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
private theorem residue_disagreement_le_div {Q m : ℕ} [NeZero Q] [NeZero m] {V : characteristic_locus → ZMod Q} (hV : siegel_uniformization_1 V) (Z : characteristic_locus → ZMod m) :
    thi_100 (fun o => residue_fiber_map Q m (V o, Z o) ≠ derivation_residue_set m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | residue_fiber_map Q m (V o, Z o) ≠ derivation_residue_set m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [residue_fiber_map_of_lt _ hb]
    simp [derivation_residue_set]
  calc thi_100 (fun o => residue_fiber_map Q m (V o, Z o) ≠ derivation_residue_set m (fun o' => ((V o').val : ℤ)) o)
      = IntegralFieldRealization.real {o | residue_fiber_map Q m (V o, Z o) ≠ derivation_residue_set m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ IntegralFieldRealization.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := residue_tail_measure_le hV

private theorem card_carry_pairs_le (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem sum_zmod_val_le (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have h_loc_2541 : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← h_loc_2541, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
private theorem residue_carry_probability_le {Q q : ℕ} [NeZero Q] [NeZero q] {V : characteristic_locus → ZMod Q × ZMod q} (hV : siegel_uniformization_1 V) :
    thi_100 (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_carry_pairs_le Q x.val)
      _ ≤ q * q := sum_zmod_val_le q
  rw [uniform_event_pullback_eq hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), complex_function_condition_2.thi_100, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem zmod_val_add_of_lt {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem exists_uniform_residue_extension (m : ℕ) [NeZero m] {A : characteristic_locus → ∀ α, ZMod (Q α)} {X : characteristic_locus → ∀ α, ZMod (q α)}
    (h : siegel_uniformization_1 fun o => (A o, X o)) :
    siegel_uniformization_1 (fun o => combine_residue_families_1 (A o) (X o)) ∧ ∃ matrix_bound_le_polynomial_bound uni_109 : characteristic_locus → σ → ZMod m, siegel_uniformization_1 (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o)) ∧
      (∀ α, thi_100 (fun o => matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, thi_100 (fun o => uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, thi_100 (fun o => matrix_bound_le_polynomial_bound o α + uni_109 o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, h_le_5470⟩ := uniform_pair_iff.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (combine_residue_families_1 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl }
    have h2 : siegel_uniformization_1 (exi_114 (fun o => combine_residue_families_1 (A o) (X o)) X) := FiniteMeasureModels.siegel_uniformization_comp_equiv h e
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h2
  · obtain ⟨Z, int_109, h_arg_6959⟩ := exists_independent_subset_rank_bound ((σ → ZMod m) × (σ → ZMod m)) h.1
    let matrix_bound_le_polynomial_bound : characteristic_locus → σ → ZMod m := fun o α => residue_fiber_map (Q α) m (A o α, (Z o).1 α)
    let uni_109 : characteristic_locus → σ → ZMod m := fun o α => residue_fiber_map (q α) m (X o α, (Z o).2 α)
    have hW : siegel_uniformization_1 (exi_114 (fun o => (A o, X o)) Z) := uniform_pair_iff.2 ⟨h, int_109, h_arg_6959.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := FiniteMeasureModels.siegel_uniformization_comp_equiv hW e
    have hB : padic_coefficient_condition (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => residue_fiber_map (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => residue_fiber_map (q α) m (x α))) :=
      padic_coefficient_prod_map (padic_coefficient_pi fun α => residue_fiber_coefficient_condition (Q α) m)
        (padic_coefficient_pi fun α => residue_fiber_coefficient_condition (q α) m)
    have hE : siegel_uniformization_1 (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o)) := hV.comp hB
    have h_le_2083 : ∀ α, siegel_uniformization_1 fun o => A o α := ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).1
    have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := ((joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX).1
    have h_loc_3274 : ∀ α, thi_100 (fun o => matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => residue_disagreement_le_div (V := fun o => A o α) (h_le_2083 α) (fun o => (Z o).1 α)
    have h_loc_16937 : ∀ α, thi_100 (fun o => uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => residue_disagreement_le_div (V := fun o => X o α) (h_loc_2770 α) (fun o => (Z o).2 α)
    refine ⟨matrix_bound_le_polynomial_bound, uni_109, hE, h_loc_3274, h_loc_16937, fun α => ?_⟩
    have h_loc_10636 : Indep (fun o => A o α) (fun o => X o α) :=
      h_le_5470.mono (FiniteMeasureModels.observable_relation_comp_1 A fun a => a α) (FiniteMeasureModels.observable_relation_comp_1 X fun x => x α)
    have hP : siegel_uniformization_1 (exi_114 (fun o => A o α) (fun o => X o α)) := uniform_pair_iff.2 ⟨h_le_2083 α, h_loc_2770 α, h_loc_10636⟩
    have hsub : {o | matrix_bound_le_polynomial_bound o α + uni_109 o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [derivation_residue_set, combine_residue_families_1]
      rw [zmod_val_add_of_lt _ _ h3]
      push_cast
      rfl
    calc thi_100 (fun o => matrix_bound_le_polynomial_bound o α + uni_109 o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o)
        = IntegralFieldRealization.real {o | matrix_bound_le_polynomial_bound o α + uni_109 o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ IntegralFieldRealization.real (({o | matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ IntegralFieldRealization.real ({o | matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o}) +
          IntegralFieldRealization.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ IntegralFieldRealization.real {o | matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o} +
          IntegralFieldRealization.real {o | uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o} +
          IntegralFieldRealization.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (h_loc_3274 α) (h_loc_16937 α)) (residue_carry_probability_le hP)

end ExtendedRiemannHypothesis_1.Full_1.ModularMeasureBounds
