module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open MeasureTheory
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FiberUnionBounds
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field

theorem measure_finset_union_le {κ : Type} (s : Finset κ) (A : κ → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, thi_100 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (ResidueSums.measure_eq_zero_of_forall_not_1 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ResidueSums.measure_le_add_of_cover (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def residue_shift_3 (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem sum_residue_indicator (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem coefficient_condition_residue_pair (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    padic_coefficient_condition (fun z : ZMod q × ZMod k => residue_shift_3 k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if residue_shift_3 (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold residue_shift_3
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← sum_residue_indicator m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem padic_coefficient_pi {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, padic_coefficient_condition (f s)) :
    padic_coefficient_condition (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem card_split_fiber_le (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem uniform_reduced_coordinates {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)) (hk : ∀ i, k ≤ q i)
    (hX : siegel_uniformization_1 (fun o i => X i o)) :
    ∃ Ê : ι → characteristic_locus → mem_of_coordinate_extension D k, siegel_uniformization_1 (fun o i => Ê i o) ∧
      ∀ i, thi_100 (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, h_le_6484⟩ := exists_independent_subset_rank_bound (ι → D → ZMod k) (Z := fun o i => X i o) hX.1
  have hP : siegel_uniformization_1 (exi_114 (fun o i => X i o) F) := uniform_pair_iff.2 ⟨hX, hF, h_le_6484.symm⟩
  let e : (∀ i, mem_of_coordinate_extension D (q i)) × (ι → D → ZMod k) ≃ ∀ p : ι × D, ZMod (q p.1) × ZMod k :=
    { toFun := fun z p => (z.1 p.1 p.2, z.2 p.1 p.2)
      invFun := fun y => (fun i j => (y (i, j)).1, fun i j => (y (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv hP e
  have h2 := siegel_uniformization_1.comp h1 (padic_coefficient_pi (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => residue_shift_3 k (q p.1) z.1 z.2)
    fun (p : ι × D) => coefficient_condition_residue_pair k (q p.1) (hk p.1))
  have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2 (Equiv.curry ι D (ZMod k))
  refine ⟨fun i o j => residue_shift_3 k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => residue_shift_3 k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [residue_shift_3, hn j (Finset.mem_univ j)])
  refine (ResidueSums.event_functional_mono hsub).trans ((measure_finset_union_le _ _).trans ?_)
  have hq : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hj : ∀ j, thi_100 (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, mem_of_coordinate_extension D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => mem_of_coordinate_extension D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : siegel_uniformization_1 (fun o => X i o j) := siegel_uniformization_1.comp hX (prime_condition_of_surjective g hg)
    rw [FiniteMeasureModels.uniform_event_pullback_eq hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold complex_function_condition_2.thi_100
    rw [ZMod.card]
    gcongr
    have := card_split_fiber_le k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), thi_100 (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FiberUnionBounds

end
