module

public import P.ExistsResidueSpecialization_M80458
public import P.MixedRadixLt_M24918
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_3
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

theorem coefficient_condition_prod_id {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : padic_coefficient_condition f) :
    padic_coefficient_condition (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem coordinate_family_lower_bound {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i))
    (V : characteristic_locus → Γ) (hk : ∀ i, k ≤ q i) (hX : siegel_uniformization_1 (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → characteristic_locus → mem_of_coordinate_extension D k, siegel_uniformization_1 (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, thi_100 (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, h_le_6484⟩ := exists_independent_subset_rank_bound (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : siegel_uniformization_1 (exi_114 (fun o => ((fun i => X i o), V o)) F) := uniform_pair_iff.2 ⟨hX, hF, h_le_6484.symm⟩
  let e : ((∀ i, mem_of_coordinate_extension D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv hP e
  have h2 := siegel_uniformization_1.comp h1 (coefficient_condition_prod_id (C := Γ)
    (padic_coefficient_pi (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => residue_shift_3 k (q p.1) z.1 z.2)
      fun (p : ι × D) => coefficient_condition_residue_pair k (q p.1) (hk p.1)))
  have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => residue_shift_3 k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => residue_shift_3 k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [residue_shift_3, hn j (Finset.mem_univ j)])
  refine (ResidueSums.event_functional_mono hsub).trans ((measure_finset_union_le _ _).trans ?_)
  have h_loc_24386 : siegel_uniformization_1 (fun o i => X i o) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := V) hX
  have hj : ∀ j, thi_100 (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, mem_of_coordinate_extension D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => mem_of_coordinate_extension D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : siegel_uniformization_1 (fun o => X i o j) := siegel_uniformization_1.comp h_loc_24386 (prime_condition_of_surjective g hg)
    rw [FiniteMeasureModels.uniform_event_pullback_eq hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold complex_function_condition_2.thi_100
    rw [ZMod.card]
    gcongr
    have := card_split_fiber_le k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), thi_100 (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_3

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_specialization_eq_val_cast (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply]

theorem root_scale_le_time (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.number_field_measure_eq) (by norm_num)).trans hE.2.1

theorem card_mul_le_scale_product (E : BlowupSequenceOpenCover L) (hcR : 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hW := E.log_terms_le_fractional_powers.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_le_3419 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_2083 hcR).trans hW.2.2.2.1
  have h_le_1780 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_mem_2083) h_le_3419
  have h_loc_19922 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_le_8717 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_1780 (by norm_num)).trans h_loc_19922
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.five_le_of_matrix_bound) _
    exact_mod_cast (h1.le.trans h2)
  have h_loc_24193 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_loc_15369 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_loc_15369 (h_le_3419.trans h_le_8717) (by positivity) E.sc.tau_pos.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.hundred_le_thirtieth_power]) (by linarith)
  linarith

theorem witt_prime_power_ratio_le (E : BlowupSequenceOpenCover L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have h_le_6670 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound
  have h_le_7967 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have tan_101 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_le_7967 (by positivity)) hq'
  have h_le_4907 : 0 ≤ E.sc.τ := E.sc.tau_pos.le
  have h_loc_20298 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_le_6670 (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd h_le_7967.le
  have a2 := mul_le_mul_of_nonneg_left hq' h_le_4907
  rw [div_le_iff₀ tan_101]
  nlinarith [mul_nonneg (mul_nonneg h_le_4907 h_le_7967.le) (sub_nonneg.2 h_loc_20298)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_3

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem joint_coordinate_uniformization : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (V : characteristic_locus → Γ),
      siegel_uniformization_1 (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r), siegel_uniformization_1 (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, thi_100 (fun o => Ê i o ≠ E.exists_residue_specialization r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := LocalMeasure_3.card_mul_le_scale_product E hE.1 (LocalMeasure_3.root_scale_le_time E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, h_loc_23810, h_loc_8553⟩ := LocalMeasure_3.coordinate_family_lower_bound (E.P ^ r) q Y V hk hU
  refine ⟨Ê, h_loc_23810, fun i => ?_⟩
  have h1 : ∀ o, E.exists_residue_specialization r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (LocalMeasure_3.residue_specialization_eq_val_cast E r (Y i) o)
  simp only [h1]
  exact (h_loc_8553 i).trans (LocalMeasure_3.witt_prime_power_ratio_le E hd (hq i))

theorem exists_uniform_residue_lift : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q') (V : characteristic_locus → Γ),
      siegel_uniformization_1 (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r), siegel_uniformization_1 (fun o => (Ê o, V o)) ∧
        thi_100 (fun o => Ê o ≠ E.exists_residue_specialization r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := joint_coordinate_uniformization (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : mem_of_coordinate_extension E.w.D q' × Γ ≃ (Unit → mem_of_coordinate_extension E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, h_loc_23810, h_loc_8553⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (FiniteMeasureModels.siegel_uniformization_comp_equiv hU e) (fun _ => hq)
  let e' : (Unit → mem_of_coordinate_extension E.w.D (E.P ^ r)) × Γ ≃ mem_of_coordinate_extension E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_23810 e', h_loc_8553 ()⟩

theorem joint_residue_probability_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q₁),
      siegel_uniformization_1 (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives X Y) o ≠ E.w.conjugate_integer_family 1 X o + E.w.conjugate_integer_family 1 Y o) ≤ E.sc.τ / 32 ∧
        thi_100 (fun o => E.exists_residue_specialization r (E.add_residue_representatives X Y) o ≠ E.exists_residue_specialization r X o + E.exists_residue_specialization r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := LocalMeasure_3.card_mul_le_scale_product E hE.1 (LocalMeasure_3.root_scale_le_time E hE)
  have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := X) (E' := Y) hU
  have tangent_size_one_of_height_axioms : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have wed_100 : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.add_residue_representatives X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [BlowupSequenceOpenCover.add_residue_representatives]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : thi_100 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (LocalMeasure_3.measure_finset_union_le _ _).trans ?_
    have hj : ∀ j, thi_100 (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h_loc_10274 : siegel_uniformization_1 (fun o => X o j) := by
        have := siegel_uniformization_1.comp hX (prime_condition_of_surjective _ hs)
        convert this using 1
        funext o
        rfl
      have := com_125.ModularMeasure_12.uniform_upper_tail_le h_loc_10274 (q - q₁)
      rwa [Nat.sub_sub_self tangent_size_one_of_height_axioms] at this
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlo_172 : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), thi_100 (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ tan_101]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left hlo_172 E.sc.tau_pos.le
        nlinarith
  constructor
  · refine (com_125.ModularMeasure_12.event_weight_mono
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, wed_100 o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (com_125.ModularMeasure_12.event_weight_mono
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, LocalMeasure_3.residue_specialization_eq_val_cast, wed_100 o hn j, Nat.cast_add, Int.cast_add]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
