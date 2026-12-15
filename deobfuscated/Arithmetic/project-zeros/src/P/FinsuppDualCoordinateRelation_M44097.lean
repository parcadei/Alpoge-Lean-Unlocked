module
public import P.CombineCoordinateFamilies_M58192
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem residue_specialization_apply (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold BlowupSequenceOpenCover.exists_residue_specialization basis_coordinates_mod
  change ((((E.w.is_transcendence_basis_sum_elim 1).repr (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold com_125.Field.exists_uniform_adjoint_residual_bound
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem le_ceil_pow_sub_twice (E : BlowupSequenceOpenCover L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_6179 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.log_terms_le_fractional_powers.1.2.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_1780 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) h_le_6179
  have h_loc_11658 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_le_4605 : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) h_loc_11658
    linarith
  have height_linear_forms_le : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.prime_pow_le
  have exh_100 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos h_lt_117 _) height_linear_forms_le
    rw [Real.log_pow, Real.log_mul h_lt_117.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.parameter_eq_2 hsq
  have h_mem_539 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have h_loc_16041 : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h_loc_16041) (sub_nonneg.2 h_le_4605)]
  have h_loc_23581 : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have h_le_6563 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have h_loc_10212 : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem card_div_square_le (κ : ℕ) (E : BlowupSequenceOpenCover L) (h : E.AffineRelationSystem (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have h_mem_1684 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_6179 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.log_terms_le_fractional_powers.1.2.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_mem_2083 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_6179
  have h_le_1780 : 1 ≤ E.sc.lo := by nlinarith
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    unfold BlowupSequenceOpenCover.Υ
    push_cast
    exact this
  have h_le_8080 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have exc_100 : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have h_le_6670 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.five_le_of_matrix_bound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_le_1571 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have h_loc_24018 : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have h_ne_zero_1056 : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_mem_1684 (le_trans h_mem_2083 h_le_8080) (by nlinarith) (by linarith [inv_pos.2 h_ne_zero_1056])
    rwa [← mul_assoc, inv_mul_cancel₀ h_ne_zero_1056.ne', one_mul] at this
  have h_lt_473 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h_lt_473 (by positivity)]
  have h_loc_18699 : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [h_loc_18699]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) h_le_1571.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem padic_condition_pi {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, padic_coefficient_condition (f i)) :
    padic_coefficient_condition (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def residue_scalar_action (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem replace_remainder_lt {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem padic_condition_residue_prod (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    padic_coefficient_condition (fun p : ZMod q × (ZMod m × ZMod M) => (residue_scalar_action m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (residue_scalar_action m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := replace_remainder_lt hy ha
            have com_102 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [residue_scalar_action, com_102, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [residue_scalar_action, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have wed_100 : v.val < m := ZMod.val_lt v
          have hlt := replace_remainder_lt hx wed_100
          have com_102 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have height_ratio_le : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt wed_100, add_zero]
          have orbit_height : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt wed_100]
          simp only [residue_scalar_action, hx, ite_true] at hR
          simp only [hx, ite_true, com_102, hlt, dite_true, height_ratio_le]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (replace_remainder_lt hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, orbit_height]
        · simp only [residue_scalar_action, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := replace_remainder_lt hy ha
          have com_102 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have height_ratio_le : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, com_102, hlt, ite_true, height_ratio_le]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem exists_uniform_coordinate_extension {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)) (hX : siegel_uniformization_1 fun o i => X i o) :
    ∃ weighted_pair_height : ι → characteristic_locus → mem_of_coordinate_extension D N, siegel_uniformization_1 (fun o i => weighted_pair_height i o) ∧
      ∀ i, thi_100 (fun o => ∃ j, (((weighted_pair_height i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ι → D → ZMod m × ZMod M) hX.1
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o i => X i o) V) := uniform_pair_iff.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, mem_of_coordinate_extension D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have dedekind_valuation : siegel_uniformization_1 (fun o => e (exi_114 (fun o i => X i o) V o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 e
  have double_le_scaled_pow := dedekind_valuation.comp (padic_condition_pi (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (residue_scalar_action m (q i) p.1 p.2.1, p.2.2))
    (fun i => padic_condition_residue_prod m (q i) M))
  let aeval_tower_eq_eval_map : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have h_loc_369 := FiniteMeasureModels.siegel_uniformization_comp_equiv double_le_scaled_pow aeval_tower_eq_eval_map
  obtain ⟨hR, h_loc_5310⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (D := ι × D) (k := m) (M := M)
    (fun o k => residue_scalar_action m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) h_loc_369
  refine ⟨fun i o j => (((residue_scalar_action m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), FiniteMeasureModels.siegel_uniformization_comp_equiv hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have h_mem_1918 : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : thi_100 (fun o => ∃ j, (((((residue_scalar_action m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      thi_100 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [h_loc_5310 o (i, j)]
    simp only [residue_scalar_action, hlt, ite_true]
  have hunion : thi_100 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, thi_100 (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold Ari_102.PrimeLocalAnalysis.thi_100
    have h_loc_4613 : {ω : characteristic_locus | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : characteristic_locus | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [h_loc_4613]
    exact measureReal_iUnion_fintype_le _
  have h_loc_15161 : siegel_uniformization_1 (X i) := (joint_iff_marginals_and_independence.1 hX).1 i
  have bounded_field_representation_one : ∀ j : D, thi_100 (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have h_loc_10274 := h_loc_15161.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : thi_100 (fun o => m * (q i / m) ≤ (X i o j).val) =
        complex_function_condition_2.thi_100 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      FiniteMeasureModels.uniform_event_pullback_eq h_loc_10274 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold complex_function_condition_2.thi_100
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => bounded_field_representation_one j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem finsupp_dual_coordinate_relation : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.coordinate_extension_condition X →
      E.coordinate_extension_condition W →
      ∃ (weighted_pair_height : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (witt_root_index E 2)) (D : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (witt_root_index E 3))
        (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
        E.coordinate_extension_condition weighted_pair_height ∧ (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (weighted_pair_height i) ω ≠ E.exists_residue_specialization r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.coordinate_extension_condition D ∧ siegel_uniformization_1 (fun ω => ((fun i => weighted_pair_height i ω), (fun i => D i ω))) ∧
        siegel_uniformization_1 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        siegel_uniformization_1 (fun ω => ((fun i => weighted_pair_height i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        Ari_102.PrimeLocalAnalysis.Indep (fun ω => ((fun i => weighted_pair_height i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have h_le_7967 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ witt_root_index E 2 := pow_dvd_pow _ (le_ceil_pow_sub_twice E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_loc_7122 : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨weighted_pair_height, h_loc_10002, h_le_4758⟩ := exists_uniform_coordinate_extension (E.P ^ r) (witt_root_index E 2) hdvd q X hX
  obtain ⟨sublattice_degree_inequalities, hI1⟩ := h_loc_10002.1
  obtain ⟨two_mul_I_ne_zero, hI2⟩ := hW.1
  have h_loc_7251 : DependsOn (fun ω => ((fun i => weighted_pair_height i ω), (fun i => W i ω))) ((sublattice_degree_inequalities ∪ two_mul_I_ne_zero : Finset prime_measure_index) : Set prime_measure_index) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have h_mem_1673 : DependsOn (fun ω i => weighted_pair_height i ω) ((sublattice_degree_inequalities ∪ two_mul_I_ne_zero : Finset prime_measure_index) : Set prime_measure_index) :=
    fun x y h => congrArg Prod.fst (h_loc_7251 h)
  obtain ⟨mul_eq_zero_1, J, hIJ, h_loc_20087, h_arg_12589⟩ :=
    Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation ((ι → mem_of_coordinate_extension E.w.D (witt_root_index E 3)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) (sublattice_degree_inequalities ∪ two_mul_I_ne_zero)
  have h_loc_3440 : DependsOn mul_eq_zero_1 (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_arg_12589
  have h_le_2598 : DependsOn (fun ω i => (mul_eq_zero_1 ω).1 i) (J : Set prime_measure_index) := fun x y h => congrArg Prod.fst (h_loc_3440 h)
  have h_loc_888 : siegel_uniformization_1 (exi_114 (fun ω i => (mul_eq_zero_1 ω).1 i) (fun ω i => (mul_eq_zero_1 ω).2 i)) := h_loc_20087
  have h_loc_14607 : siegel_uniformization_1 (fun ω i => (mul_eq_zero_1 ω).1 i) := (uniform_pair_iff.1 h_loc_888).1
  refine ⟨weighted_pair_height, fun i ω => (mul_eq_zero_1 ω).1 i, fun i ω => (mul_eq_zero_1 ω).2 i, h_loc_10002, fun i => ?_, h_loc_14607,
    uniform_pair_iff.2 ⟨h_loc_10002, h_loc_14607, indep_of_disjoint_supports h_mem_1673 h_le_2598 hIJ⟩, h_loc_888,
    uniform_pair_iff.2 ⟨h_loc_10002, h_loc_888, indep_of_disjoint_supports h_mem_1673 h_loc_3440 hIJ⟩, indep_of_disjoint_supports h_loc_7251 h_le_2598 hIJ⟩
  have hsub : thi_100 (fun ω => E.exists_residue_specialization r (weighted_pair_height i) ω ≠ E.exists_residue_specialization r (X i) ω) ≤
      thi_100 (fun o => ∃ j, (((weighted_pair_height i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [residue_specialization_apply, residue_specialization_apply]; exact hn j)
  have h_mem_1918 : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have h_mem_1226 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have h_lt_473 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_loc_7122
  have height_ratio_le : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ h_mem_1226 h_lt_473]
    push_cast
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_mem_1918 has_matrix_derivative_at_ratio]
  calc _ ≤ _ := hsub
    _ ≤ _ := h_le_4758 i
    _ ≤ _ := height_ratio_le
    _ ≤ _ := card_div_square_le κ E hE

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
