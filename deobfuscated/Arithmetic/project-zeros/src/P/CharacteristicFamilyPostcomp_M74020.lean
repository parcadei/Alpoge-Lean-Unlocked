module
public import P.SiegelScaleEstimate_M48164
public import P.CardCarryPairsLe_M93660

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.configuration_space
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.Full_1
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem residue_block_index_lt {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem val_mk_of_lt_cutoff {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((residue_block_index_lt _ _).trans_le (Nat.div_mul_le_self N m))
private theorem card_full_residue_blocks (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem residue_partition_coefficient_condition (N m : ℕ) [NeZero N] [NeZero m] : padic_coefficient_condition (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have wed_100 : v = c := by
            by_cases wed_100 : N / m * m ≤ v.val
            · simpa [mk, wed_100] using hp
            · exfalso
              have h1 := val_mk_of_lt_cutoff (p := (e, t, v)) wed_100
              rw [hp] at h1
              have := residue_block_index_lt (N := N) e t
              simp only at h1
              omega
          subst wed_100
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have nonvanishing_on_closed_ball_of_frequently : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have height_ratio_le : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  nonvanishing_on_closed_ball_of_frequently
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro wed_100
          have := p.2
          simp only [mk, wed_100, ite_true] at this
          exact hc (this ▸ wed_100)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, height_ratio_le⟩, v.1), by
          have h1 := val_mk_of_lt_cutoff (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, height_ratio_le⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have wed_100 : ¬ N / m * m ≤ v.val := by
            intro wed_100
            simp only [mk, wed_100, ite_true] at hp
            exact hc (hp ▸ wed_100)
          have h1 := val_mk_of_lt_cutoff (p := (e,      t, v)) wed_100
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have orbit_height : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have h_loc_17015 : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext h_loc_17015) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [orbit_height, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_full_residue_blocks]
    ring
private theorem uniform_remainder_measure_le {N m : ℕ} [NeZero N] [NeZero m] {V : characteristic_locus → ZMod N} (hV : siegel_uniformization_1 V) :
    thi_100 (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [uniform_event_pullback_eq hV (fun x : ZMod N => N / m * m ≤ x.val), complex_function_condition_2.thi_100, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := card_full_residue_blocks N m
      rw [Fintype.card_subtype] at h3
      exact h3
    rw [h2, Finset.card_univ, ZMod.card] at h1
    omega
  calc _ = ((N - N / m * m : ℕ) : ℝ) / N := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast hrm.le
private theorem card_carry_le (N : ℕ) [NeZero N] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => N - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective N (by omega)
    _ = x := Finset.card_range x
private theorem twice_sum_val_le_sq (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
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
private theorem uniform_pair_carry_le {Q q : ℕ} [NeZero Q] [NeZero q] {V : characteristic_locus → ZMod Q × ZMod q} (hV : siegel_uniformization_1 V) :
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_carry_le Q x.val)
      _ ≤ q * q := twice_sum_val_le_sq q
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
private theorem val_add_cast_of_lt {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem balanced_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : padic_coefficient_condition f) (hg : padic_coefficient_condition g) : padic_coefficient_condition (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem balanced_pi_map {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, padic_coefficient_condition (f α)) :
    padic_coefficient_condition (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem characteristic_family_postcomp {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    (f : ∀ α, Γ α → Δ α) : joint_observable_condition fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, h_linIndep_45⟩ := h.exists_reindex_disjoint_dependencies
  have h1 : joint_observable_condition fun α => prime_power_lift_condition_reindex g (fun o => f α (Z α o)) :=
    independent_of_disjoint_dependencies (fun α => depends_on_of_observable (h_linIndep_45 α) (observable_relation_comp_1 _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.smooth_curve_pair_function (h.1 α) (observable_relation_comp_1 _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.smooth_curve_pair_function (Loc.wei_100 h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, prime_power_lift_condition_reindex g (fun o => f α (Z α o)) ω = c α) =
      prime_power_lift_condition_reindex g (fun o => ∀ α, f α (Z α o) = c α) from rfl, frame_matrix_reindex_eq g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.smooth_curve_pair_function (hL α) fun o o' ho => by rw [ho]
  exact frame_matrix_reindex_eq g hA'
private theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho
private theorem mk_cast_mod_eq {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [val_mk_of_lt_cutoff h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem exists_residue_digit_decomposition (m : ℕ) [NeZero m] (parabolic_lie_automorphism_iff_real : ∀ α, m ≤ q α) (h_loc_1783 : ∀ α, q α ≤ Q α) :
    ∃ (A : characteristic_locus → ∀ α, ZMod (Q α)) (X : characteristic_locus → ∀ α, ZMod (q α)) (matrix_bound_le_polynomial_bound uni_109 : characteristic_locus → σ → ZMod m)
      (T : characteristic_locus → ∀ α, Fin (q α / m)),
      siegel_uniformization_1 (fun o => (A o, X o)) ∧ siegel_uniformization_1 (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o)) ∧
      (∀ α, thi_100 (fun o => matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, thi_100 (fun o => uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, thi_100 (fun o => matrix_bound_le_polynomial_bound o α + uni_109 o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o)) T ∧ siegel_uniformization_1 (exi_114 uni_109 T) ∧
      joint_observable_condition (fun α => exi_114 (fun o => X o α) (exi_114 (fun o => uni_109 o α) (fun o => T o α))) ∧
      ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => uni_109 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((parabolic_lie_automorphism_iff_real α).trans (h_loc_1783 α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (parabolic_lie_automorphism_iff_real α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := exists_independent_subset_rank_bound
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨h_loc_21245, h_le_1248⟩ := (joint_iff_marginals_and_independence (E := fun α o => W o α)).1 hW
  have h_le_5470 : siegel_uniformization_1 (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (balanced_pi_map (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => balanced_prod_map (residue_partition_coefficient_condition _ _) (residue_partition_coefficient_condition _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact siegel_uniformization_comp_equiv h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : siegel_uniformization_1 (exi_114 (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    siegel_uniformization_fst_of_prod_1 (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (siegel_uniformization_comp_equiv hW e2)
  obtain ⟨h_loc_108, -, h_loc_10636⟩ := uniform_pair_iff.1 h2
  have h_loc_10148 : siegel_uniformization_1 (exi_114 (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let spe_100 : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact siegel_uniformization_fst_of_prod_1 (E' := fun o α => (W o α).1.1) (siegel_uniformization_comp_equiv h2 spe_100)
  have h_le_2823 : ∀ α, siegel_uniformization_1 fun o => (W o α).1.2.2 := fun α => by
    let finite_prime_condition_of_max_valuation_diff : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact siegel_uniformization_fst_of_prod_1 (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (siegel_uniformization_comp_equiv (h_loc_21245 α) finite_prime_condition_of_max_valuation_diff)
  have h_le_6203 : ∀ α, siegel_uniformization_1 fun o => (W o α).2.2.2 := fun α => by
    let finite_prime_condition_of_max_valuation_diff : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact siegel_uniformization_fst_of_prod_1 (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (siegel_uniformization_comp_equiv (h_loc_21245 α) finite_prime_condition_of_max_valuation_diff)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, h_le_5470, h_loc_108, ?_, ?_, ?_, h_loc_10636, h_loc_10148,
    characteristic_family_postcomp h_le_1248 (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (frame_matrix_mul_apply_mono_1 fun o ho => ?_).trans (uniform_remainder_measure_le (h_le_2823 α))
    by_contra hb
    exact ho (mk_cast_mod_eq hb).symm
  · intro α
    refine (frame_matrix_mul_apply_mono_1 fun o ho => ?_).trans (uniform_remainder_measure_le (h_le_6203 α))
    by_contra hb
    exact ho (mk_cast_mod_eq hb).symm
  · intro α
    set A : characteristic_locus → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with valuation_test_element
    set X : characteristic_locus → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with h_mem_1673
    set matrix_bound_le_polynomial_bound : characteristic_locus → σ → ZMod m := fun o α => (W o α).1.1 with h_arg_9311
    set uni_109 : characteristic_locus → σ → ZMod m := fun o α => (W o α).2.1 with h_arg_4512
    obtain ⟨hA, hX, h_arg_4933⟩ := uniform_pair_iff.1 h_le_5470
    have h_le_2083 : ∀ α, siegel_uniformization_1 fun o => A o α := ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).1
    have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := ((joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      h_arg_4933.mono (FiniteMeasureModels.observable_relation_comp_1 A fun a => a α) (FiniteMeasureModels.observable_relation_comp_1 X fun x => x α)
    have hP : siegel_uniformization_1 (exi_114 (fun o => A o α) (fun o => X o α)) := uniform_pair_iff.2 ⟨h_le_2083 α, h_loc_2770 α, hI⟩
    have h_loc_3274 : thi_100 (fun o => matrix_bound_le_polynomial_bound o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (frame_matrix_mul_apply_mono_1 fun o ho => ?_).trans (uniform_remainder_measure_le (h_le_2823 α))
      by_contra hb
      exact ho (mk_cast_mod_eq hb).symm
    have h_loc_16937 : thi_100 (fun o => uni_109 o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (frame_matrix_mul_apply_mono_1 fun o ho => ?_).trans (uniform_remainder_measure_le (h_le_6203 α))
      by_contra hb
      exact ho (mk_cast_mod_eq hb).symm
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
      rw [val_add_cast_of_lt _ _ h3]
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
        add_le_add (add_le_add h_loc_3274 h_loc_16937) (uniform_pair_carry_le hP)
  · intro α
    refine (frame_matrix_mul_apply_mono_1 fun o ho => ?_).trans (uniform_remainder_measure_le (h_le_6203 α))
    by_contra hb
    apply ho
    simp only [exists_uniform_adjoint_residual_bound]
    rw [val_mk_of_lt_cutoff hb]
    push_cast
    ring

end ExtendedRiemannHypothesis_1.configuration_space
