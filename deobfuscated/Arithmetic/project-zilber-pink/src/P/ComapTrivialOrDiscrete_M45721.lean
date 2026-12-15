module
public import P.BaseChangeCompatibility_M95510

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ArithmeticMass

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

def residue_fiber_map (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

def assemble_residue (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
theorem residue_add_mul_lt_block_end (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
theorem assemble_residue_val (c : ZMod m × Fin (q / m)) : (assemble_residue c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold assemble_residue
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((residue_add_mul_lt_block_end c).trans_le (Nat.div_mul_le_self q m))]

theorem residue_digits_iff_eq_assemble {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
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
theorem card_residue_class_lt_multiple : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
theorem card_residue_tail_1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_residue_class_lt_multiple, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

theorem root_fiber_cardinality (c : ZMod m × Fin (q / m)) : Fintype.card {p // residue_fiber_map p = c} = q := by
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

def residue_block_coordinates {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => residue_fiber_map (p.1 α, p.2 α)

theorem residue_coordinates_padic {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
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

theorem padic_coefficient_prod_map {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : padic_coefficient_condition f) : padic_coefficient_condition (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, h⟩ := p
        have h2 : y' = y := congrArg Prod.snd h
        subst h2
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem cast_nonunit_eq_zero {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    {x : ZMod (p ^ n)} (hx : ¬ IsUnit x) : ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = 0 := by
  have hpn : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hdvd : p ∣ x.val := by
    by_contra hnd
    apply hx
    have hc : x.val.Coprime (p ^ n) :=
      (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hn) _ _).2
        (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd))
    have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hc
    rwa [ZMod.natCast_zmod_val] at this
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

theorem exists_unit_basis_image {R : Type} [CommRing R] [Nontrivial R] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ R) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (φ : R →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (φ (b j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · by_contra h
    simp only [not_exists] at h
    have h1 : (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)).comp φ 1 = 0 := by
      rw [← b.sum_repr 1, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, RingHom.comp_apply, cast_nonunit_eq_zero hn.ne' (h j), _root_.smul_zero]
    rw [map_one] at h1
    exact one_ne_zero h1

def com_108 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} (r : D → ZMod m) (j : D)
    (y : {c // c ≠ j} → ZMod q) : ZMod m :=
  ∑ c : {c // c ≠ j}, ((y c).val : ZMod m) * r c.1

def lift_residue_coordinates_1 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) : D → ZMod q :=
  fun c => if h : c = j then assemble_residue ((p.1 - com_108 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) else p.2.2 ⟨c, h⟩

section padic_operator_condition
variable {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
  (u : (ZMod m)ˣ)

theorem zmod_inverse_coordinate (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    lift_residue_coordinates_1 r j u p j = assemble_residue ((p.1 - com_108 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) := by
  simp [lift_residue_coordinates_1]

theorem zmod_coordinate_of_ne (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) (c : {c // c ≠ j}) :
    lift_residue_coordinates_1 r j u p c.1 = p.2.2 c := by
  simp [lift_residue_coordinates_1, c.2]

theorem sum_residue_param_eq (hj : r j = u) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    ∑ c, ((lift_residue_coordinates_1 r j u p c).val : ZMod m) * r c = p.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, zmod_inverse_coordinate]
  simp only [zmod_coordinate_of_ne, assemble_residue_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val, hj]
  change (p.1 - com_108 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) + com_108 r j p.2.2 = p.1
  rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

theorem residue_coordinate_map_injective (hj : r j = u) : Function.Injective (lift_residue_coordinates_1 (q := q) r j u) := by
  intro p p' h
  have h1 : p.1 = p'.1 := by rw [← sum_residue_param_eq r j u hj p, ← sum_residue_param_eq r j u hj p', h]
  have h3 : p.2.2 = p'.2.2 := by
    funext c
    have := congrFun h c.1
    rwa [zmod_coordinate_of_ne, zmod_coordinate_of_ne] at this
  have h2 : p.2.1 = p'.2.1 := by
    have hj' := congrFun h j
    rw [zmod_inverse_coordinate, zmod_inverse_coordinate, h1, h3] at hj'
    have wed_100 := congrArg ZMod.val hj'
    rw [assemble_residue_val, assemble_residue_val] at wed_100
    dsimp only at wed_100
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)
  exact Prod.ext h1 (Prod.ext h2 h3)

end padic_operator_condition

theorem different_bound_eq_coordinate_sum {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {P : Nat.Primes}
    (hP : P ∈ w.GermExpressionBound) (n : ℕ) (b : Module.Basis w.D ℤ (𝓞 L)) {q : ℕ} (x : mem_of_coordinate_extension w.D q) :
    w.pow_100 P n (exists_uniform_adjoint_residual_bound b x) = ∑ c, ((x c).val : ZMod ((P : ℕ) ^ n)) * w.prime_power_reduction P hP n (b c) := by
  unfold exists_uniform_adjoint_residual_bound
  unfold FlatUltrafilterModel.pow_100
  rw [dite_cond_eq_true (eq_true hP)]
  show (w.prime_power_reduction P hP n) (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  simp only [zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast]

theorem exists_uniform_indep_residue_pair {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} [NeZero m] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → (D → ZMod (q α))}
    (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep (fun o α => X α o) Z)
    (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → characteristic_locus → ZMod m) (Q : (α : σ) → characteristic_locus → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α))),
      siegel_uniformization_1 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => X α o ≠ lift_residue_coordinates_1 r j u (E α o, Q α o)) ≤ (m : ℝ) / q α := by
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
  let e1 : ((α : σ) → D → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m)) ≃
      (((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) :=
    { toFun := fun p => ((fun α => p.1 α j, p.2), fun α c => p.1 α c.1)
      invFun := fun p => (fun α c => if h : c = j then p.1.1 α else p.2 α ⟨c, h⟩, p.1.2)
      left_inv := fun p => Prod.ext (funext fun α => funext fun c => by by_cases h : c = j <;> simp [h]) rfl
      right_inv := fun p => Prod.ext (Prod.ext (funext fun α => by simp) rfl)
        (funext fun α => funext fun c => by simp [c.2]) }
  let e2 : ((α : σ) → ZMod m × Fin (q α / m)) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) ≃
      ((α : σ) → ZMod m × (Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)))) :=
    { toFun := fun p α => ((p.1 α).1 * (u : ZMod m) + com_108 r j (p.2 α), ((p.1 α).2, p.2 α))
      invFun := fun p => (fun α => (((p α).1 - com_108 r j (p α).2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), (p α).2.1), fun α => (p α).2.2)
      left_inv := fun p => Prod.ext (funext fun α => Prod.ext (by simp) rfl) rfl
      right_inv := fun p => funext fun α => Prod.ext (by simp) rfl }
  have h0 : siegel_uniformization_1 (exi_114 (fun o α => X α o) U) := uniform_pair_iff.2 ⟨hX, hU, h_le_5808⟩
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h0 e1
  have h2 := h1.comp (padic_coefficient_prod_map (Y := (α : σ) → {c // c ≠ j} → ZMod (q α)) (residue_coordinates_padic (q := q) (m := m)))
  have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2 e2
  obtain ⟨E, hE⟩ : ∃ E : σ → characteristic_locus → ZMod m,
      E = fun α o => (residue_block_coordinates ((fun α => X α o j), U o) α).1 * (u : ZMod m) + com_108 r j (fun c => X α o c.1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (α : σ) → characteristic_locus → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)),
      Q = fun α o => ((residue_block_coordinates ((fun α => X α o j), U o) α).2, fun c => X α o c.1) := ⟨_, rfl⟩
  refine ⟨E, Q, ?_, ?_, ?_⟩
  · rw [hE, hQ]
    exact h3
  · refine h_loc_16432.mono ?_ (FiniteMeasureModels.random_variable_relation_refl Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    have h3 : ∀ α, X α o = X α o' := fun α => congrFun h2 α
    simp only [hE, hQ, h1, h3]
  · intro α
    have hsub : {o | X α o ≠ lift_residue_coordinates_1 r j u (E α o, Q α o)} ⊆ {o | ¬ (X α o j).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : residue_block_coordinates ((fun α => X α o j), U o) α =
          (((X α o j).val : ZMod m), ⟨(X α o j).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [residue_block_coordinates, residue_fiber_map, hlt]
      funext c
      by_cases hc : c = j
      · rw [hc, zmod_inverse_coordinate]
        simp only [hE, hQ, he, add_sub_cancel_right, Units.mul_inv_cancel_right]
        exact (residue_digits_iff_eq_assemble hlt _).1 rfl
      · rw [zmod_coordinate_of_ne r j u (E α o, Q α o) ⟨c, hc⟩]
        simp only [hQ]
    have h_loc_2332 : siegel_uniformization_1 (X α) := (joint_iff_marginals_and_independence.1 hX).1 α
    have h_loc_10274 : siegel_uniformization_1 (fun o => X α o j) :=
      h_loc_2332.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : D => ZMod (q α)) j) fun y => ⟨fun _ => y, rfl⟩)
    calc thi_100 (fun o => X α o ≠ lift_residue_coordinates_1 r j u (E α o, Q α o))
        ≤ thi_100 (fun o => ¬ (X α o j).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [FiniteMeasureModels.uniform_event_pullback_eq h_loc_10274 (fun x => ¬ x.val < q α / m * m)]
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

end ArithmeticMass

end com_125.Field.Quantitative_1
