module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125.Field

namespace ArithmeticVolume_1

private theorem card_filter_of_constant_fibers {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) [∀ t y, Decidable (F t y)] (K : ℕ)
    (hK : ∀ y, (Finset.univ.filter fun t => F t y).card = K) :
    (Finset.univ.filter fun x : D → ZMod q => F (x j) (fun i => x i)).card =
      K * Fintype.card ({i // i ≠ j} → ZMod q) := by
  have he : (∑ x : D → ZMod q, if F (x j) (fun i => x i) then 1 else 0) =
      ∑ p : ZMod q × ({i // i ≠ j} → ZMod q), if F p.1 p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.piSplitAt j fun _ => ZMod q) _ _ (fun x => rfl)
  rw [Finset.card_filter, he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, hK, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private theorem card_functions_split_coordinate {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D) :
    Fintype.card (D → ZMod q) = q * Fintype.card ({i // i ≠ j} → ZMod q) := by
  rw [Fintype.card_congr (Equiv.piSplitAt j fun _ => ZMod q), Fintype.card_prod, ZMod.card]

private theorem uniform_fiber_measure_formula {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) (K : ℕ)
    (hK : ∀ y, complex_function_condition_2.thi_100 (fun t => F t y) = (K : ℝ) / q) :
    complex_function_condition_2.thi_100 (fun x : D → ZMod q => F (x j) (fun i => x i)) = (K : ℝ) / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hK' : ∀ y, (Finset.univ.filter fun t => F t y).card = K := by
    intro y
    have h := hK y
    simp only [complex_function_condition_2.thi_100, ZMod.card] at h
    rw [div_left_inj' hq] at h
    exact_mod_cast h
  have h1 := card_filter_of_constant_fibers j F K hK'
  have hC : (0 : ℝ) < Fintype.card ({i // i ≠ j} → ZMod q) := by exact_mod_cast Fintype.card_pos
  simp only [complex_function_condition_2.thi_100]
  rw [card_functions_split_coordinate j]
  rw [h1]
  push_cast
  field_simp

private theorem exists_unit_basis_image {O : Type} [CommRing O] [Nontrivial O] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ O) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (ρ : O →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (ρ (b j)) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · let π : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hex : ∃ j, π (ρ (b j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : π (ρ 1) = 0 := by
        rw [← b.sum_repr 1, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, map_zsmul, h j, smul_zero]
      rw [map_one, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hx : (((ρ (b j)).val : ℕ) : ZMod (p ^ n)) = ρ (b j) := ZMod.natCast_zmod_val _
    have hnd : ¬ p ∣ (ρ (b j)).val := by
      intro hd
      apply hj
      rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [← hx, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm

end ArithmeticVolume_1

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_lift_condition_1.mono {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) (hτ : τ ≤ τ') :
    w.prime_power_lift_condition_1 P n τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem prime_power_lift_condition_1.eventually_norm_sub_fderiv_le_second_variable {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) : siegel_uniformization_1 E :=
  h.1

theorem prime_power_lift_condition_1.approximation_disagreement_bound {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) (h' : w.prime_power_lift_condition_1 P n τ' E' V) :
    thi_100 (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.pow_100 P n (V o)} ∪ {o | E' o ≠ w.pow_100 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc thi_100 (fun o => E o ≠ E' o) = IntegralFieldRealization.real {o | E o ≠ E' o} := rfl
    _ ≤ IntegralFieldRealization.real ({o | E o ≠ w.pow_100 P n (V o)} ∪ {o | E' o ≠ w.pow_100 P n (V o)}) := measureReal_mono hsub
    _ ≤ IntegralFieldRealization.real {o | E o ≠ w.pow_100 P n (V o)} + IntegralFieldRealization.real {o | E' o ≠ w.pow_100 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem exists_prime_power_coordinate_pair (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_lift_condition_1 P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  set m := (P : ℕ) ^ n with h_arg_5314
  set b := w.is_transcendence_basis_sum_elim β
  set ρ := w.prime_power_reduction P hP n
  have hrd : ∀ a, w.pow_100 P n a = ρ a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
  obtain ⟨j, hu⟩ := ArithmeticVolume_1.exists_unit_basis_image b (P : ℕ) n ρ
  set u := ρ (b j)
  let g : ({i // i ≠ j} → ZMod q) → ZMod m := fun y => ∑ i, ((y i).val : ZMod m) * ρ (b i)
  have h_loc_21087 : ∀ x : mem_of_coordinate_extension w.D q, ρ (com_125.Field.exists_uniform_adjoint_residual_bound b x) = ((x j).val : ZMod m) * u + g (fun i => x i) := by
    intro x
    simp only [com_125.Field.exists_uniform_adjoint_residual_bound, map_sum, g]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => ρ (((x c).val : ℤ) • b c)) j]
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, u]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, int_109, h_loc_11117⟩ := exists_independent_subset_rank_bound (ZMod m) hX.1
  have hXZ : Indep X Z := h_loc_11117.symm
  set k := q / m with hk
  have global_bound_of_local_estimates_1 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : characteristic_locus → ZMod m := fun o => if B (X o j) then Z o else ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o))
  have h_loc_9729 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_loc_18314 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 global_bound_of_local_estimates_1
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have h_loc_16472 : thi_100 (fun o => B (X o j)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [uniform_event_pullback_eq hX (fun x => B (x j))]
    refine ArithmeticVolume_1.uniform_fiber_measure_formula j (fun t _ => B t) (q - k * m) (fun _ => ?_)
    rw [complex_function_condition_2.thi_100, ZMod.card]
    congr 2
    convert h_loc_9729
  have h_loc_24612 : ∀ c : ZMod m, thi_100 (fun o => ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c) = (k : ℝ) / q := by
    intro c
    have h_loc_24996 : (fun o => ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c) =
        fun o => (fun x : mem_of_coordinate_extension w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c) (X o) := by
      funext o
      simp only [h_loc_21087]
    rw [h_loc_24996]
    refine (uniform_event_pullback_eq hX
      (fun x : mem_of_coordinate_extension w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c)).trans ?_
    refine ArithmeticVolume_1.uniform_fiber_measure_formula j (fun t y => ¬ B t ∧ (t.val : ZMod m) * u + g y = c) k (fun y => ?_)
    have hiff : ∀ t : ZMod q, (¬ B t ∧ (t.val : ZMod m) * u + g y = c) ↔
        (¬ B t ∧ (t.val : ZMod m) = (c - g y) * ↑hu.unit⁻¹) := by
      intro t
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [← h, add_sub_cancel_right, mul_assoc, IsUnit.mul_val_inv, mul_one]
      · intro h
        rw [h, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    have hc := h_loc_18314 ((c - g y) * ↑hu.unit⁻¹)
    rw [complex_function_condition_2.thi_100, ZMod.card]
    congr 2
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff t
  have hloc : Loc E := (hX.1.exi_114 int_109.1).smooth_curve_pair_function fun o o' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {o | E o = c} =
        {o | B (X o j) ∧ Z o = c} ∪ {o | ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c} := by
      ext o
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X o j) <;> simp [hb]
    have hdisj : Disjoint {o | B (X o j) ∧ Z o = c} {o | ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c} := by
      rw [Set.disjoint_left]
      intro o h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {o | ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c} :=
      measurable_set_of_local (hX.1.smooth_curve_pair_function (observable_relation_comp_1 X fun x => ¬ B (x j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b x) = c))
    have hind := independent_expectation_mul hXZ (fun x => B (x j)) (fun z => z = c)
    have hZc := int_109.2 c
    calc thi_100 (fun o => E o = c) = IntegralFieldRealization.real {o | E o = c} := rfl
      _ = IntegralFieldRealization.real {o | B (X o j) ∧ Z o = c} + IntegralFieldRealization.real {o | ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = thi_100 (fun o => B (X o j)) * thi_100 (fun o => Z o = c) +
          thi_100 (fun o => ¬ B (X o j) ∧ ρ (com_125.Field.exists_uniform_adjoint_residual_bound b (X o)) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [h_loc_16472, hZc, h_loc_24612 c, ZMod.card, Nat.cast_sub global_bound_of_local_estimates_1, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {o | E o ≠ w.pow_100 P n (com_125.Field.exists_uniform_adjoint_residual_bound b (X o))} ⊆ {o | B (X o j)} := by
      intro o ho
      by_contra hb
      apply ho
      have hb' : ¬ B (X o j) := hb
      simp only [E, if_neg hb', hrd]
    calc thi_100 (fun o => E o ≠ w.pow_100 P n (com_125.Field.exists_uniform_adjoint_residual_bound b (X o))) = IntegralFieldRealization.real {o | E o ≠ w.pow_100 P n (com_125.Field.exists_uniform_adjoint_residual_bound b (X o))} := rfl
      _ ≤ IntegralFieldRealization.real {o | B (X o j)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := h_loc_16472
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
