module

public import P.EventuallyAndOfFieldExtensions_M12343

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι X J : Type} [Fintype X] [Fintype J]

def localized_indicator_weight_sub_eq (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma indicator_index_le_rank (f : X → ℕ) (x : X) : localized_indicator_weight_sub_eq f x ≤ card X := card_le_univ _

lemma rank_eq_of_strict_mono {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : localized_indicator_weight_sub_eq f x = q x := by
  rw [localized_indicator_weight_sub_eq, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma exists_strict_mono_enumeration {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma wedge_derivative_comparison {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma injective_mul_add_of_remainder_lt {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := wedge_derivative_comparison (a := k x) (b := k y) (hW x) (hW y)
  have b := wedge_derivative_comparison (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma finite_encoding_dependence {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, depends_on_one_coordinate (k · z i))
    (hp : ∀ z i, depends_on_one_coordinate (p · z i)) : differential_data_joint_weight_filtration (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ z, integral_field_realization_norm_of_coords (p x z) = localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => exists_strict_mono_enumeration (injective_mul_add_of_remainder_lt (k := fun z => integral_field_realization_norm_of_coords (k x z)) he hw) hn
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have wei_121 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, wei_121⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (valuation_nat_cast_eq_one_of_ne_zero w (e z))
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and
    (joint_weight_filtration_forall fun z => PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (fun i => (hp z i).exists_polynomial_lift_with_support Sum.inl) (fun i => .const (valuation_nat_cast_eq_one_of_ne_zero w (n + 1) i)) (.const 0)
      (.const 1))
    (joint_weight_filtration_forall fun i : Fin n => joint_weight_filtration.coordinatewise_dependence_pair (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (coordinate_field_cons _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => valuation_nat_cast_eq_one_of_ne_zero w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).exists_polynomial_lift_with_support Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).exists_polynomial_lift_with_support Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have h_loc_4639 : ∀ i : Fin (n + 1), integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w i) = i := fun i => decode_encode_of_lt_two_pow (by omega)
  have zero_free_polydisc_iff_ring_bifiltration : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => integral_field_realization_norm_of_coords (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => rank_eq_of_strict_mono q' a z
  have poly_prime_of_valuation_test : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← decode_encode_of_lt_two_pow (hw z), ← decode_encode_of_lt_two_pow (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    decode_encode_of_lt_two_pow (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (tuple_eq_of_code rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => poly_prime_of_valuation_test z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => integral_field_realization_norm_of_coords (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, decode_encode_of_lt_two_pow (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((zero_free_polydisc_iff_ring_bifiltration q' mono z).symm.trans (zero_free_polydisc_iff_ring_bifiltration _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (zero_free_polydisc_iff_ring_bifiltration _ mono z).symm⟩
  · subst h1
    simp only [zero_free_polydisc_iff_ring_bifiltration _ (hq x)] at h2
    have hp' : ∀ z, p x z = valuation_nat_cast_eq_one_of_ne_zero w (q x z) := fun z => tuple_eq_of_code (h2 z)
    have inj : ∀ i j : Fin (n + 1), valuation_nat_cast_eq_one_of_ne_zero w i = valuation_nat_cast_eq_one_of_ne_zero w j → i = j := fun i j a => Fin.ext (by rw [← h_loc_4639, a, h_loc_4639])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, decode_encode_of_lt_two_pow (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma exists_block_reindexing (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) x / 2 = localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) y / 2 ∧
      localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) x % 2 ≠ localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := exists_strict_mono_enumeration (injective_mul_add_of_remainder_lt (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← wedge_derivative_comparison (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, wedge_derivative_comparison (hW z) (hW y)]
        omega)
    rw [rank_eq_of_strict_mono q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ : J × Bool → J × Bool := fun x => q.symm ⟨if (q x : ℕ) % 2 = 0 then q x + 1 else q x - 1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else q x - 1 := fun x => by simp [σ]
  have key : ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [rank_eq_of_strict_mono q hq, rank_eq_of_strict_mono q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up : ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false) : ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_) : (i, false) = (j, false))
    split_ifs at h1 h2 <;> omega

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
