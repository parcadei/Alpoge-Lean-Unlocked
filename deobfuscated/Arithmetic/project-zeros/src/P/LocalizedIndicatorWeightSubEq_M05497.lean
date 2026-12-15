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

lemma indicator_index_le_rank (f : X → ℕ) (x : X) : localized_indicator_weight_sub_eq f x ≤ card X := by
  exact Finset.card_le_univ _

lemma rank_eq_of_strict_mono {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : localized_indicator_weight_sub_eq f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold localized_indicator_weight_sub_eq
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma exists_strict_mono_enumeration {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma wedge_derivative_comparison {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma injective_mul_add_of_remainder_lt {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma depends_on_one_coordinate_inl {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : depends_on_one_coordinate f) :
    depends_on_one_coordinate fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma depends_on_one_coordinate_eval {κ : Type} (j : κ) : depends_on_one_coordinate fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma constant_depends_on_one_coordinate {κ : Type} [Nonempty κ] (c : F) : depends_on_one_coordinate fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma binary_encoding_linear_family {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (transfer_of_algebraic_independent_images : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, integral_field_realization_norm_of_coords (pp z) < n + 1) ∧
      (∀ i : Fin n, integral_field_realization_norm_of_coords (fun a => L i.castSucc (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L i.castSucc (.inr a)) <
        integral_field_realization_norm_of_coords (fun a => L i.succ (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => valuation_nat_cast_eq_one_of_ne_zero w i) j = Sum.elim pp (fun i : Fin (n + 1) => valuation_nat_cast_eq_one_of_ne_zero w i) j' →
        Sum.elim (fun z => Sum.elim (transfer_of_algebraic_independent_images z) (valuation_nat_cast_eq_one_of_ne_zero w (e z))) L j =
          Sum.elim (fun z => Sum.elim (transfer_of_algebraic_independent_images z) (valuation_nat_cast_eq_one_of_ne_zero w (e z))) L j') ↔
    (L = fun i => Sum.elim (transfer_of_algebraic_independent_images (q.symm i)) (valuation_nat_cast_eq_one_of_ne_zero w (e (q.symm i)))) ∧
      ∀ z, integral_field_realization_norm_of_coords (pp z) = localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images z) * 2 ^ w + e z) z := by
  have h_loc_18471 : ∀ i : Fin (n + 1), integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w i) = i := fun i => decode_encode_of_lt_two_pow (by omega)
  have h_loc_20351 : ∀ z, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (e z)) = e z := fun z => decode_encode_of_lt_two_pow (hw z)
  have hpq : ∀ z, localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images z) * 2 ^ w + e z) z = q z := rank_eq_of_strict_mono q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨integral_field_realization_norm_of_coords (pp z), h1 z⟩
    have h_loc_17970 : ∀ z, pp z = valuation_nat_cast_eq_one_of_ne_zero w (π z) := fun z => binary_encoding_injective (by rw [h_loc_18471])
    have hL : ∀ z, L (π z) = Sum.elim (transfer_of_algebraic_independent_images z) (valuation_nat_cast_eq_one_of_ne_zero w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using h_loc_17970 z)).symm
    have hπ : π.Injective := fun z z' h_loc_20426 => by
      have := congrArg (fun v => integral_field_realization_norm_of_coords fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L h_loc_20426).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [h_loc_20351, h_loc_20351] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have h_le_3510 : ∀ z, integral_field_realization_norm_of_coords (fun a => L (π z) (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L (π z) (.inr a)) =
        integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [h_loc_20351]
    have hQ : StrictMono fun i => integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => integral_field_realization_norm_of_coords (fun a => L i (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, integral_field_realization_norm_of_coords (transfer_of_algebraic_independent_images (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          integral_field_realization_norm_of_coords (fun a => L i (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L i (.inr a)) := fun i => by
        rw [← h_le_3510]; exact congrArg (fun i => integral_field_realization_norm_of_coords (fun a => L i (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have h_mem_657 : ∀ z, π z = q z := fun z => Fin.ext ((rank_eq_of_strict_mono Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (h_mem_657 z)⟩
    have := hL (q.symm i)
    rwa [h_mem_657, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, integral_field_realization_norm_of_coords (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [h_loc_20351] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg integral_field_realization_norm_of_coords hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg integral_field_realization_norm_of_coords hj).trans (h_loc_18471 i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg integral_field_realization_norm_of_coords hj).symm.trans (h_loc_18471 i))), q.symm_apply_apply]
      · rw [Fin.ext ((h_loc_18471 i).symm.trans ((congrArg integral_field_realization_norm_of_coords hj).trans (h_loc_18471 i')))]

lemma finite_encoding_dependence {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, depends_on_one_coordinate (k · z i))
    (hp : ∀ z i, depends_on_one_coordinate (p · z i)) : differential_data_joint_weight_filtration (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ z, integral_field_realization_norm_of_coords (p x z) = localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine exists_bounded_sum_product_representation.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let hermitian_pairing_eq_twice_norm_sq : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, depends_on_one_coordinate fun y : ι ⊕ B → F => p (hermitian_pairing_eq_twice_norm_sq y) z j := fun z j => depends_on_one_coordinate_inl (hp z j)
  have transcendence_basis_specialization_step : ∀ z j, depends_on_one_coordinate fun y : ι ⊕ B → F => k (hermitian_pairing_eq_twice_norm_sq y) z j := fun z j => depends_on_one_coordinate_inl (hk z j)
  have lL : ∀ i c, depends_on_one_coordinate fun y : ι ⊕ B → F => L y i c := fun i c => depends_on_one_coordinate_eval _
  have lc : ∀ c : F, depends_on_one_coordinate fun _ : ι ⊕ B → F => c := constant_depends_on_one_coordinate
  have t1 : differential_data_joint_weight_filtration (card X * (5 * w + 1)) fun y => algebraic_independent_of_adjoin_eq_top (∀ z, integral_field_realization_norm_of_coords (p (hermitian_pairing_eq_twice_norm_sq y) z) < n + 1) := by
    refine joint_weight_filtration_forall fun z => joint_weight_filtration_congr (h_arg_4220.carry_predicate_weight_bound w (a := fun y => p (hermitian_pairing_eq_twice_norm_sq y) z) (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => indicator_congr ?_
    rw [decode_encode_of_lt_two_pow hX']
    simp
  have t2 : differential_data_joint_weight_filtration (n * (5 * (h + w) + 3)) fun y => algebraic_independent_of_adjoin_eq_top (∀ i : Fin n,
      integral_field_realization_norm_of_coords (fun a => L y i.castSucc (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L y i.castSucc (.inr a)) <
        integral_field_realization_norm_of_coords (fun a => L y i.succ (.inl a)) * 2 ^ w + integral_field_realization_norm_of_coords (fun a => L y i.succ (.inr a))) := by
    have := joint_weight_filtration_forall (J := Fin n) fun i => joint_weight_filtration.coordinatewise_dependence_pair (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have matrix_submodule_bound_combined := coordinate_field_cons (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (hermitian_pairing_eq_twice_norm_sq y)) fun i : Fin (n + 1) => valuation_nat_cast_eq_one_of_ne_zero w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (hermitian_pairing_eq_twice_norm_sq y) z) (valuation_nat_cast_eq_one_of_ne_zero w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [transcendence_basis_specialization_step z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => integral_field_realization_norm_of_coords (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => exists_strict_mono_enumeration (injective_mul_add_of_remainder_lt (k := fun z => integral_field_realization_norm_of_coords (k x z)) he hw) hn
  have cartan_sum_bracket_generators := joint_weight_of_graph (joint_weight_filtration_and t1 (joint_weight_filtration_and t2 matrix_submodule_bound_combined))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (valuation_nat_cast_eq_one_of_ne_zero w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, integral_field_realization_norm_of_coords (p x z) = localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (binary_encoding_linear_family hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine growth_le_of_power_bound cartan_sum_bracket_generators ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma exists_block_reindexing (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) x / 2 = localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) y / 2 ∧
      localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) x % 2 ≠ localized_indicator_weight_sub_eq (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with hlo_102
  obtain ⟨q, hq⟩ := exists_strict_mono_enumeration (injective_mul_add_of_remainder_lt (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, localized_indicator_weight_sub_eq key x = q x := rank_eq_of_strict_mono q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have h_loc_9437 : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => wedge_derivative_comparison (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv exi_115
    by_contra eva_108
    have h_lt_243 : k u.1 < k v.1 := by
      have := (h_loc_9437 u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have h_loc_4613 : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (h_loc_9437 z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact h_lt_243
      · intro hz; exact (h_loc_9437 z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold localized_indicator_weight_sub_eq; rw [h_loc_4613, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have h_loc_7430 : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, wed_100⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← wed_100] at hi
    have hkv : k v.1 = k i := by rw [wed_100]; exact h_loc_7430 _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have height_linear_forms_le : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← wed_100] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (h_loc_9437 v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (h_loc_9437 v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, h_loc_7430, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
