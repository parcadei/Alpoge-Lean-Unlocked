module
public import P.LiftOfValuationAndNonresonance_M38405
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace AdditiveFieldAction
variable {E H : Type} [Field E] [Algebra base_field E] [AddCommGroup H] (Θ : AdditiveFieldAction E H)

private theorem alg_equiv_fixes_base {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem exists_block_reindexing (l m : H) :
    ∃ c : base_fieldˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap base_field E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.map_add_eq_smul_twisted_mul m l
    obtain ⟨c', hc'⟩ := Θ.map_add_eq_smul_twisted_mul l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.exists_image_ne_zero l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.exists_image_ne_zero (m + l) (by simp [hc])
    have h_ne_zero_1184 : c' ≠ 0 := by rintro rfl; exact Θ.exists_image_ne_zero (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero h_ne_zero_1184 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap base_field E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap base_field E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def conjugate_dual_list_criterion (l m : H) : base_fieldˣ := (Θ.exists_block_reindexing l m).choose

private theorem action_on_eigenvector {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap base_field E (Θ.conjugate_dual_list_criterion l m) * Θ.r m :=
  (Θ.exists_block_reindexing l m).choose_spec hl

private theorem conjugate_dual_criterion_eq_scalar {l m : H} (hl : l ∈ Θ.H₀) {c : base_field}
    (h : Θ.t l (Θ.r m) = algebraMap base_field E c * Θ.r m) : (Θ.conjugate_dual_list_criterion l m : base_field) = c := by
  rw [Θ.action_on_eigenvector hl] at h
  exact (algebraMap base_field E).injective (mul_right_cancel₀ (Θ.exists_image_ne_zero m) h)

private theorem dual_character_eq_one_iff {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.conjugate_dual_list_criterion l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.action_on_eigenvector hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.conjugate_dual_criterion_eq_scalar hl (by rw [map_one, one_mul, h]))

private theorem conjugation_add {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.conjugate_dual_list_criterion (l + l') m = Θ.conjugate_dual_list_criterion l m * Θ.conjugate_dual_list_criterion l' m := by
  refine Units.ext (Θ.conjugate_dual_criterion_eq_scalar (add_mem hl hl') ?_)
  rw [Θ.period_condition_add, Θ.action_on_eigenvector hl', map_mul, AlgEquiv.commutes, Θ.action_on_eigenvector hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem dual_pairing_mul {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.conjugate_dual_list_criterion l (m + m') = Θ.conjugate_dual_list_criterion l m * Θ.conjugate_dual_list_criterion l m' := by
  obtain ⟨c, hc⟩ := Θ.map_add_eq_smul_twisted_mul m m'
  refine Units.ext (Θ.conjugate_dual_criterion_eq_scalar hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.period_condition_add, ← Θ.period_condition_add, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.action_on_eigenvector hl m, Θ.action_on_eigenvector hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem dual_pairing_nsmul_left {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.conjugate_dual_list_criterion (n • l) m = Θ.conjugate_dual_list_criterion l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.dual_character_eq_one_iff Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.period_condition_add, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.conjugation_add (nsmul_mem hl n) hl, ih, pow_succ]

private def orthogonal_subgroup (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.alg_equiv_fixes_base Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.dual_character_eq_one_iff (hG hl)).2 (hm l hl)
    have h2 := (Θ.dual_character_eq_one_iff (hG hl)).2 (hm' l hl)
    exact (Θ.dual_character_eq_one_iff (hG hl)).1 (by rw [Θ.dual_pairing_mul (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.dual_character_eq_one_iff (hG hl)).2 (hm l hl)
    have h0 : Θ.conjugate_dual_list_criterion l (-m) * Θ.conjugate_dual_list_criterion l m = 1 := by
      rw [← Θ.dual_pairing_mul (hG hl), neg_add_cancel, Θ.dual_character_eq_one_iff (hG hl)]
      exact Θ.alg_equiv_fixes_base Θ.H₀.zero_mem
    exact (Θ.dual_character_eq_one_iff (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def residue_character (m : H) : Multiplicative Θ.H₀ →* base_fieldˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.conjugate_dual_list_criterion ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.conjugation_add (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def character_pairing : H →+ Additive (Multiplicative Θ.H₀ →* base_fieldˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.residue_character m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.dual_pairing_mul (Multiplicative.toAdd l).2 m m')

private def dual_character (l : Θ.H₀) : Multiplicative H →* base_fieldˣ :=
  MonoidHom.mk' (fun m => Θ.conjugate_dual_list_criterion l (Multiplicative.toAdd m)) (fun a b => Θ.dual_pairing_mul l.2 _ _)

private theorem mem_pairing_kernel_iff (m : H) : m ∈ Θ.character_pairing.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.dual_character_eq_one_iff hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* base_fieldˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.dual_character_eq_one_iff (Multiplicative.toAdd l).2).2 (Θ.alg_equiv_fixes_base hm))

private theorem card_character_group (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* base_fieldˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : base_field) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A base_field

private theorem card_square_and_pairing_surjective [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.character_pairing := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* base_fieldˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, card_character_group, Nat.card_congr Multiplicative.toAdd]
  have h_lt_942 : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* base_fieldˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact h_lt_942.ne')
  have exists_det_difference_representation : Θ.character_pairing.ker = Θ.H₀ := AddSubgroup.ext Θ.mem_pairing_kernel_iff
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have height_linear_forms_le : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.character_pairing
    rw [exists_det_difference_representation] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have hei_109 : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : base_field) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* base_fieldˣ) := Nat.finite_of_card_ne_zero (by
      rw [card_character_group]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K base_fieldˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.dual_character l ∈ (MonoidHom.domRestrictHom K base_fieldˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.dual_character_eq_one_iff l.2).2 (Θ.alg_equiv_fixes_base x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.dual_character l, hmem l⟩ : (MonoidHom.domRestrictHom K base_fieldˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.conjugate_dual_list_criterion l m = Θ.conjugate_dual_list_criterion l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.dual_character_eq_one_iff hd).1 ?_))
      have := Θ.conjugation_add hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm height_linear_forms_le hei_109
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [exists_det_difference_representation, hcard, hD, Nat.mul_div_cancel _ h_lt_942]

private theorem card_mul_rel_index {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem card_eq_index_sq_mul [Finite H] {G G' : AddSubgroup H} (h : Θ.subgroup_compatibility_1 G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.card_square_and_pairing_surjective
  let fib_100 : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : base_field) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* base_fieldˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_character_group]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom fib_100 base_fieldˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.character_pairing := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.dual_character_eq_one_iff (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.dual_character_eq_one_iff (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, card_character_group, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := card_mul_rel_index h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem finite_group_duality_criterion : finite_group_duality_condition := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.orthogonal_subgroup G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.alg_equiv_fixes_base hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.alg_equiv_fixes_base hm, Θ.card_eq_index_sq_mul h⟩, ?_⟩
  intro G₀ G₁ G₀' group_eq l hG₀ hG₁ hle hl hidx
  have hsub : group_eq ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have h_loc_1504 : group_eq.relIndex G₀' = l := by
    have c₀ := Θ.card_eq_index_sq_mul hG₀
    have c₁ := Θ.card_eq_index_sq_mul hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := card_mul_rel_index hle
    have e₃ := card_mul_rel_index hsub
    have hpos : 0 < Nat.card group_eq := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, h_loc_1504, ?_⟩
  have hnle : ¬ G₀' ≤ group_eq := fun h' =>
    hl.one_lt.ne' (by rw [← h_loc_1504]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have eva_108 : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at eva_108
  obtain ⟨a, ha, hab⟩ := eva_108
  have h_mem_2390 : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.conjugate_dual_list_criterion a b, ?_, by rw [Algebra.smul_def]; exact Θ.action_on_eigenvector h_mem_2390 b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.dual_character_eq_one_iff h_mem_2390).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.dual_pairing_nsmul_left h_mem_2390]
  exact (Θ.dual_character_eq_one_iff (nsmul_mem h_mem_2390 l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end AdditiveFieldAction
end w_arith.AbelianHeights_1.Dual
