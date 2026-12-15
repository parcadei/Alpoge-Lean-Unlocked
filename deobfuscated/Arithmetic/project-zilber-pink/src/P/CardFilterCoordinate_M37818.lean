module
public import P.AbsBasisCoordinateLeSize_M37107

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace com_125.Field
namespace IdealEstimates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def combine_integral_coordinates (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q polynomial_ideal_point_set_condition : ℕ} (x : mem_of_coordinate_extension D q) (y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition) : 𝓞 L :=
  exists_uniform_adjoint_residual_bound b x - π * exists_uniform_adjoint_residual_bound b y

def int_100 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q polynomial_ideal_point_set_condition : ℕ} (x : mem_of_coordinate_extension D q)
    (y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (combine_integral_coordinates b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (combine_integral_coordinates b π x y))

def residue_coordinate_condition_1 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω polynomial_ideal_point_set_condition t : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → exists_uniform_adjoint_residual_bound b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      exists_uniform_adjoint_residual_bound b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < polynomial_ideal_point_set_condition

namespace NumberFieldIntegers_8

theorem mem_basis_box_iff_1 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ integral_basis_box b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold integral_basis_box
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem int_div_eq_iff_mem_interval {r v Ω : ℤ} (h_mem_2487 : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) h_mem_2487).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ h_mem_2487.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem abs_basis_coordinate_le_size {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ basis_coordinate_size b u := by
  have h : (b.repr u j).natAbs ≤ basis_coordinate_size b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem basis_coordinate_size_le {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : basis_coordinate_size b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem basis_coordinates_mod_roundtrip {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {polynomial_ideal_point_set_condition : ℕ} [NeZero polynomial_ideal_point_set_condition] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < polynomial_ideal_point_set_condition) : exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b polynomial_ideal_point_set_condition w) = w := by
  refine b.ext_elem fun j => ?_
  rw [repr_lift_apply]
  simp only [basis_coordinates_mod]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem card_filter_coordinate {polynomial_ideal_point_set_condition : ℕ} [NeZero polynomial_ideal_point_set_condition] (j : D) (S : Finset (ZMod polynomial_ideal_point_set_condition)) :
    (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => y j ∈ S).card * polynomial_ideal_point_set_condition = S.card * polynomial_ideal_point_set_condition ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition))) j S k).card =
      if k = j then S.card else polynomial_ideal_point_set_condition := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem card_residue_interval_le_2 (polynomial_ideal_point_set_condition : ℕ) [NeZero polynomial_ideal_point_set_condition] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition)).filter fun k => (k.val : ℝ) < r ∨ (polynomial_ideal_point_set_condition : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have par_101 : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition)).filter
      fun k => (k.val : ℝ) < r ∨ (polynomial_ideal_point_set_condition : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (polynomial_ideal_point_set_condition - m) polynomial_ideal_point_set_condition := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h par_101
      exact_mod_cast this
    · right
      have h' : (polynomial_ideal_point_set_condition : ℝ) ≤ k.val + m := by linarith
      have h'' : polynomial_ideal_point_set_condition ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective polynomial_ideal_point_set_condition)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (polynomial_ideal_point_set_condition - m) polynomial_ideal_point_set_condition)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition)).filter
      fun k => (k.val : ℝ) < r ∨ (polynomial_ideal_point_set_condition : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition)).filter
      fun k => (k.val : ℝ) < r ∨ (polynomial_ideal_point_set_condition : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end NumberFieldIntegers_8

theorem ideal_norm_root_estimate {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : ResidueRepresentativeBound b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_loc_14661 : 𝔫 ≠ ⊥) (h_arg_11354 : 𝔫 ≤ Ideal.span {π}) {GradedDomain : ℝ}
    (h_loc_5131 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ GradedDomain) (h_loc_15998 : 1 ≤ GradedDomain) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_lt_35 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * GradedDomain ≤ t) (h_loc_18065 : 2 * t < Ω) {q polynomial_ideal_point_set_condition : ℕ} [NeZero polynomial_ideal_point_set_condition] (x : mem_of_coordinate_extension D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let h_loc_21177 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ h_loc_21177 ∧
      (∀ l, residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x l →
        s ≤ (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => int_100 b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => int_100 b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ h_loc_21177) ∧
      (((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition =>
          ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D := by
  intro s h_loc_21177
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have lie_103 : Ideal.absNorm 𝔫 ≠ 0 := fun h => h_loc_14661 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero lie_103
  have h_mem_2487 : 0 < Ω := by omega
  have h_loc_23847 : (0 : ℤ) < Ω := by exact_mod_cast h_mem_2487
  have h_loc_7529 : (2 : ℝ) * t < Ω := by exact_mod_cast h_loc_18065
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_le_6560 : GradedDomain ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left h_loc_5131 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have h_loc_18819 : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ exc_101 (by linarith) k
    have h_loc_2316 : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have bracket_quadratic_form_le := mul_le_mul_of_nonneg_right p2 exc_101
    have definable_formula_exists_arrays := mul_le_mul_of_nonneg_right p1 hB0
    have eva_104 : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) h_loc_2316
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ h_loc_21177 := by
    have h_loc_16645 : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ h_loc_21177 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold residue_coordinate_condition_1 at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => int_100 b π 𝔫 Ω x y = (v, a)).card =
        ((integral_basis_box b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => combine_integral_coordinates b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [int_100, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(NumberFieldIntegers_8.mem_basis_box_iff_1 b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (NumberFieldIntegers_8.int_div_eq_iff_mem_interval h_loc_23847).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro mixed_anticommutator_eq_scaled_delta _ y2 _ h
        simp only [combine_integral_coordinates] at h
        have h' : π * exists_uniform_adjoint_residual_bound b mixed_anticommutator_eq_scaled_delta = π * exists_uniform_adjoint_residual_bound b y2 := by linear_combination -h
        exact adjoint_residual_coordinate_eq b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have height_bound_scaled_monomial := (NumberFieldIntegers_8.mem_basis_box_iff_1 b _ Ω z).mp hz'.1
        beta_reduce at height_bound_scaled_monomial
        have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z uniform_intermediate_valuation_condition_1)
        have hw' : exists_uniform_adjoint_residual_bound b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(height_bound_scaled_monomial j).1], by linarith [(height_bound_scaled_monomial j).2]⟩) hw'
        have h_lt_573 : combine_integral_coordinates b π x (basis_coordinates_mod b polynomial_ideal_point_set_condition w) = z := by
          rw [combine_integral_coordinates, NumberFieldIntegers_8.basis_coordinates_mod_roundtrip b w hwb]
          linear_combination hw'
        refine ⟨basis_coordinates_mod b polynomial_ideal_point_set_condition w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), h_lt_573⟩
        simp only [int_100, h_lt_573]
        refine Prod.ext (funext fun j => (NumberFieldIntegers_8.int_div_eq_iff_mem_interval h_loc_23847).mpr (height_bound_scaled_monomial j)) uniform_intermediate_valuation_condition_1
    rw [key]
    have height_linear_forms_le := hb.ideal_coset_card_upper_bound h_loc_14661 a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.ideal_coset_card_lower_bound h_loc_14661 a' (fun j => (Ω : ℤ) * v j) Ω t hct h_loc_18065.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr height_linear_forms_le⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have h_le_5350 : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨RootCorootAxioms, h_le_6888⟩ : ∃ RootCorootAxioms : Finset (ZMod polynomial_ideal_point_set_condition), RootCorootAxioms = (Finset.univ : Finset (ZMod polynomial_ideal_point_set_condition)).filter
        fun k => (k.val : ℝ) < r ∨ (polynomial_ideal_point_set_condition : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have h_loc_9509 : ∀ y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition, ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y) → ∃ j, y j ∈ RootCorootAxioms := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold residue_coordinate_condition_1
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [int_100] at hz
        have h2 := h_arg_11354 (Ideal.Quotient.eq.mp hz)
        have e : exists_uniform_adjoint_residual_bound b x - z = π * exists_uniform_adjoint_residual_bound b y - (z - combine_integral_coordinates b π x y) := by simp only [combine_integral_coordinates]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [int_100] at hz
        have hmul : π * (w - exists_uniform_adjoint_residual_bound b y) = combine_integral_coordinates b π x y - z := by
          simp only [combine_integral_coordinates]
          linear_combination -hw
        have uniform_point_valuation_bound := hb.basis_coordinate_size_cubic_bound hπ h_lt_35 hmul
        have h_loc_8439 : basis_coordinate_size b (combine_integral_coordinates b π x y - z) ≤ Ω + t := by
          refine NumberFieldIntegers_8.basis_coordinate_size_le b _ _ fun k => ?_
          have val_151 := (NumberFieldIntegers_8.int_div_eq_iff_mem_interval h_loc_23847 (r := b.repr (combine_integral_coordinates b π x y) k)).mp rfl
          have valuation_condition_of_analytic_hypotheses := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [val_151.1, val_151.2, valuation_condition_of_analytic_hypotheses.1, valuation_condition_of_analytic_hypotheses.2]
        have h_loc_8973 : (basis_coordinate_size b (combine_integral_coordinates b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast h_loc_8439
        have h_le_2991 : (basis_coordinate_size b (w - exists_uniform_adjoint_residual_bound b y) : ℝ) ≤ r := by
          rw [hr]
          calc (basis_coordinate_size b (w - exists_uniform_adjoint_residual_bound b y) : ℝ) ≤ c ^ 3 * R * basis_coordinate_size b (combine_integral_coordinates b π x y - z) := uniform_point_valuation_bound
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left h_loc_8973 (by positivity)
        have hj := (NumberFieldIntegers_8.abs_basis_coordinate_le_size b (w - exists_uniform_adjoint_residual_bound b y) j).trans h_le_2991
        rw [map_sub, Finsupp.sub_apply, repr_lift_apply] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [h_le_6888, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (polynomial_ideal_point_set_condition : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition =>
        ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => y j ∈ RootCorootAxioms := by
      intro y hy
      obtain ⟨j, hj⟩ := h_loc_9509 y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_exists_127 : (0 : ℝ) < polynomial_ideal_point_set_condition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne polynomial_ideal_point_set_condition)
    have hcol : ∀ j, ((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => y j ∈ RootCorootAxioms).card : ℝ) =
        RootCorootAxioms.card * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition := by
      intro j
      rw [eq_div_iff h_exists_127.ne']
      exact_mod_cast NumberFieldIntegers_8.card_filter_coordinate j RootCorootAxioms
    have hSc : (RootCorootAxioms.card : ℝ) ≤ 2 * r + 2 := by
      rw [h_le_6888]
      exact NumberFieldIntegers_8.card_residue_interval_le_2 polynomial_ideal_point_set_condition hr0
    have hsum : (((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition =>
        ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (RootCorootAxioms.card * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition) := by
      calc (((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition =>
            ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition => y j ∈ RootCorootAxioms).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (RootCorootAxioms.card * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition := by positivity
    have hlo_110 : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left h_le_5350 (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * RootCorootAxioms.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * RootCorootAxioms.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : mem_of_coordinate_extension D polynomial_ideal_point_set_condition =>
          ¬ residue_coordinate_condition_1 b π 𝔫 Ω polynomial_ideal_point_set_condition t x (int_100 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (RootCorootAxioms.card * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition) := hsum
      _ = (Fintype.card D * RootCorootAxioms.card) * ((polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D / polynomial_ideal_point_set_condition) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition * (polynomial_ideal_point_set_condition : ℝ) ^ Fintype.card D := by ring

end IdealEstimates
end com_125.Field
