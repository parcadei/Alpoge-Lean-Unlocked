import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical


namespace subfield_absolute_value_1

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101)
include hC

theorem place_bound_const_mul {P : Place_1 k F} {m n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions m a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.intermediate_field_polynomial_condition_holds_6 k F P a b h0 h1]
  omega

theorem constant_regular_at_place (P : Place_1 k F) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.field_algebra_condition k F P c h]

theorem order_one_iff_nonunit (P : Place_1 k F) : P.finrank_le_sum_local_contributions 0 (1 : F) := by
  simpa using constant_regular_at_place hC P 1

omit hC [IsCurveFunctionField k F] in
theorem place_order_antitone {P : Place_1 k F} {m n : ℤ} {a : F} (h : P.finrank_le_sum_local_contributions n a) (hmn : m ≤ n) : P.finrank_le_sum_local_contributions m a :=
  h.imp id (fun h => le_trans hmn h)

theorem local_bound_neg {P : Place_1 k F} {n : ℤ} {a : F} (h : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions n (-a) := by
  have := place_bound_const_mul hC (constant_regular_at_place hC P (-1 : k)) h
  simpa using this

theorem local_bound_sub {P : Place_1 k F} {n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.to_add_valuation_1 k F P n _ _ ha (local_bound_neg hC hb)

theorem local_bound_pow {P : Place_1 k F} {n : ℤ} {a : F} (h : P.finrank_le_sum_local_contributions n a) (i : ℕ) :
    P.finrank_le_sum_local_contributions (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using order_one_iff_nonunit hC P
  | succ i ih =>
    rw [pow_succ]
    convert place_bound_const_mul hC ih h using 1
    push_cast; ring

theorem order_prod_ge_card_mul {P : Place_1 k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions 0 (f i)) : P.finrank_le_sum_local_contributions 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.finrank_le_sum_local_contributions 0) (fun a b ha hb => by simpa using place_bound_const_mul hC ha hb)
    (order_one_iff_nonunit hC P) h

theorem local_bound_sum {P : Place_1 k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions n (f i)) : P.finrank_le_sum_local_contributions n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.finrank_le_sum_local_contributions n) (fun a b ha hb => hC.to_add_valuation_1 k F P n a b ha hb) (Or.inl rfl) h

theorem transfer_of_surjective_reindexing {P : Place_1 k F} {a : F} {c : k} (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c) := ⟨c, h⟩
  have wed_100 : P.val a = Classical.choose hex := by
    simp [Place_1.val, hex]
  have hs := Classical.choose_spec hex
  rw [wed_100]
  by_contra eva_108
  have h2 : P.finrank_le_sum_local_contributions 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := local_bound_sub hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply eva_108
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.field_algebra_condition k F P _ (sub_ne_zero.mpr (Ne.symm eva_108))] at h2
    omega

theorem place_val_zero {P : Place_1 k F} {a : F} (h : P.finrank_le_sum_local_contributions 1 a) : P.val a = 0 :=
  transfer_of_surjective_reindexing hC (by simpa using h)

end Ord


section DifferentialExactness

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : Bou_101)
  (hV : Val.EquivariantRadialContraction) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : PolynomialIdentityWitness X b)
include hC

omit [IsCurveFunctionField k K] in
theorem valuation_bound_of_section [IsCurveFunctionField k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place_1 k K) :
    y.finrank_le_sum_local_contributions (-((w : ℤ) * X.K y)) φ := by
  have := (hC.algebraic_extension_condition_1 k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem local_contribution_bound (w : ℕ) (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) :
    y.finrank_le_sum_local_contributions ((w : ℤ) * X.K y) (exists_real_invertible_intertwiner X b ^ w) := by
  obtain ⟨-, -, -, -, h_loc_11950⟩ := hV.relation_of_nonmembership k K X s b hb
  have h1 : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (y.val X.x)) := hC.field_extension_condition_31 k K y _ hy
  obtain ⟨-, -, hK, h_le_5319, h_mem_592⟩ := (h_loc_11950 y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, mul_vec_mem_kernel⟩ := hc
    have h_loc_11417 : exists_real_invertible_intertwiner X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.finrank_le_sum_local_contributions (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [mul_vec_mem_kernel, hK]; omega
    have hr : y.finrank_le_sum_local_contributions 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply order_prod_ge_card_mul hC
      intro i hi
      right
      rw [h_mem_592 (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans mul_vec_mem_kernel.symm)))]
    have hd : y.finrank_le_sum_local_contributions (X.K y + 1) (exists_real_invertible_intertwiner X b) := by
      rw [h_loc_11417]; simpa using place_bound_const_mul hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine place_order_antitone (local_bound_pow hC hd w) ?_
    nlinarith
  · have hd : y.finrank_le_sum_local_contributions 0 (exists_real_invertible_intertwiner X b) := by
      apply order_prod_ge_card_mul hC
      intro i _
      right
      rw [h_mem_592 (b i) (fun h => hc ⟨i, h⟩)]
    rw [h_le_5319 hc]
    simpa using local_bound_pow hC hd w

theorem derivation_frame_base_change (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place_1 k K) (hy : y.finrank_le_sum_local_contributions 0 X.x) :
    y.finrank_le_sum_local_contributions 0 (φ * exists_real_invertible_intertwiner X b ^ w) := by
  simpa using place_bound_const_mul hC (valuation_bound_of_section hC X hφ y) (local_contribution_bound hC hV X b hb w y hy)

theorem regular_of_not_mem_branch_range (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place_1 k K) {c : k}
    (hy : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.finrank_le_sum_local_contributions 0 φ := by
  obtain ⟨-, -, -, -, h_loc_11950⟩ := hV.relation_of_nonmembership k K X s b hb
  obtain ⟨-, -, -, h_le_5319, -⟩ := (h_loc_11950 y).2 c hy
  simpa [h_le_5319 hc] using valuation_bound_of_section hC X hφ y

end DifferentialExactness

section witt_growth_condition

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : Bou_101)
  (hV : Val.EquivariantRadialContraction) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : PolynomialIdentityWitness X b)
include hC hV hb

theorem frobenius_lift_approximation (N₀ N w : ℕ) (hN₀ : finrank_adjoin_le_card_of_galois_labels X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : Place_1 k K, frame_place_condition X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨trace_bound_of_entry_bounds, hfd, -, -, h_loc_11950⟩ := hV.relation_of_nonmembership k K X s b hb
  have := hfd
  have : CharZero k := (‹IsCurveFunctionField k K›).field_identity_eq
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * exists_real_invertible_intertwiner X b ^ w with hψ
  have det_eq_weight_two_minor := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set ist_101 : Fin s := ⟨1, by omega⟩
  have hd : b ist_101 - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, ist_101, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b ist_101 - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have h_le_5602 : ∀ i, 1 ≤ i → i ≤ finrank_adjoin_le_card_of_galois_labels X → trdeg_of_independent_coordinate_polynomials X (ψ ^ i) = 0 := by
    intro i hi1 norm_inv_two_mul_i_le_one
    obtain ⟨-, h_arg_12160⟩ := hV.extend_atlas_at_index k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 (ψ ^ i) := fun y hy => by
        simpa using local_bound_pow hC (derivation_frame_base_change hC hV X b hb w hφ y hy) i
      rw [hV.absolute_value_compatibility_18 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (h_loc_11950 y).2 _ hy
      have h_lt_654 : frame_place_condition X b N y :=
        ⟨hy0, i0, ist_101, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have height_cons_one_le_sum := h0 y h_lt_654 (by rw [hyv]; exact hl'.2)
      have hφ1 : y.finrank_le_sum_local_contributions 1 φ := by
        have := hC.field_extension_condition_31 k K y φ (regular_of_not_mem_branch_range hC hV X b hb w hφ y hy hl'.2)
        simpa [height_cons_one_le_sum] using this
      have h_loc_11417 := local_contribution_bound hC hV X b hb w y hy0
      obtain ⟨-, -, -, h_le_5319, -⟩ := (h_loc_11950 y).2 _ hy
      rw [h_le_5319 hl'.2, mul_zero] at h_loc_11417
      have h_loc_9372 : y.finrank_le_sum_local_contributions 1 ψ := by simpa using place_bound_const_mul hC hφ1 h_loc_11417
      apply place_val_zero hC
      refine place_order_antitone (local_bound_pow hC h_loc_9372 i) ?_
      omega
    · rw [Fintype.card_coe]
      have h_loc_9509 : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := h_arg_12160
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have h_loc_1143 : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.extend_atlas_at_index k K X s b hb w φ hφ i
    have h_loc_13864 : aeval (AdjoinSimple.gen k X.x) (trdeg_of_independent_coordinate_polynomials X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← h_loc_13864, h_le_5602 i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.exists_lift_of_jacobian_ne_zero k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [h_loc_1143 (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have h_ne_zero_999 : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at h_ne_zero_999
  rcases mul_eq_zero.mp h_ne_zero_999 with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [exists_real_invertible_intertwiner] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply trace_bound_of_entry_bounds
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end witt_growth_condition

end subfield_absolute_value_1

theorem subfield_absolute_value_1 : global_height_condition_1 := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, h_loc_11950⟩ := hV.relation_of_nonmembership base_field K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | frame_place_condition X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : Place_1 base_field K |
          y.finrank_le_sum_local_contributions 1 (X.x - algebraMap base_field K (b i + ((l : ℕ) : base_field) * (b j - b i)))} := by
      rintro Q ⟨h_ne_zero_368, i, j, l, hl, wed_100⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.field_extension_condition_31 base_field K Q X.x h_ne_zero_368
      rw [wed_100] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : Place_1 base_field K | frame_place_condition X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → base_field) := fun Q i => Q.1.val (f i)
    have hlo_136 : Submodule.span base_field (Set.range v) = ⊤ := by
      by_contra eva_108
      obtain ⟨ℓ, hℓ, is_unit_of_matrix_base_change⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr eva_108) inferInstance
      let c : Fin r → base_field := fun i => ℓ fun j => if i = j then 1 else 0
      have h_le_4752 : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [h_le_4752 u]
        simp [hc0]
      have house_zero_2 : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span base_field (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [is_unit_of_matrix_base_change, Submodule.mem_bot, h_le_4752] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with h_loc_3056
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have com_102 : ∀ Q : Place_1 base_field K, frame_place_condition X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.finrank_le_sum_local_contributions 1 (X.x - algebraMap base_field K (Q.val X.x)) := hC.field_extension_condition_31 base_field K Q X.x hQ.1
        have hsum : Q.finrank_le_sum_local_contributions 1 (φ - algebraMap base_field K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap base_field K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap base_field K (c i) * (f i - algebraMap base_field K (Q.val (f i))) := by
            simp [h_loc_3056, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply subfield_absolute_value_1.local_bound_sum hC
          intro i _
          have := subfield_absolute_value_1.place_bound_const_mul hC (subfield_absolute_value_1.constant_regular_at_place hC Q (c i))
            (hC.field_extension_condition_31 base_field K Q (f i) (subfield_absolute_value_1.regular_of_not_mem_branch_range hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [subfield_absolute_value_1.transfer_of_surjective_reindexing hC hsum]
        have := house_zero_2 ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have h_le_170 := subfield_absolute_value_1.frobenius_lift_approximation hC hV X b hb N₀ N w hN₀ hN hφ com_102
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c h_le_170))
    obtain ⟨B, h_subset_80, h_arg_2178, h_linIndep_55⟩ := exists_linearIndependent base_field (Set.range v)
    let β := Basis.mk h_linIndep_55 (by rw [Subtype.range_coe, h_arg_2178, hlo_136])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun base_field (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => h_subset_80 (e.symm j).2
    choose Q h_loc_18077 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent base_field (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → base_field) := by
        funext j i
        rw [← h_loc_18077 j]
        rfl
      rw [this]
      exact h_linIndep_55.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
