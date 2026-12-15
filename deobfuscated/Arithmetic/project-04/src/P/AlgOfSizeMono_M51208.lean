module
public import P.DifferentialPointConfiguration_M63776
public import P.AlgebraicMemValuationSubring_M67231
public import P.MemIffIsAlgebraic_M98464
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.EffectiveForm_1 w_arith.V.bombieri_lang_height_hypothesis w_arith.V.bombieri_lang_height_hypothesis.SiegelGeneratorStep w_arith.V.FieldExtensionData MvPolynomial bombieri_lang_height_conjecture_1
open Fintype (card)

namespace derivation_extension_with_size_bound

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

variable {G : ℕ → ℕ} {E : FinitelyIndexedField} {g : ℕ}

theorem alg_of_size_iterate_mono (hG : Num_100 G) {i j : ℕ} {x : E.K} (hx : Alg_102 (G^[i] g) E.y x) (hij : i ≤ j) :
    Alg_102 (G^[j] g) E.y x :=
  alg_111 (hG.iterate_le_size_add_mul hij le_rfl) hx

theorem alg_of_size_add_1 (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a b : E.K} (ha : Alg_102 (G^[i] g) E.y a)
    (hb : Alg_102 (G^[i] g) E.y b) : Alg_102 (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem alg_of_size_mul_2 (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a b : E.K} (ha : Alg_102 (G^[i] g) E.y a)
    (hb : Alg_102 (G^[i] g) E.y b) : Alg_102 (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem alg_of_size_neg (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a : E.K} (ha : Alg_102 (G^[i] g) E.y a) :
    Alg_102 (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem alg_of_size_inv (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a : E.K} (ha : Alg_102 (G^[i] g) E.y a) :
    Alg_102 (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem alg_of_size_sub (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a b : E.K} (ha : Alg_102 (G^[i] g) E.y a)
    (hb : Alg_102 (G^[i] g) E.y b) : Alg_102 (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact alg_of_size_add_1 hA (alg_of_size_iterate_mono hG ha (Nat.le_succ i)) (alg_of_size_neg hA hb)

theorem algebraic_size_div (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) {i : ℕ} {a b : E.K} (ha : Alg_102 (G^[i] g) E.y a)
    (hb : Alg_102 (G^[i] g) E.y b) : Alg_102 (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact alg_of_size_mul_2 hA (alg_of_size_iterate_mono hG ha (Nat.le_succ i)) (alg_of_size_inv hA hb)

theorem zpow_eq_pow_div_pow {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem prod_map_bind_replicate {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_bind_replicate_le {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem mem_of_mem_bind_replicate {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem alg_of_size_weighted_product (hG : Num_100 G) (h_loc_22492 : Pol_100.is_adapted_family G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : Alg_102 (G^[i] g) E.y a) (h1 : Alg_102 (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, Alg_102 (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    Alg_102 (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, Alg_102 (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have h_le_663 : R.card * G g ≤ G^[2] g := hG.mat_101 (i := 1) hR le_rfl
  have height_bound_prod : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      Bounded_1 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine effective_form_bound_mono h_le_663 (bounded_finset_prod R _ fun β hβ => effective_form_bound_mono ?_ (bounded_pow_1 (degree_coeff_bound_variable (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 2 g; omega
    exact (hG.lev_100 h2 le_rfl).trans (hG.iterate_le_size_add_mul hi le_rfl)
  have hnum : Bounded_1 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    effective_form_bound_mono h3 (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable none) (height_bound_prod _ hpos))
  have hden : Bounded_1 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    effective_form_bound_mono ((Nat.le_add_left _ 1).trans h3) (height_bound_prod _ hneg)
  have h_loc_14399 : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have analytic_compatibility_1 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (h_loc_22492 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [analytic_compatibility_1]
    exact h_loc_14399
  · rw [analytic_compatibility_1, map_mul, analytic_compatibility_1, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem valuation_prod_transform (s : Multiset M)
    (h_loc_19040 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (valued_field_transform O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => h_loc_19040 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [valued_transform_eq_difference h, valuation_sub_eq_of_sub_lt h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [valued_transform_eq_parameter h, valuation_sub_eq_of_le_of_not_lt (h_loc_19040 a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem eq_one_of_avoiding_powers {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (eva_108 : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (eva_108 k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (eva_108 (k + 1) k.succ_pos (by omega)).2

theorem algebraic_size_of_prime_power_window (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) (hRoot : alg_size_bound_of_polynomial_root G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : Alg_102 (G^[1] g) E.y 0) (h1 : Alg_102 (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (pairing_sub_left : Alg_102 (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, Alg_102 (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (h_loc_22556 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have pairing_neg_left : Alg_102 (G^[5] g) E.y (-f) := alg_of_size_neg hA pairing_sub_left
  have hrs : Alg_102 (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.le_iterate_of_growth 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact h_loc_22556.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using alg_of_size_iterate_mono hG h1 (by norm_num : 1 ≤ 5)
      · simpa using pairing_neg_left
      · simpa using alg_of_size_iterate_mono hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (alg_of_size_iterate_mono hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (alg_of_size_inv hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end derivation_extension_with_size_bound

open derivation_extension_with_size_bound

theorem absolute_height_condition_holds_1 : absolute_value_bound_of_lift_and_contraction := by
  intro dual G G' hL h_loc_2020 global_valuation_condition_holds_1 hRoot factor E _ O g γ _ c hc trace_bound_of_entry_bounds strict D hD
  classical
  obtain ⟨hA, h_loc_22492, -⟩ := h_loc_2020
  have hG : Num_100 G := hL.1
  let K₀ : IntermediateField ℚ E.K := intermediate_field_transform (gen (c ∘ some))
  have : IsAlgClosed K₀ := is_alg_closed_intermediate_closure _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : Alg_102 g E.y (c none) := hc.2.2 none
  have h0 : Alg_102 (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : Alg_102 (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => trace_bound_of_entry_bounds (mem_iff_is_algebraic.1 h)
  obtain ⟨DerivationPlaceConditions, h_ne_zero_76, h_arg_5407⟩ := exists_derivation_apply_eq_one dual K₀ fun h => hxK (algebraic_mem_valuation_subring_1 K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ Alg_102 (G^[1] g) E.y z}.Finite :=
    (global_valuation_condition_holds_1 E (G g) (hτ.trans (hG.le_iterate_of_growth 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨h_arg_13978, h_arg_8273⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have h_le_4695 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ h_arg_13978)
  obtain ⟨b, h_le_7069, hbs, analytic_polynomial_condition_of_special_linear, h_arg_12490⟩ : ∃ b ∈ K₀, Alg_102 (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, Alg_102 (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, Alg_102 (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, hlo_158, hzs, bounded_specialize_integer_variables⟩ := hex
      refine ⟨z, hlo_158, hzs, fun h => h_le_4695 ?_, Or.inl bounded_specialize_integer_variables⟩
      rw [← bounded_specialize_integer_variables, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, alg_of_size_iterate_mono hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', h_loc_12066, h_le_1988⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • DerivationPlaceConditions, fun z hz => by simp [h_ne_zero_76 z hz],
      by simp [h_arg_5407]⟩
  rw [← h_loc_12066 a₀ h_arg_13978, ← h_loc_12066 b h_le_7069] at h_le_1988
  have h_le_4392 : ∀ z ∈ K₀, Alg_102 (G^[9] g) E.y z → log_derivative_valuation_condition O strict D' z := by
    intro z hz hzs
    unfold log_derivative_valuation_condition
    rw [h_loc_12066 z hz]
    exact hD z (mem_iff_is_algebraic.1 hz) (alg_111 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => h_loc_12066 z (le_field_extension _ hz), fun f hf pairing_sub_left => ?_⟩
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · subst eq_zero_of_rat_mul_integral
    simp [log_derivative_valuation_condition]
  obtain ⟨a, R, n, hfac, h_arg_2437, is_unit_of_invertible_change, haK, hRK⟩ := factor E g γ c f hc hf eq_zero_of_rat_mul_integral pairing_sub_left
  have h_mem_2079 : a ∈ K₀ := mem_iff_is_algebraic.2 haK
  have h_mem_2283 : ∀ β ∈ R, β ∈ K₀ := fun β hβ => mem_iff_is_algebraic.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by rw [hfac, zero_mul])
  have h_mem_271 : ∀ β ∈ R, Alg_102 (G^[3] g) E.y (a₀ - β) := fun β hβ => alg_of_size_sub hG hA h_arg_8273 (h_arg_2437.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim mem_of_mem_bind_replicate mem_of_mem_bind_replicate
  have height_bound_prod : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [prod_map_bind_replicate, prod_map_bind_replicate]
  have h_le_5228 : Multiset.card P ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.mat_101 (i := 1) h_arg_2437.1 le_rfl)
  have h_le_1877 : Multiset.card Q ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.mat_101 (i := 1) h_arg_2437.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [height_bound_prod, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => zpow_eq_pow_div_pow _ _
  have h_loc_19040 : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨h_mem_2283 β (hPR β hβ), h_arg_2437.2 β (hPR β hβ)⟩
  have h_le_6114 : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_loc_19040 β (Multiset.mem_add.2 (Or.inl hβ))
  have h_le_2579 : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_loc_19040 β (Multiset.mem_add.2 (Or.inr hβ))
  have h_mem_2211 : ∀ β ∈ R, valued_field_transform O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold valued_field_transform
    split_ifs
    · exact sub_mem h_arg_13978 (h_mem_2283 β hβ)
    · exact h_le_7069
  have h_mem_1471 : a * (P.map (valued_field_transform O (c none) a₀ b)).prod / (Q.map (valued_field_transform O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [height_bound_prod]
    exact div_mem (mul_mem h_mem_2079 (prod_mem fun β hβ => pow_mem (h_mem_2211 β hβ) _))
      (prod_mem fun β hβ => pow_mem (h_mem_2211 β hβ) _)
  have h_loc_24372 : Alg_102 (G^[8] g) E.y
      (a * (P.map (valued_field_transform O (c none) a₀ b)).prod / (Q.map (valued_field_transform O (c none) a₀ b)).prod) := by
    rw [height_bound_prod]
    refine alg_of_size_weighted_product hG h_loc_22492 (i := 7) (by norm_num) a _ R n (alg_of_size_iterate_mono (i := 1) hG is_unit_of_invertible_change (by norm_num))
      (alg_of_size_iterate_mono hG h1 (by norm_num)) (fun β hβ => ⟨?_, valued_field_transform_ne_zero analytic_polynomial_condition_of_special_linear β⟩) h_arg_2437.1 hn
    unfold valued_field_transform
    split_ifs
    · exact alg_of_size_iterate_mono hG (h_mem_271 β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine valuation_comparison_of_shift strict D' analytic_polynomial_condition_of_special_linear ha0 h_le_1988 (fun β hβ => hxa β (h_mem_2283 β (hPR β hβ))) h_loc_19040
    (fun β hβ => h_le_4392 _ (div_mem (sub_mem h_arg_13978 (h_mem_2283 β (hPR β hβ))) h_le_7069)
      (algebraic_size_div hG hA (alg_of_size_iterate_mono hG (h_mem_271 β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (h_le_4392 _ h_mem_1471 (alg_of_size_iterate_mono hG h_loc_24372 (by norm_num)))
  · intro β hβ heq
    rcases h_arg_12490 with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_le_4695]
    · exact absurd heq (hnone _ (sub_mem h_arg_13978 (h_mem_2283 β (hPR β hβ)))
        (alg_of_size_iterate_mono hG (h_mem_271 β (hPR β hβ)) (by norm_num)))
  · rcases h_arg_12490 with hvb | ⟨rfl, hnone⟩
    · have wed_100 : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (valued_field_transform O (c none) a₀ b)).prod /
            (Q.map (valued_field_transform O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_transform_1 hvb _ h_le_6114, valuation_prod_transform_1 hvb _ h_le_2579]
      exact fun h => wed_100 ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := valuation_prod_transform P h_le_6114
      obtain ⟨m₂, hm₂, hn₂⟩ := valuation_prod_transform Q h_le_2579
      have h_le_3994 : O.valuation (Q.map (valued_field_transform O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, h_loc_23187⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact valued_field_transform_ne_zero one_ne_zero β h_loc_23187
      have h_le_1065 : Alg_102 (G^[4] g) E.y
          (a * (P.map (valued_field_transform O (c none) a₀ 1)).prod / (Q.map (valued_field_transform O (c none) a₀ 1)).prod) := by
        rw [height_bound_prod]
        refine alg_of_size_weighted_product hG h_loc_22492 (i := 3) le_rfl a _ R n (alg_of_size_iterate_mono (i := 1) hG is_unit_of_invertible_change (by norm_num))
          (alg_of_size_iterate_mono hG h1 (by norm_num)) (fun β hβ => ⟨?_, valued_field_transform_ne_zero one_ne_zero β⟩) h_arg_2437.1 hn
        unfold valued_field_transform
        split_ifs
        · exact h_mem_271 β hβ
        · exact alg_of_size_iterate_mono hG h1 (by norm_num)
      refine eq_one_of_avoiding_powers (B := G^[2] g) h_le_4695 (hm₁.trans h_le_5228) (hm₂.trans h_le_1877) ?_
        fun k hk h_loc_22556 => algebraic_size_of_prime_power_window hG hA hRoot O K₀ hτ h0 h1 h_mem_1471 h_le_1065 hnone k hk h_loc_22556
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero h_le_3994 (pow_ne_zero _ h_le_4695))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_le_3994, mul_assoc, hv1, mul_comm]

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
