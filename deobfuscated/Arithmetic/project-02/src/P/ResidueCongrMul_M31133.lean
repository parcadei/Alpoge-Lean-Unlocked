module
public import P.HeightBoundOfDegreewiseEstimate_M56592
public import P.ExistsCommonNumberField_M71081
public import P.FinitePlaceSumLe_M83490

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial

namespace intermediate_field_condition_13

section Values
variable {K F : Type} [Field K] [Field F]

private lemma residue_congr_mul (z : w_arith.V.FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [w_arith.V.FieldValuedPoint.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma val_100 (z : w_arith.V.FieldValuedPoint K F) : z.val 1 = 1 := by
  simp only [w_arith.V.FieldValuedPoint.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma specialization_bound_of_alg_size (z : w_arith.V.FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← val_100 z, ← mul_inv_cancel₀ h0, residue_congr_mul z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma place_val_zero (z : w_arith.V.FieldValuedPoint K F) : z.val 0 = 0 := by
  simp only [w_arith.V.FieldValuedPoint.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma val_nat_cast (z : w_arith.V.FieldValuedPoint K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [w_arith.V.FieldValuedPoint.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma place_aeval {k σ : Type} [Field k] [Algebra k K] (z : w_arith.V.FieldValuedPoint K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have wed_100 : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [w_arith.V.FieldValuedPoint.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, wed_100, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (wed_100 (xA l)).symm)

end Values

private lemma valuation_eval_le_one_3 {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have h_monic_17 : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) h_monic_17

private lemma exists_common_integral_denominator_6 {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := valuation_approximation_property_1.exists_common_denominator_eq_finite_place_prod (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (log_height_nat_cast_le_finrank_mul R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (log_height_nat_cast_le_finrank_mul d).mul (hRS c hc)

private lemma exists_supported_coefficients {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (finite_of_separating_valuations : F) (hf : finite_of_separating_valuations ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w finite_of_separating_valuations) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / finite_of_separating_valuations)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => finite_of_separating_valuations) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w finite_of_separating_valuations := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim finite_of_separating_valuations g)) := (Set.finite_range _).bddAbove
  have hSM : w finite_of_separating_valuations ≤ ⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w finite_of_separating_valuations < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have h_le_8841 : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, degree_budget⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim finite_of_separating_valuations g))
    cases j₀ with
    | none =>
      change w finite_of_separating_valuations = _ at degree_budget
      exact absurd hi (not_lt.2 (h_le_8841.trans degree_budget.ge))
    | some i₀ =>
      change w (g i₀) = _ at degree_budget
      have h_lt_1269 : 0 < ⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g) := hS.trans (hi.trans_le h_le_8841)
      have h_loc_14898 : (⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g)) ≤ w (d i₀) := by rw [← degree_budget]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at degree_budget
        linarith
      have has_matrix_derivative_at_ratio : 0 < w (d i₀) := h_lt_1269.trans_le h_loc_14898
      have eva_108 : w finite_of_separating_valuations ≠ 1 := by
        have h1 := hi.trans_le h_le_8841
        rw [← degree_budget] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w finite_of_separating_valuations ≠ 1 := ⟨(), eva_108⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div has_matrix_derivative_at_ratio.ne' hS.ne']
      have := Real.log_le_log h_lt_1269 h_loc_14898
      linarith
  · push_neg at hc
    have submodule_integrality : (⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations g)) ≤ w finite_of_separating_valuations := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm submodule_integrality hSM]
    linarith

open Classical in
private lemma finite_place_label_bound {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    w_arith.V.adelic_height j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [w_arith.V.adelic_height]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_mem_1890
  apply hw
  simp [hc w h_mem_1890, hj, hu]

end intermediate_field_condition_13

open intermediate_field_condition_13 in
theorem intermediate_field_condition_holds_3 : intermediate_field_condition_13 := by
  classical
  intro h_le_986 h_arg_5325 k _ _ r ι ρ hρ ω K _ _ o ξ Φ commuting_matrix_polynomial_relation b hb h_mem_1352 s hs h_loc_1568
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := exists_common_number_field Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => polynomial_vector_field (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => aeval_derivation_transform (Φ.D i) (hh i) y
  obtain ⟨R, hlo_118, hR⟩ := exists_common_integral_denominator_6
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have h_le_7125 : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have h_loc_23653 : (R : k) ≠ 0 := by exact_mod_cast hlo_118.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), is_specialization_over k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine homogeneous_coefficient_system_bound_1 hρ Φ hb h_mem_1352 hh hs h_loc_1568 L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 h_loc_23653)
  have h₁ := h_arg_5325 k r ι ρ hρ ω K o ξ Φ commuting_matrix_polynomial_relation b hb h_mem_1352 (Option (Fin Φ.n)) τ hcodim
  have h₂ := h_le_986 k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have h_mem_2019 : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := specialization_bound_of_alg_size z hfA h_mem_2019 hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, residue_congr_mul z hRA (hDA i), val_nat_cast]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← residue_congr_mul z hfA h_mem_2019, mul_inv_cancel₀ hs, val_100])
  have h_lt_573 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, residue_congr_mul z (hDA i) h_mem_2019, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, place_val_zero, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(place_aeval z hk hxA _).2]
      refine valuation_eval_le_one_3 w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine valuation_approximation_property_1.finite_place_le_one_of_is_integral w ?_
      exact (h_le_7125 i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := valuation_approximation_property_1.finite_place_le_one_of_is_integral w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := exists_supported_coefficients w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [h_lt_573]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, finite_place_label_bound _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end Corollaries_1.LogCotangent_1
