module
public import P.AlgOfSizeMono_M13364
public import P.ExistsCommonNumberField_M71081
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace is_normalized_abs_val

section Values
variable {K F : Type} [Field K] [Field F]

private lemma residue_congr_mul (z : w_arith.V.FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [w_arith.V.FieldValuedPoint.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma place_val_zero (z : w_arith.V.FieldValuedPoint K F) : z.val 0 = 0 := by
  simp only [w_arith.V.FieldValuedPoint.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma val_aeval_div (z : w_arith.V.FieldValuedPoint K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (h_loc_8439 : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff h_loc_8439, ← residue_congr_mul z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : Bounded_1 g q) :
    Bounded_1 g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma marked_coordinate_relation {g' : ℕ} (hΦ : Φ.homogeneous_chart_data g c U T) (h : g ≤ g') : Φ.homogeneous_chart_data g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => valuation_tuple_compatibility.alg_111 h (abv_100 j),
    fun l => ⟨valuation_tuple_compatibility.alg_111 h (h7 l).1, fun i => valuation_tuple_compatibility.alg_111 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, effective_form_bound_mono h hq, e⟩

private lemma succ_le_genus_of_homogeneous_chart (hΦ : Φ.homogeneous_chart_data g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra eva_108
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg eva_108] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma tuple_card_mul_le (hΦ : Φ.homogeneous_chart_data g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma exists_supported_coefficients {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (finite_of_separating_valuations : F) (hf : finite_of_separating_valuations ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w finite_of_separating_valuations) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / finite_of_separating_valuations)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => finite_of_separating_valuations) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w finite_of_separating_valuations := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim finite_of_separating_valuations d)) := (Set.finite_range _).bddAbove
  have hSM : w finite_of_separating_valuations ≤ ⨆ j : Option ι₀, w (j.elim finite_of_separating_valuations d) := le_ciSup hbdd none
  obtain ⟨j₀, degree_budget⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim finite_of_separating_valuations d))
  cases j₀ with
  | none =>
    change w finite_of_separating_valuations = _ at degree_budget
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← degree_budget]
    linarith
  | some i =>
    change w (d i) = _ at degree_budget
    have h_loc_9470 : 0 < w (d i) := by rw [degree_budget]; exact hS.trans_le hSM
    have has_matrix_derivative_at_ratio : d i ≠ 0 := fun h => by rw [h, map_zero] at h_loc_9470; exact lt_irrefl _ h_loc_9470
    refine ⟨some ⟨i, hP i has_matrix_derivative_at_ratio⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i has_matrix_derivative_at_ratio⟩ : Option {i // P i}).elim 1 fun β => d β.1 / finite_of_separating_valuations)) =
        Real.log (w (d i)) - Real.log (w finite_of_separating_valuations) := by
      rw [Option.elim_some, map_div₀, Real.log_div h_loc_9470.ne' hS.ne']
    rw [hl, ← degree_budget]
    split <;> linarith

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

private lemma homogeneous_coefficient_growth_bound {F : Type} [Field F] [NumberField F] (ω : HomogeneousCoefficientSystem ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.system_height G g₁ c x ≤ ω.system_height G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.filtered_finite_place_log_norm_sum x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold HomogeneousCoefficientSystem.system_height
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma absolute_value_extension_estimate {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := blo_104.1
  have hj : ∀ b, jump_1 G b ≤ G' b := fun b => by simpa using blo_104.2 b
  have h_loc_18270 : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.iterate_le_jump_2 (le_trans (by linarith [hG.thousand_le_majorant b])
      (hG.iterate_le_size_add_mul (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨h_loc_18270 g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.weight_lt_of_boundary_bound g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.lev_100 h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 4 g)
    exact (hG.mat_101 h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (h_loc_18270 g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.le_iterate_of_growth 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.apply_le_iterate_succ (hG.lev_100 ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 5 _)
    exact (hG.mat_101 h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (h_loc_18270 _ 6 (by norm_num))

end is_normalized_abs_val

open is_normalized_abs_val in
theorem normalized_abs_value : is_normalized_abs_val := by
  classical
  intro G G' blo_104 hT h_le_986 h_arg_5325 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb h_mem_1352 s hs hs0 h_loc_1568 F _ _ z hz V hV
  have hG : Num_100 G := blo_104.1
  obtain ⟨finsupp_identity, hB1, submodule_independence, finite_module_eq⟩ := absolute_value_extension_estimate (g := g) blo_104 (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := combine_selected_coordinates c U ξ T
  let E : FinitelyIndexedField := valuation_tuple_compatibility.chart_indexed_field hΦ
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hT.1.1
  have h_loc_4808 : Pol_100.integral_extension_condition_1 G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.iterate_le_size_add_mul h le_rfl
  have hf2 : Alg_102 (G^[2] g) y f := valuation_tuple_compatibility.alg_of_size_normalized_eval hT hG hΦ h_mem_1352 hs
  have h0 : Alg_102 (G g) y 0 := by
    have h := (h_mem_1466 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have map_product_le_add_degree_1 : ∀ i, E.Inv_100 (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := tuple_card_mul_le hΦ
    have hg2 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change Alg_102 _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact valuation_tuple_compatibility.alg_111 (hle (i := 1) (by norm_num)) h0
    · exact valuation_tuple_compatibility.alg_111 hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, Alg_102 (G^[3] g) y (Φ.D i f) := fun i =>
    h_loc_4808 E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (map_product_le_add_degree_1 i) hf2
  have hfi : Alg_102 (G^[3] g) y f⁻¹ := (h_mem_1466 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, Alg_102 (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (h_mem_1466 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have h_loc_20176 : ∀ {a}, Alg_102 (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (valuation_tuple_compatibility.alg_111 finsupp_identity ha)
  have hfA : f ∈ z.A := (h_loc_20176 (valuation_tuple_compatibility.alg_111 (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (h_loc_20176 (valuation_tuple_compatibility.alg_111 (hle (by norm_num)) hf2)).2 hs0
  have h_lt_573 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    val_aeval_div z (h_loc_20176 (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := intermediate_field_condition_13.exists_common_number_field Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => intermediate_field_condition_13.polynomial_vector_field (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    intermediate_field_condition_13.aeval_derivation_transform (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), is_specialization_over k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      intermediate_field_condition_13.homogeneous_coefficient_system_bound_1 hρ Φ hb h_mem_1352 hh hs0 h_loc_1568 L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have h_mem_2368 : ∀ j, Alg_102 (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact valuation_tuple_compatibility.alg_111 (hle (by norm_num)) hf2
    | some i => exact hDf i
  have h_le_1160 : Φ.homogeneous_chart_data (G^[3] g) c U T := marked_coordinate_relation hΦ (hG.le_iterate_of_growth 3 g)
  have coordinate_height_bound_one : point_preserves_bounded_nonvanishing (G (G^[3] g)) y z := fun a ha => hz a (valuation_tuple_compatibility.alg_111 finsupp_identity ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (succ_le_genus_of_homogeneous_chart hΦ).trans (hG.le_iterate_of_growth 3 g)
  have h₁ := h_arg_5325 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_le_1160 b hb h_mem_1352 (Option (Fin Φ.n)) τ hcard h_mem_2368 hcodim
    F z coordinate_height_bound_one V hV
  have h₂ := h_le_986 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_le_1160 F z coordinate_height_bound_one
  have key : ∀ w ∈ V, ∃ bounded_weighted_family_estimate : Option {β : K × Fin Φ.n // Alg_102 (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (bounded_weighted_family_estimate.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (bounded_weighted_family_estimate.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, place_val_zero])
    obtain ⟨c₀, hc₀⟩ := exists_supported_coefficients w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), valuation_tuple_compatibility.alg_111 (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [h_lt_573] using hc₀
  choose! bounded_weighted_family_estimate h_loc_8932 using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then bounded_weighted_family_estimate w else none)).trans ?_)
  · rw [finite_place_label_bound _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert h_loc_8932 w hw
  · have hE := homogeneous_coefficient_growth_bound (g := g) ω hB1 submodule_independence finite_module_eq (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end Corollaries_1.LogCotangent_1
