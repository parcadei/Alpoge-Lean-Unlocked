module
public import P.MajorantIterateMono_M79099
public import P.CompareCompatibleMatrixImages_M68711
public import P.ResidueCongrMul_M15138
public import P.AlgOfSizeMono_M13364

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace has_absolute_value_bound
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

section CommonModulusApproximation_1
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem alg_of_size_mono {x : R} {a b : ℕ} (h : a ≤ b) (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem zero_alg_of_size {s : ℕ} (hs : 1 ≤ s) : Alg_102 s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end CommonModulusApproximation_1

section Values
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem place_val_zero : z.val 0 = 0 := by rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

theorem val_100 : z.val 1 = 1 := by rw [val_eq_hom_of_mem z (one_mem _)]; exact map_one z.φ

theorem has_value_at_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (add_mem ha hb), ← map_add]; rfl

theorem residue_congr_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (mul_mem ha hb), ← map_mul]; rfl

theorem map_inv_of_mem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, place_val_zero, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← residue_congr_mul z ha ha', mul_inv_cancel₀ h0, val_100]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem finite_place_one_add_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section valuation_extension_condition_2
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F) (w : FinitePlace F)

open Classical in
def local_field_transform (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def normalized_field_element (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem local_transform_eq_self_or_inv (u : K) : local_field_transform z w u = u ∨ local_field_transform z w u = u⁻¹ := by
  unfold local_field_transform; split_ifs <;> simp

theorem eq_self_or_one_add (v : K) : normalized_field_element z w v = v ∨ normalized_field_element z w v = 1 + v := by
  unfold normalized_field_element; split_ifs <;> simp

theorem valuation_transform_le_one {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (local_field_transform z w u)) ≤ 1 := by
  unfold local_field_transform
  split_ifs with h
  · exact h
  · rw [map_inv_of_mem z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem valuation_adjustment_eq_one {v : K} (wed_100 : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (normalized_field_element z w v)) = 1 := by
  unfold normalized_field_element
  split_ifs with h1
  · exact h1
  · rw [has_value_at_add z (one_mem _) wed_100, val_100]; exact finite_place_one_add_eq_one w (lt_of_le_of_ne h h1)

theorem derivation_adjustment_eq {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (normalized_field_element z w v) = D v := by
  unfold normalized_field_element; split_ifs <;> simp

end valuation_extension_condition_2

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem homogeneous_chart_data_mono (hΦ : Φ.homogeneous_chart_data g c U T) {g' : ℕ} (h : g ≤ g') : Φ.homogeneous_chart_data g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => alg_of_size_mono h (abv_100 j),
    fun l => ⟨alg_of_size_mono h (h7 l).1, fun i => alg_of_size_mono h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem scale_error_le_fourth_pow (hΦ : Φ.homogeneous_chart_data g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra eva_108
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg eva_108] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem tuple_card_mul_le (hΦ : Φ.homogeneous_chart_data g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem algebra_map_mem_gen (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end has_absolute_value_bound

open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

open has_absolute_value_bound in
theorem absolute_value_bound_27 : has_absolute_value_bound := by
  intro G G' blo_104 hT hP h_le_986 h_le_5373 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard h_mem_2368 hcodim
    F _ _ z hz V hV
  classical
  have hG : Num_100 G := blo_104.1
  let E : FinitelyIndexedField := valuation_tuple_compatibility.chart_indexed_field hΦ
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hT.1.1
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.2.1
  have h_loc_4808 : Pol_100.integral_extension_condition_1 G := hT.1.2.2.2.2.2.2.2.1
  have h_loc_11784 : quot_of_size_height_bound G := hT.2.2.2.2.2.1
  have h_loc_6168 := tuple_card_mul_le hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := scale_error_le_fourth_pow hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_le_6924 : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => iterate_le_majorant blo_104 (by omega) g
  have gen_le_of_range_subset : ∀ i, g ≤ G^[i] g := fun i => (add_le_iterate_succ_of_le_iterate_2 hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => maj_100 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, Alg_102 s (combine_selected_coordinates c U ξ T) a → Alg_102 (G s) (combine_selected_coordinates c U ξ T) a⁻¹ :=
    fun ha => (h_mem_1466 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, Alg_102 s (combine_selected_coordinates c U ξ T) a → Alg_102 s (combine_selected_coordinates c U ξ T) a' →
      Alg_102 (G s) (combine_selected_coordinates c U ξ T) (a * a') := fun ha ha' => (h_mem_1466 E _ _ _ ha ha').2.1
  have log_height_add_le_of_finrank_le : ∀ {s : ℕ} {a a' : K}, Alg_102 s (combine_selected_coordinates c U ξ T) a → Alg_102 s (combine_selected_coordinates c U ξ T) a' →
      Alg_102 (G s) (combine_selected_coordinates c U ξ T) (a + a') := fun ha ha' => (h_mem_1466 E _ _ _ ha ha').1
  have bounded_field_representation_one : ∀ {s : ℕ}, 1 ≤ s → Alg_102 (G s) (combine_selected_coordinates c U ξ T) 1 := fun hs => by
    have := (h_mem_1466 E _ _ _ (zero_alg_of_size hs) (zero_alg_of_size hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, Alg_102 s (combine_selected_coordinates c U ξ T) v →
      Alg_102 (G s) (combine_selected_coordinates c U ξ T) (Φ.D i v) := by
    intro s hs i v wed_100
    refine h_loc_4808 E s ((Φ.D i).restrictScalars ℚ) v ⟨h_loc_6168.trans hs, h_loc_6168.trans hs, ?_⟩ wed_100
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show Alg_102 s (combine_selected_coordinates c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact zero_alg_of_size (hg1.trans hs)
    · show Alg_102 s (combine_selected_coordinates c U ξ T) (Φ.D i (ξ l))
      exact alg_of_size_mono hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → Alg_102 (G^[i] g) (combine_selected_coordinates c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (alg_of_size_mono (h_le_6924 hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (alg_of_size_mono (gen_le_of_range_subset 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have polynomial_criterion_of_level_bounds : ∀ i, Alg_102 g (combine_selected_coordinates c U ξ T) (t i) := h_mem_2368
  have h_loc_805 : ∀ i, Alg_102 (G g) (combine_selected_coordinates c U ξ T) (t i)⁻¹ := fun i => hinv (polynomial_criterion_of_level_bounds i)
  have hqs : ∀ i i0, Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (alg_of_size_mono (gen_le_of_range_subset 1) (polynomial_criterion_of_level_bounds i)) (h_loc_805 i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (polynomial_criterion_of_level_bounds i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (h_loc_805 i)
  obtain ⟨S0, h_arg_83, hS0⟩ := MonomialCount.exists_finset_cover_bounded_algebraic_elements hG (combine_selected_coordinates c U ξ T) hΦ.2.2.2.2.1 (G g)
    (h_loc_6168.trans (lt_prime_power_window_2 hG g).le)
  let S' := S0.filter fun u => Alg_102 (G g) (combine_selected_coordinates c U ξ T) u
  have h_loc_5986 : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans h_arg_83
  have hus : ∀ p : S', Alg_102 (G g) (combine_selected_coordinates c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (local_field_transform z w p.1) := fun w p => by
    rcases local_transform_eq_self_or_inv z w p.1 with h | h <;> rw [h]
    · exact alg_of_size_mono (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), Alg_102 (G^[4] g) (combine_selected_coordinates c U ξ T) (normalized_field_element z w (local_field_transform z w p.1)) :=
    fun w p => by
    rcases eq_self_or_one_add z w (local_field_transform z w p.1) with h | h <;> rw [h]
    · exact alg_of_size_mono (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine log_height_add_le_of_finrank_le ?_ (alg_of_size_mono (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact bounded_field_representation_one (le_trans hg1 (gen_le_of_range_subset 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), Alg_102 (G^[3] g) (combine_selected_coordinates c U ξ T) (Φ.D i (local_field_transform z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (gen_le_of_range_subset 2) i (hps w p)
  have projection_intertwines_matrix : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), local_field_transform z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have eval2_smul_of_is_homogeneous : ∀ w (p : S'), normalized_field_element z w (local_field_transform z w p.1) ∈ z.A ∧
      (normalized_field_element z w (local_field_transform z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (local_field_transform z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have h_le_3621 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (add_mul_le_iterate hG ((add_le_iterate_succ_of_le_iterate_2 hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have h_le_8085 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let automorphy_factor_pow_ne_zero_and_continuous : Option {β : K × Fin Φ.n // Alg_102 g2 (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let valuation_ideal_data_of_condition : Option {β : K × Fin Φ.n // Alg_102 g2 (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // Alg_102 g2 (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : Alg_102 g2 (combine_selected_coordinates c U ξ T) (normalized_field_element z w (local_field_transform z w p.1.1)) ∧
        Φ.D p.2 (normalized_field_element z w (local_field_transform z w p.1.1)) ≠ 0 then
      some ⟨(normalized_field_element z w (local_field_transform z w p.1.1), p.2), h⟩ else none
  let h_finite_7 : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have h_exists_35 : ∀ w, ∃ β ∈ h_finite_7 w, ∀ β' ∈ h_finite_7 w, w (automorphy_factor_pow_ne_zero_and_continuous β') ≤ w (automorphy_factor_pow_ne_zero_and_continuous β) := fun w =>
    Finset.exists_max_image (h_finite_7 w) (fun β => w (automorphy_factor_pow_ne_zero_and_continuous β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose h_arg_4939 h_arg_9002 hbmax using h_exists_35
  let μ : FinitePlace F → ℝ := fun w => w (automorphy_factor_pow_ne_zero_and_continuous (h_arg_4939 w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [automorphy_factor_pow_ne_zero_and_continuous] using this
  have h_loc_8975 : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (local_field_transform z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (local_field_transform z w p.1.1) = 0
    · rw [hD0, place_val_zero, map_zero]; exact zero_le_one.trans (hμ1 w)
    have h_loc_17076 : Φ.D p.2 (normalized_field_element z w (local_field_transform z w p.1.1)) ≠ 0 := by rw [derivation_adjustment_eq]; exact hD0
    have log_height_le_of_size_bound : Alg_102 g2 (combine_selected_coordinates c U ξ T) (normalized_field_element z w (local_field_transform z w p.1.1)) :=
      alg_of_size_mono h_le_8085 (hss w p.1)
    have hc : cand w p = some ⟨(normalized_field_element z w (local_field_transform z w p.1.1), p.2), log_height_le_of_size_bound, h_loc_17076⟩ := dif_pos ⟨log_height_le_of_size_bound, h_loc_17076⟩
    have hm : cand w p ∈ h_finite_7 w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (local_field_transform z w p.1.1))) =
      w (z.val (Φ.D p.2 (normalized_field_element z w (local_field_transform z w p.1.1)) / normalized_field_element z w (local_field_transform z w p.1.1)))
    rw [derivation_adjustment_eq, div_eq_mul_inv, residue_congr_mul z (hdm w p.1 p.2) (eval2_smul_of_is_homogeneous w p.1).2, map_inv_of_mem z (eval2_smul_of_is_homogeneous w p.1).1 (eval2_smul_of_is_homogeneous w p.1).2,
      map_mul, map_inv₀, valuation_adjustment_eq_one z w (hvm w p.1)
        (valuation_transform_le_one z w (projection_intertwines_matrix p.1).1 (projection_intertwines_matrix p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ h_finite_7 w, ∀ i, w (valuation_ideal_data_of_condition β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [valuation_ideal_data_of_condition]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact valuation_adjustment_eq_one z w (hvm w p.1) (valuation_transform_le_one z w (projection_intertwines_matrix p.1).1 (projection_intertwines_matrix p.1).2)
    · simp [valuation_ideal_data_of_condition]
  let exists_approximation_of_norm_lt : FinitePlace F → Option {β : K × Fin Φ.n // Alg_102 g2 (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then h_arg_4939 w else none
  have hframe : w_arith.V.adelic_height automorphy_factor_pow_ne_zero_and_continuous valuation_ideal_data_of_condition (fun _ => none) exists_approximation_of_norm_lt = ∑ w ∈ V, Real.log (μ w) := by
    unfold w_arith.V.adelic_height
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (automorphy_factor_pow_ne_zero_and_continuous none)) = 0 := by simp [automorphy_factor_pow_ne_zero_and_continuous]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [exists_approximation_of_norm_lt, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (h_arg_4939 w) (h_arg_9002 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [exists_approximation_of_norm_lt, hV', automorphy_factor_pow_ne_zero_and_continuous, valuation_ideal_data_of_condition]
  have h_loc_9765 : point_preserves_bounded_nonvanishing (G g2) (combine_selected_coordinates c U ξ T) z := fun a ha =>
    hz a (alg_of_size_mono ((hG.1 h_le_3621).trans ((it 8).le.trans (h_le_6924 (by omega)))) ha)
  have h_loc_21540 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.system_height G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact h_le_986 g2 γ k c r ι ρ hρ ω K o ξ Φ U T (homogeneous_chart_data_mono hΦ (le_trans (gen_le_of_range_subset 4) h_le_8085)) F z h_loc_9765
      (fun _ => none) exists_approximation_of_norm_lt
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, Alg_102 g (combine_selected_coordinates c U ξ T) (c' j) := fun j => valuation_tuple_compatibility.alg_of_size_of_bounded_root hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, Bounded_1 (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq tan_101
    have hQ : Quo_100 (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : Alg_102 (G (G (G^[6] g))) (combine_selected_coordinates c U ξ T) (aeval c' q) :=
      (h_loc_22492 E _ γ).1 c' (aeval c' q) (fun j => alg_of_size_mono ((gen_le_of_range_subset 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (alg_of_size_mono (h_le_6924 (by omega)) hqs)).2 tan_101
  obtain ⟨ν, h_loc_14326, h_loc_23427, h_arg_9273⟩ := AbsoluteHeight.bounded_denominator_specialization hG h_loc_11784 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have h_loc_5752 : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (h_loc_14326 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, mul_vec_mem_kernel⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le mul_vec_mem_kernel) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let period_form_pairing : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (local_field_transform z w p.1.1))
    have h_le_8377 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have h_le_377 : G^[4] g + G^[4] g ≤ G^[5] g := (add_mul_le_iterate hG le_rfl le_rfl).1
      have h_le_5644 : G^[4] g * G^[4] g ≤ G^[5] g := (add_mul_le_iterate hG le_rfl le_rfl).2
      have abv_100 : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (add_mul_le_iterate hG h_le_377 h_le_5644).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_loc_5986 (hn.trans (gen_le_of_range_subset 4))
      have := gen_le_of_range_subset 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have h_loc_3383 : E.Inv_100 (G^[6] g) period_form_pairing := by
      refine ⟨h_loc_6168.trans (gen_le_of_range_subset 6), h_le_8377, ?_⟩
      rintro (l | i | p)
      · exact alg_of_size_mono (mono (by omega)) (hxs l)
      · exact alg_of_size_mono (mono (by omega)) (hqs i i0)
      · exact alg_of_size_mono (mono (by omega)) (hds w p.1 p.2)
    have h_loc_6766 : E.Inv_100 (G^[6] g) c' :=
      ⟨h_loc_6168.trans (gen_le_of_range_subset 6), hγ.trans (gen_le_of_range_subset 6), fun j => alg_of_size_mono (gen_le_of_range_subset 6) (hcs j)⟩
    have h_loc_16034 : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, period_form_pairing i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O h_mem_1318 h_mem_1530
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => h_mem_1318 _ (algebra_map_mem_gen hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => h_mem_1530 (Sum.inl l)
      have exc_101 : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have height_cons_one_le_sum : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero exc_101), inv_inv] at h1
      have h_loc_25075 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_1530 (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) height_cons_one_le_sum
      obtain ⟨u, i, hu, h_mem_540, h_mem_2209, hD⟩ :=
        h_le_5373 g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard h_mem_2368 hcodim O hk hx h_loc_25075
      have h_subset_95 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have h_mem_1263 : Φ.D i (local_field_transform z w u) ∈ O := h_mem_1530 (Sum.inr (Sum.inr (⟨u, h_subset_95⟩, i)))
      apply hD
      rcases local_transform_eq_self_or_inv z w u with h | h <;> rw [h] at h_mem_1263
      · exact h_mem_1263
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem h_mem_540 2)) h_mem_1263
    have h_le_3061 : ∀ j, w (z.val (period_form_pairing j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, residue_congr_mul z (ht i) (hti i0), map_inv_of_mem z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (mul_vec_mem_kernel i) (apply_nonneg w _)
      · exact h_loc_8975 w p
    have h_loc_11577 : point_preserves_bounded_nonvanishing (G (G^[6] g)) E.y z := fun a ha =>
      hz a (alg_of_size_mono ((it 6).le.trans (h_le_6924 (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' period_form_pairing (t i0)⁻¹ h_loc_6766 h_loc_3383
      (alg_of_size_mono (mono (by omega : 1 ≤ 6)) (h_loc_805 i0)) h_loc_16034 F z h_loc_11577 w.1 (μ w) (ν w.1)
      (hμ1 w) (h_loc_14326 _) h_le_3061 (fun a ha hA => h_loc_23427 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have h_loc_13710 : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← map_inv_of_mem z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) h_loc_13710
      _ = _ := by
          rw [Real.log_mul (by linarith [h_loc_14326 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h_loc_5752
  have h_le_4925 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := h_arg_9273 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h_loc_14326 _))
    linarith
  have polynomial_data_11 : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (add_mul_le_iterate hG polynomial_data_11.le (hγ.trans (gen_le_of_range_subset 7))).1
    exact (iterate_mono_of_prime_power_window hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have h_le_7228 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have h_le_2013 : G g2 ≤ G^[9] g := (hG.1 h_le_3621).trans (it 8).le
    have h_le_461 : G (G^[6] g) ≤ G^[9] g := polynomial_data_11.le.trans (mono (by omega))
    have height_bound_prod := (add_mul_le_iterate hG h_le_461 h_le_2013).2
    exact (add_mul_le_iterate hG (height_bound_prod.trans (mono (by omega))) hC).1.trans (h_le_6924 (by omega))
  have h_le_1831 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have h_mem_12 : g ≤ g + finrank ℚ F := by omega
    have h_loc_20489 : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (add_le_iterate_succ_of_le_iterate_2 hG (g + finrank ℚ F) i).trans' (by omega)
    have h_loc_18780 := (add_mul_le_iterate hG (hC.trans (iterate_mono_of_prime_power_window hG 11 h_mem_12)) (h_loc_20489 11)).2
    have hs := (add_mul_le_iterate hG (h_le_3621.trans (iterate_mono_of_prime_power_window hG 8 h_mem_12)) (h_loc_20489 8)).1
    have h_le_3485 : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have h_le_2625 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      polynomial_data_11.le.trans (iterate_mono_1 hG (by omega) h_mem_12)
    have h_le_2509 := (add_mul_le_iterate hG h_le_2625 h_le_3485).2
    exact (add_mul_le_iterate hG h_loc_18780 (h_le_2509.trans (maj_100 hG _ (by omega)))).1.trans
      (iterate_le_majorant blo_104 (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold HomogeneousCoefficientSystem.system_height at h_loc_21540 ⊢
  have hmid := add_le_add h_le_4925 (mul_le_mul_of_nonneg_left h_loc_21540 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (parameter_inequality ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast h_le_7228
  · exact_mod_cast h_le_1831

end Corollaries_1.LogCotangent_1
