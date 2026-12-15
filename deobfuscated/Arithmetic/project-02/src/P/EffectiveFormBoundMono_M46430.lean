import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open NumberField Module Real w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

section CommonModulusApproximation_1

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private lemma self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma iterate_mono_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact self_le_of_prime_power_window_1 hG _)

private lemma alg_of_size_derivation_height {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {n : ℕ} (Y : Mie_100 n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : Alg_102 g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, Alg_102 g Y.τ (u l)) :
    Alg_102 (G^[4] g) Y.τ (derivation_height Y.D u) := by
  let B : FinitelyIndexedField := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨h_mem_1466, h_loc_22492, -, -, -, -, -, h_loc_4808, -⟩ := hL
  have hg1 : g ≤ G g := self_le_of_prime_power_window_1 hG g
  have hg2 : G g ≤ G (G g) := self_le_of_prime_power_window_1 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := self_le_of_prime_power_window_1 hG _
  have h_loc_200 := h_mem_1466 B g x₀ x₀ hx₀ hx₀
  have bounded_field_representation_one : Alg_102 (G g) Y.τ ((1 : ℤ) : Y.K) := h_loc_200.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have house_zero_2 : Alg_102 (G g) Y.τ ((0 : ℤ) : Y.K) := h_loc_200.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at bounded_field_representation_one
  rw [Int.cast_zero] at house_zero_2
  have extended_function_family : ∀ a, B.Inv_100 (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show Alg_102 (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [bounded_field_representation_one, house_zero_2]⟩
  have h_loc_576 : ∀ a i, Alg_102 (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : Alg_102 (G (G g)) Y.τ (Y.D a (u i)) :=
      h_loc_4808 B (G g) (Y.D a) (u i) (extended_function_family a) (alg_111 hg1 (hu i))
    have hinv : Alg_102 (G (G g)) Y.τ (u i)⁻¹ :=
      alg_111 hg2 (h_mem_1466 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_1466 B (G (G g)) _ _ hd hinv).2.1
  exact (h_loc_22492 B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => h_loc_576 a i)

end CommonModulusApproximation_1

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma val_eq_apply_of_mem (z : AbsoluteValueExtensionPoint K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AbsoluteValueExtensionPoint.val, h]

private lemma val_add_of_mem (z : AbsoluteValueExtensionPoint K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_apply_of_mem z (z.A.add_mem hx hy), val_eq_apply_of_mem z hx, val_eq_apply_of_mem z hy, ← map_add]
  rfl

private lemma val_mul_of_mem (z : AbsoluteValueExtensionPoint K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_apply_of_mem z (z.A.mul_mem hx hy), val_eq_apply_of_mem z hx, val_eq_apply_of_mem z hy, ← map_mul]
  rfl

private lemma val_neg_of_mem (z : AbsoluteValueExtensionPoint K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [val_eq_apply_of_mem z (z.A.neg_mem hx), val_eq_apply_of_mem z hx, ← map_neg]
  rfl

private lemma extension_val_one (z : AbsoluteValueExtensionPoint K E) : z.val 1 = 1 := by
  rw [val_eq_apply_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma weighted_absolute_value_extension_val_zero (z : AbsoluteValueExtensionPoint K E) : z.val 0 = 0 := by
  rw [val_eq_apply_of_mem z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def restrict_weighted_extension [CharZero E] (z : AbsoluteValueExtensionPoint K E) (ι : L →+* K) (M : IntermediateField ℚ E) : AbsoluteValueExtensionPoint L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [val_mul_of_mem z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [extension_val_one]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [val_add_of_mem z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [weighted_absolute_value_extension_val_zero]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [val_neg_of_mem z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [extension_val_one])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, val_mul_of_mem z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [weighted_absolute_value_extension_val_zero])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, val_add_of_mem z a.2.1 b.2.1]) }

private lemma restrict_val_of_mem [CharZero E] (z : AbsoluteValueExtensionPoint K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (restrict_weighted_extension z ι M).A ∧ ((restrict_weighted_extension z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (restrict_weighted_extension z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [AbsoluteValueExtensionPoint.val, h, dite_true]
  rfl

end Restriction

private lemma finite_place_nat_cast_le_one_4 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem number_field_extension_condition_38 : vojta_effectivity_condition := by
  intro h_arg_6218 h_loc_5310 G G' h_le_8207 h_loc_2020 uniform_number_field_tuple_estimate formHeight_1 s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', h_arg_7925, hw, h_loc_2355, h_loc_19963, rfl, hb'⟩ := hreg
  have hG := h_le_8207.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (iterate_mono_of_prime_power_window_1 hG hi s).trans (h_le_8207.2 s)
  obtain ⟨-, h_arg_12820, h_loc_7044, -⟩ := (h_arg_6218 n X).1 Y ι h_arg_7925
  set g := G^[5] s with hg
  have hsg : s ≤ g := iterate_mono_of_prime_power_window_1 hG (i := 0) (by norm_num) s
  have h_le_5259 : G s ≤ g := iterate_mono_of_prime_power_window_1 hG (i := 1) (by norm_num) s
  have h_le_7143 : g ≤ G' s := hGG' 5 (by norm_num)
  have h_le_8433 : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have h_le_89 : G s ≤ G' s := h_le_5259.trans h_le_7143
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have h_mem_905 : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have h_loc_11772 : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [h_loc_2355]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have h_loc_18716 : ∀ y : Y.K, Alg_102 g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have h_loc_20036 : Alg_102 g X.τ (ι y) := (h_loc_7044 g y).2 hy
    have h_loc_19693 : X.DifferentialCoordinateSystem z (G g) := fun f hf => hgen f (alg_111 h_le_8433 hf)
    have h_subset_62 := uniform_number_field_tuple_estimate g n X E z (hns.trans hsg) h_loc_19693
    refine ⟨hgen _ (alg_111 h_le_7143 h_loc_20036), ?_⟩
    have nonvanishing_on_closed_ball_of_frequently := (h_subset_62.2.2 (Fin r) (ι ∘ w)
      (fun i => alg_111 hsg ((h_loc_7044 s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (h_loc_11772 y) h_loc_20036
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle nonvanishing_on_closed_ball_of_frequently
  set z' := restrict_weighted_extension z ι M
  have com_102 : ∀ y, Alg_102 g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    restrict_val_of_mem z ι M (h_loc_18716 y hy).1 (h_loc_18716 y hy).2
  obtain ⟨w', k, hk, -, h_loc_4643⟩ := (h_loc_5310 E v).2 M
  obtain ⟨ϖ, h_ne_zero_1094, h_loc_19816, h_arg_3719, -⟩ := (h_loc_5310 M w').1
  have h_loc_7586 : ∀ x : M, v (x : E) = w' x ^ k := h_loc_4643
  have hnorm : ∀ y, Alg_102 g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← h_loc_7586, (com_102 y hy).2]
  have exh_100 : ∀ y, Alg_102 g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have h_loc_4256 : ∀ y, Alg_102 g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have h_loc_23615 : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h_le_89
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := finite_place_nat_cast_le_one_4 v (G s).factorial
    have h2 := finite_place_nat_cast_le_one_4 v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have h_loc_14077 : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := h_loc_7586 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, h_loc_23615] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (Place_1.bound (Sum.inr w' : Place_1 M) (counting_profile_condition_factorial (G s))) = 0 := by
    simp [Place_1.bound, Place_1.norm, counting_profile_condition_factorial, h_loc_14077]
  have h_loc_24668 : polynomial_direction_condition_1 s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, h_loc_2355⟩
  have h_loc_24082 : Y.DifferentialCoordinateSystem z' (G s) := fun f hf => (com_102 f (alg_111 h_le_5259 hf)).1
  obtain ⟨analytic_polynomial_condition_of_special_linear, hbs, r₂, t, ht, htv, h_loc_13370⟩ := hb'
  have h_loc_14065 : Y.EtaleSolution Y.bounded_frame_representation z'.val (.inr w') s m b' := by
    refine ⟨analytic_polynomial_condition_of_special_linear, hbs, r₂, t, ht, fun j => ?_, h_loc_13370⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (alg_111 hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨h_arg_3816, h_ne_zero_415⟩, hineq⟩ := (formHeight_1 s n m Y b' M z' (.inr w') h_loc_24668 hms h_loc_24082).2 h_loc_14065
  have hbg : Alg_102 g Y.τ b' := alg_111 hsg hbs
  have h_loc_21554 : ∀ l, Alg_102 g Y.τ (u' l) := fun l => alg_111 h_le_5259 (h_arg_3816 l)
  let B : FinitelyIndexedField := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have h_le_8696 : ∀ l, Alg_102 g Y.τ (Y.τ l) := fun l =>
    alg_111 h_le_5259 ((h_loc_2020.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have h_loc_17885 : Alg_102 g Y.τ (derivation_height Y.D u') := by
    have h := alg_of_size_derivation_height hG h_loc_2020 Y (hns.trans (self_le_of_prime_power_window_1 hG s))
      (alg_111 (self_le_of_prime_power_window_1 hG s) hbs) u' h_arg_3816
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set zero_locus_subset_closure := Place_1.local_height_1 (.inr v) (z.val ∘ (ι ∘ u')) with h_arg_14509
  set finite_place_norm := Place_1.local_height_1 (.inr w') (z'.val ∘ u') with h_loc_24877
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, zero_locus_subset_closure ≤ k * finite_place_norm + c → log (v (z.val (ι b'))) ≤
      m * (X.place_vector_norm z (.inr v) (ι ∘ u') + c) + X.evaluation_at_injective_places z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have logarithmic_error_bound_1 : X.place_vector_norm z (.inr v) (ι ∘ u') = k * log (w' (z'.val (derivation_height Y.D u'))) - zero_locus_subset_closure := by
      unfold Mie_100.place_vector_norm
      rw [← h_arg_12820]
      change log (v _) - _ = _
      rw [exh_100 _ h_loc_17885]
    have component_mul_projection_apply : X.evaluation_at_injective_places z (.inr v) m (ι b') = k * Y.evaluation_at_injective_places z' (.inr w') m b' := by
      unfold Mie_100.evaluation_at_injective_places
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← h_loc_4256 _ (h_le_8696 l), ← congrFun h_arg_7925 l]; rfl
      rw [h_loc_4256 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have h_loc_24613 : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (derivation_height Y.D u'))) - finite_place_norm) +
        Y.evaluation_at_injective_places z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold Mie_100.place_vector_norm at h
      rw [hbound, add_zero] at h
      exact h
    rw [logarithmic_error_bound_1, component_mul_projection_apply, exh_100 _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left h_loc_24613 matrix_comparison_of_local_data
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.IntegralDifferentialBasis (G' s) (ι ∘ u') :=
    ⟨fun l => (h_loc_7044 _ _).2 (alg_111 h_le_89 (h_arg_3816 l)), by
      rw [← h_arg_12820]; exact (map_ne_zero ι).mpr h_ne_zero_415⟩
  have intermediate_field_valuation_condition_holds_3 : adjoin_values_realized_in_base F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine h_loc_19963 a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (h_mem_905 _).1 (h_loc_18716 (u' l) (h_loc_21554 l)).2
  by_cases szp_100 : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (h_loc_21554 l), szp_100 l, one_pow]
    have h_loc_19384 : finite_place_norm = 0 := by
      have hex : ¬ ∃ i, Place_1.norm (Sum.inr w' : Place_1 M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (szp_100 i)
      simp only [h_loc_24877, Place_1.local_height_1, hex, ↓reduceIte]
    have h_loc_19924 : zero_locus_subset_closure = 0 := by
      have hex : ¬ ∃ i, Place_1.norm (Sum.inr v : Place_1 E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [h_arg_14509, Place_1.local_height_1, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, intermediate_field_valuation_condition_holds_3, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [h_loc_19384, h_loc_19924]; simp)⟩
  · simp only [not_forall] at szp_100
    have h_loc_7624 : finite_place_norm = Place_1.log_residue_norm (.inr w') := by
      have hex : ∃ i, Place_1.norm (Sum.inr w' : Place_1 M) ((z'.val ∘ u') i) ≠ 1 := szp_100
      simp only [h_loc_24877, Place_1.local_height_1, hex, ↓reduceIte]
    have h_le_3467 : 0 ≤ Place_1.log_residue_norm (.inr v : Place_1 E) := Real.log_natCast_nonneg _
    have h_le_6724 : zero_locus_subset_closure ≤ Place_1.log_residue_norm (.inr v) := by
      rw [h_arg_14509, Place_1.local_height_1]
      split_ifs
      exacts [le_rfl, h_le_3467]
    obtain ⟨a, ha⟩ := h_loc_19963 (ϖ : E) ((h_mem_905 _).1 ϖ.2)
    have h_loc_13022 : v (ϖ : E) = w' ϖ ^ k := h_loc_7586 ϖ
    have h_lt_788 : 0 < w' ϖ := FinitePlace.pos_iff.mpr h_ne_zero_1094
    refine ⟨ι ∘ u', Place_1.log_residue_norm (.inr v) - k * Place_1.log_residue_norm (.inr w'), hframe, intermediate_field_valuation_condition_holds_3, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [h_loc_7624]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, h_loc_13022] at ha
      exact (pow_ne_zero _ h_lt_788.ne') ha
    · rw [← ha, h_loc_13022]
      exact pow_lt_one₀ h_lt_788.le h_loc_19816 hk.ne'
    · rw [← ha, h_loc_13022, Real.log_pow, h_arg_3719]
      linarith

end w_arith.PolynomialLinearAlgebra_1.Cone
