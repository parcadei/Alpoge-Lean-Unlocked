import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open NumberField Module Real DenseRationalPlaceSystem

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma place_extension_unique {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ exists_field_extension_of_integral E {w})
    (h' : v ∈ exists_field_extension_of_integral E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma mem_extension_iff_exists_place {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ exists_field_extension_of_integral E X ↔ ∃ w ∈ X, v ∈ exists_field_extension_of_integral E {w} := by
  simp [exists_field_extension_of_integral]

private lemma places_above_union (X Y : Set (FinitePlace F)) : exists_field_extension_of_integral E (X ∪ Y) = exists_field_extension_of_integral E X ∪ exists_field_extension_of_integral E Y := by
  ext v
  simp only [exists_field_extension_of_integral, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma frame_bounds_of_le {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : exists_field_extension_of_integral E X ⊆ exists_field_extension_of_integral E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma valuation_le_of_lies_over (hR : absolute_value_valuation_compatibility) {v : FinitePlace E} {w : FinitePlace F}
    (wed_100 : v ∈ exists_field_extension_of_integral E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', ten_101⟩ := (hR E v).2 F
  obtain rfl := place_extension_unique hv' wed_100
  rw [ten_101, ten_101]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma finite_places_ge_two [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, h_exists_139, analytic_polynomial_condition_of_special_linear⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with h_arg_10601
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← h_arg_10601, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 analytic_polynomial_condition_of_special_linear)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, h_loc_24063, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have h_le_4639 : b ∈ P := Ideal.le_of_dvd hdvd h_exists_139
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) h_le_4639
  have hlo_166 : t ∈ w.maximalIdeal.asIdeal := by
    rw [h_loc_24063.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 hlo_166).ne

private lemma weighted_bad_places_le_log (hA : Curves_1.number_field_polynomial_degree_condition_2) {N : ℕ} (hN : 0 < N) :
    finrank F E * finite_place_set_weight {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_loc_24907 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 h_loc_24907),
      FinitePlace.prod_eq_inv_abs_norm h_loc_24907, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport h_loc_24907).subset fun v wed_100 => ?_
    intro h1
    apply wed_100
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem number_field_extension_bound_7 : vojta_divisor_condition := by
  intro hP h_loc_22387 hA hR F E _ _ _ _ _ _ S N hS hN
  have height_linear_forms_le := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ exists_field_extension_of_integral E {w} := by
    intro v
    have wed_100 : v ∈ exists_field_extension_of_integral E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := mem_extension_iff_exists_place.1 wed_100
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose eventually_norm_sub_fderiv_le_second_variable h_le_1851 h_lt_491 h_arg_3676 h_arg_8382 using fun w : FinitePlace F => (hR F w).1
  set finite_encoding_bound : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with h_arg_9423
  set adjoint_relation_of_local_coordinates : Set (FinitePlace F) := S ∪ finite_encoding_bound with h_arg_1270
  set valuation_subring_index_condition : Set (FinitePlace F) :=
    {w | w ∉ adjoint_relation_of_local_coordinates ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with h_arg_9505
  have lie_103 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_finite_77 : finite_encoding_bound.Finite := FinitePlace.hasFiniteMulSupport lie_103
  have h_finite_44 : adjoint_relation_of_local_coordinates.Finite := hS.union h_finite_77
  have h_finite_69 : valuation_subring_index_condition.Finite := (finite_places_ge_two (F := F) (E := E)).subset fun w hw => hw.2
  have h_loc_22576 : Disjoint adjoint_relation_of_local_coordinates valuation_subring_index_condition := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => Place_1.log_residue_norm (.inr v) with h_arg_12439
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := exists_field_extension_of_integral E adjoint_relation_of_local_coordinates with h_arg_14139
  set B := exists_field_extension_of_integral E valuation_subring_index_condition with h_arg_4920
  have h_finite_10 : A.Finite := (hP.2.2.1 F E).2.1 adjoint_relation_of_local_coordinates h_finite_44
  have h_finite_41 : B.Finite := (hP.2.2.1 F E).2.1 valuation_subring_index_condition h_finite_69
  have h_mem_2503 : ∀ v ∈ B, below v ∈ valuation_subring_index_condition := by
    intro v wed_100
    obtain ⟨w, hw, hvw⟩ := mem_extension_iff_exists_place.1 wed_100
    rwa [place_extension_unique (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v h_lt_65 h_loc_21411 => ?_
    obtain ⟨w, hw, hvw⟩ := mem_extension_iff_exists_place.1 h_lt_65
    have := h_mem_2503 v h_loc_21411
    rw [place_extension_unique (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (eventually_norm_sub_fderiv_le_second_variable (below v))) := by
    intro v a ha
    have h := height_linear_forms_le (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact valuation_le_of_lies_over hR (hbelow v) (h_arg_8382 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, h_arg_3719, h_arg_8912⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (h_arg_8912 x hvx)
    simp only [h_arg_12439]
    linarith
  have h_loc_7436 : ∀ v : FinitePlace E, 0 < v (algebraMap F E (eventually_norm_sub_fderiv_le_second_variable (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (h_le_1851 _))
  have h_loc_7061 : ∀ v : FinitePlace E, v (algebraMap F E (eventually_norm_sub_fderiv_le_second_variable (below v))) ≤ 1 :=
    fun v => (height_linear_forms_le (below v) v (hbelow v) _).1.2 (h_lt_491 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (eventually_norm_sub_fderiv_le_second_variable (below v)))) with h_arg_9824
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [h_arg_9824]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (h_loc_7061 v))
  have h_finite_31 : (Function.support u).Finite := h_finite_41.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with h_arg_12545
  have h_loc_24499 : ∀ v ∈ A, c v = ℓ v := by
    intro v wed_100
    have h_loc_21411 : v ∉ B := Set.disjoint_left.1 hdisj wed_100
    simp [h_arg_12545, h_arg_9824, wed_100, h_loc_21411]
  have h_loc_13642 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (eventually_norm_sub_fderiv_le_second_variable (below v)))) := by
    intro v wed_100
    have h_lt_65 : v ∉ A := Set.disjoint_right.1 hdisj wed_100
    simp [h_arg_12545, h_arg_9824, wed_100, h_lt_65]
  have h_mem_1318 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v h_lt_65 h_loc_21411
    simp [h_arg_12545, h_arg_9824, h_lt_65, h_loc_21411]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (h_finite_10.union h_finite_41).subset fun v wed_100 => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact wed_100 (h_mem_1318 v h.1 h.2)
  · intro h
    refine h_loc_24499 v ?_
    rcases h with h | h
    · exact frame_bounds_of_le Set.subset_union_left h
    · refine mem_extension_iff_exists_place.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (height_linear_forms_le (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro h_loc_19963
    by_cases h_lt_65 : v ∈ A
    · rw [h_loc_24499 v h_lt_65]; exact hℓ v
    by_cases h_loc_21411 : v ∈ B
    · rw [h_loc_13642 v h_loc_21411]
      obtain ⟨ϖ, h_ne_zero_1094, h_loc_19816, h_arg_3719, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := h_loc_19963 ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact h_loc_19816)
      have := Real.log_le_log (FinitePlace.pos_iff.2 h_ne_zero_1094) (hb.le.trans hbu)
      simp only [h_arg_12439]
      linarith
    · rw [h_mem_1318 v h_lt_65 h_loc_21411]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have h_ne_zero_97 : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases h_lt_65 : v ∈ A
    · rw [h_loc_24499 v h_lt_65]
      have := Real.log_nonpos h_ne_zero_97.le hva.le
      simp only [h_arg_12439]
      linarith
    by_cases h_loc_21411 : v ∈ B
    · rw [h_loc_13642 v h_loc_21411]
      have := Real.log_le_log h_ne_zero_97 (hK1 v a hva)
      simp only [h_arg_12439]
      linarith
    · rw [h_mem_1318 v h_lt_65 h_loc_21411]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [h_arg_12439] at this
      linarith
  · have h_loc_3040 := h_loc_22387 F E (adjoint_relation_of_local_coordinates ∪ valuation_subring_index_condition) (h_finite_44.union h_finite_69) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [places_above_union] at h_loc_3040
    have h_loc_1648 : finite_place_set_weight (A ∪ B) = finite_place_set_weight A + finite_place_set_weight B := finsum_mem_union hdisj h_finite_10 h_finite_41
    have hpT : finite_place_set_weight (adjoint_relation_of_local_coordinates ∪ valuation_subring_index_condition) = finite_place_set_weight adjoint_relation_of_local_coordinates + finite_place_set_weight valuation_subring_index_condition :=
      finsum_mem_union h_loc_22576 h_finite_44 h_finite_69
    have h_le_8023 : finite_place_set_weight adjoint_relation_of_local_coordinates ≤ finite_place_set_weight S + finite_place_set_weight finite_encoding_bound := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS h_finite_77
      have h0 := (hP.1 F (S ∩ finite_encoding_bound) (S ∩ finite_encoding_bound)).1
      simp only [finite_place_set_weight] at h0 ⊢
      linarith
    have h_loc_23078 := hA F E valuation_subring_index_condition u h_finite_69 hu0 h_finite_31 fun w hw => ⟨eventually_norm_sub_fderiv_le_second_variable w, h_le_1851 w, h_lt_491 w, fun v wed_100 => by
      have h_loc_21411 : v ∈ B := mem_extension_iff_exists_place.2 ⟨w, hw, wed_100⟩
      rw [place_extension_unique wed_100 (hbelow v)]
      simp [h_arg_9824, h_loc_21411]⟩
    have hN' := weighted_bad_places_le_log (F := F) (E := E) hA hN
    have h_mem_2162 : ∑ᶠ v, A.indicator ℓ v = finite_place_set_weight A := (finsum_mem_def _ _).symm
    have h_monic_25 : ∑ᶠ v, B.indicator ℓ v = finite_place_set_weight B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = finite_place_set_weight A + finite_place_set_weight B - ∑ᶠ v, u v := by
      simp only [h_arg_12545, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, h_mem_2162, h_monic_25]
      · exact h_finite_10.subset (Set.support_indicator_subset)
      · exact h_finite_41.subset (Set.support_indicator_subset)
      · exact (h_finite_10.union h_finite_41).subset fun v wed_100 => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at wed_100
      · exact h_finite_31
    have hmul : (finrank F E : ℝ) * finite_place_set_weight adjoint_relation_of_local_coordinates ≤ finrank F E * (finite_place_set_weight S + finite_place_set_weight finite_encoding_bound) :=
      mul_le_mul_of_nonneg_left h_le_8023 (Nat.cast_nonneg _)
    rw [hc]
    rw [h_loc_1648, hpT] at h_loc_3040
    nlinarith

end w_arith.PolynomialLinearAlgebra_1.Cone
