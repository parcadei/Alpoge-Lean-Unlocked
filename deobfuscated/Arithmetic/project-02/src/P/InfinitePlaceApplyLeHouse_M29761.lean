import P.ExistsJointModularModel_M34108
import P.IdealNormConditionHolds_M91635

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace dedekind_field_bound
variable {F : Type} [Field F] [NumberField F]

theorem paired_integrals_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ paired_integrals_eq_diagonal v := Real.log_natCast_nonneg _

theorem mem_ideal_pow_iff_le_valuation (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ valuation_pow_degree_le_of_total_degree_le v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valuation_pow_degree_le_of_total_degree_le]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem min_order_le_order_add_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuation_pow_degree_le_of_total_degree_le v x) (valuation_pow_degree_le_of_total_degree_le v y) ≤ valuation_pow_degree_le_of_total_degree_le v (x + y) := by
  rw [← mem_ideal_pow_iff_le_valuation v hxy]
  exact Ideal.add_mem _ ((mem_ideal_pow_iff_le_valuation v hx _).2 (min_le_left _ _)) ((mem_ideal_pow_iff_le_valuation v hy _).2 (min_le_right _ _))

theorem valuation_neg (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : valuation_pow_degree_le_of_total_degree_le v (-z) = valuation_pow_degree_le_of_total_degree_le v z := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [Ideal.span_singleton_neg]

theorem sum_multiplicity_eq_log_abs_norm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * paired_integrals_eq_diagonal v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v wed_100
    apply hS
    by_contra h
    apply wed_100
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have eva_108 : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (eva_108 v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, paired_integrals_eq_diagonal]

theorem weighted_log_sum_eq_log_abs_norm {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v z : ℝ) * paired_integrals_eq_diagonal v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := sum_multiplicity_eq_log_abs_norm hs S (fun v wed_100 => hS v (Ideal.dvd_span_singleton.mp wed_100))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem log_abs_norm_eq_sum_infinite_places {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem finite_place_add_le (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem finite_place_sub_le_max_2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem log_le_of_three_cases {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (int_109 : 0 < Z) (h_loc_824 : Z ≤ X + Y)
    (h_loc_21890 : Y ≤ Z + X) (h_loc_14057 : X ≤ Z + Y) (h_arg_11486 : Real.log X ≤ θ) (h_arg_1556 : Real.log Y ≤ θ)
    (h_loc_6514 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (analytic_differentiability_14 : M ≤ X) (h_le_7617 : M ≤ Y) (h_le_4271 : M ≤ Z)
    (has_independent_restrictions : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have h_lt_907 : 0 < max X Z := lt_max_of_lt_left hX
  have h_lt_386 : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl h_lt_386 h_lt_907 hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl int_109 hY hZ2
      rw [max_eq_right h_le_4271]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX int_109 hX2
      have h3 := hl int_109 hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left analytic_differentiability_14]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem triple_sum_bound_of_min_bounds {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (mem_subfield_of_algebraic_sequence : min C A ≤ B)
    (triple_sub_one_mul_eq_zero : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem valuation_exponent_triple (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    valuation_pow_degree_le_of_total_degree_le v (![a, b, c] k) = ![valuation_pow_degree_le_of_total_degree_le v a, valuation_pow_degree_le_of_total_degree_le v b, valuation_pow_degree_le_of_total_degree_le v c] k := by
  fin_cases k <;> rfl

theorem place_apply_integral_triple (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem triple_entry_eq_one_of_three (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end dedekind_field_bound

open dedekind_field_bound in
theorem dedekind_field_bound_holds_1 : dedekind_field_bound := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, eva_108⟩ := hB.eq
  have ha : a ≠ 0 := fun h => eva_108 (by simp [h])
  have hb : b ≠ 0 := fun h => eva_108 (by simp [h])
  have hc : a + b ≠ 0 := fun h => eva_108 (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have h_loc_9470 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have h_lt_1192 : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_le_6888 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have h_loc_24857 := weighted_log_sum_eq_log_abs_norm ha S h_lt_1192
  rw [log_abs_norm_eq_sum_infinite_places ha] at h_loc_24857
  have h_le_2509 := weighted_log_sum_eq_log_abs_norm hb S h_le_6888
  rw [log_abs_norm_eq_sum_infinite_places hb] at h_le_2509
  have h_le_2560 := weighted_log_sum_eq_log_abs_norm hc S hSc
  rw [log_abs_norm_eq_sum_infinite_places hc] at h_le_2560
  have h_loc_23295 := weighted_log_sum_eq_log_abs_norm eva_108 S (fun v h => (hS v).2 h)
  rw [log_abs_norm_eq_sum_infinite_places eva_108] at h_loc_23295
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have h_mem_29 : ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [h_loc_23295, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have h_loc_9366 := w_arith.F.ideal_norm_condition_holds_1 F a (a + b) hc
  unfold w_arith.F.log_residue_norm at h_loc_9366
  rw [log_abs_norm_eq_sum_infinite_places hc] at h_loc_9366
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have h_loc_23854 : d * AbcStatement_1.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [h_loc_9366, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have hlo_136 : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := sum_multiplicity_eq_log_abs_norm hlo_136 S
    (fun v wed_100 => hSc v ((Ideal.dvd_iff_le.mp wed_100) (Ideal.subset_span (by simp))))
  have h_loc_2456 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [h_loc_2456] at hG
  have hlo_102 : ∀ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v a + valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (a + b) ≤ m v + 3 * min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b))) ∧
      min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b)) ≤ valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (j v)) ∧
      (valuation_pow_degree_le_of_total_degree_le v a = valuation_pow_degree_le_of_total_degree_le v (a + b) → valuation_pow_degree_le_of_total_degree_le v b = valuation_pow_degree_le_of_total_degree_le v (a + b) → m v = 0) := by
    intro v wed_100
    obtain ⟨h1, h2⟩ := hj v wed_100
    have u1 := min_order_le_order_add_2 v ha hb hc
    have mem_subfield_of_algebraic_sequence : min (valuation_pow_degree_le_of_total_degree_le v (a + b)) (valuation_pow_degree_le_of_total_degree_le v a) ≤ valuation_pow_degree_le_of_total_degree_le v b := by
      have h := min_order_le_order_add_2 v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [valuation_neg, show a + b + -a = b by ring] at h
    have triple_sub_one_mul_eq_zero : min (valuation_pow_degree_le_of_total_degree_le v (a + b)) (valuation_pow_degree_le_of_total_degree_le v b) ≤ valuation_pow_degree_le_of_total_degree_le v a := by
      have h := min_order_le_order_add_2 v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [valuation_neg, show a + b + -b = a by ring] at h
    exact triple_sum_bound_of_min_bounds (j v) (valuation_exponent_triple v a b (a + b) (j v)).symm (valuation_exponent_triple v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have h_loc_5752 : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have h_loc_824 : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact finite_place_add_le w _ _
    have h_loc_21890 : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := finite_place_sub_le_max_2 w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have h_loc_14057 : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := finite_place_sub_le_max_2 w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → lie_hom_of_commutator z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((infinite_place_apply_le_house_1 w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [place_apply_integral_triple]; exact triple_entry_eq_one_of_three _ _ _ _
    have has_independent_restrictions : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact log_le_of_three_cases (hpa w) (hpb w) (hpc w) h_loc_824 h_loc_21890 h_loc_14057 (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) has_independent_restrictions
  have sublattice_degree_inequalities : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_loc_5752 w).1 (hmn w)
  have two_mul_I_ne_zero : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_loc_5752 w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have modular_matrix_family : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_loc_5752 w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b)) : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤
      ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (j v)) : ℝ) * paired_integrals_eq_diagonal v := by
    refine Finset.sum_le_sum fun v wed_100 => mul_le_mul_of_nonneg_right ?_ (paired_integrals_nonneg v)
    exact_mod_cast (hlo_102 v wed_100).2.1
  have K2 : ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v a : ℝ) * paired_integrals_eq_diagonal v + ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v b : ℝ) * paired_integrals_eq_diagonal v +
      ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (a + b) : ℝ) * paired_integrals_eq_diagonal v ≤
      ∑ v ∈ S, (m v : ℝ) * paired_integrals_eq_diagonal v + 3 * ∑ v ∈ S, ((min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b)) : ℕ) : ℝ) * paired_integrals_eq_diagonal v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v wed_100 => ?_
    have h : ((valuation_pow_degree_le_of_total_degree_le v a + valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (valuation_pow_degree_le_of_total_degree_le v a) (valuation_pow_degree_le_of_total_degree_le v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (hlo_102 v wed_100).1
    have h' := mul_le_mul_of_nonneg_right h (paired_integrals_nonneg v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((valuation_pow_degree_le_of_total_degree_le v a : ℝ) + valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (a + b)) * paired_integrals_eq_diagonal v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [h_mem_29]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have h_le_7064 : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v wed_100
      by_contra h_mem_1658
      have h := mt (hS v).2 h_mem_1658
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at wed_100
      simp at wed_100
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v wed_100 hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have h_le_1258 : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq h_le_1258, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq h_le_1258, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (hlo_102 v wed_100).2.2 (by unfold valuation_pow_degree_le_of_total_degree_le; omega) (by unfold valuation_pow_degree_le_of_total_degree_le; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v wed_100 => h_le_7064 v wed_100
    have h_loc_6105 : d * AbcStatement_1.logarithmicRadical_1 ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold AbcStatement_1.logarithmicRadical_1
      rw [← hd, mul_comm, div_mul_cancel₀ _ h_loc_9470.ne']
      rfl
    rw [h_loc_6105, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), paired_integrals_eq_diagonal v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => by
            rw [Finset.mem_filter] at wed_100
            rw [Set.Finite.mem_toFinset]
            exact hpos v wed_100.1 wed_100.2) (fun v _ _ => paired_integrals_nonneg v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have h_loc_22266 := sum_multiplicity_eq_log_abs_norm hD (S ∪ hT.toFinset)
      (fun v wed_100 => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact wed_100))
    calc ∑ v ∈ S, (finite_place_norm_1 v : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S ∪ hT.toFinset, (finite_place_norm_1 v : ℝ) * paired_integrals_eq_diagonal v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (paired_integrals_nonneg v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := h_loc_22266
      _ = d * log_discriminant F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold log_discriminant
          rw [← hd, mul_comm, div_mul_cancel₀ _ h_loc_9470.ne']

end w_arith.Flat.LieFactorIsomorphism
