module
public import P.HomogeneousRelationOrGradientHeightBou_M28860
public import P.LocalUnitCoordinateEstimate_M03396
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 NumberField MvPolynomial w_arith.V.AffineRatioCover w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily w_arith.V.EffectiveForm_1
  w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_add_le coefficient_height_neg coefficient_height_monomial_le coefficient_height_sum_le_2 coefficient_height_prod_le
  coefficient_height_mul_le coefficient_height_pow_le coefficient_height_one exponent_le_sum_1)

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p)
    (hgh : g ≤ h) : Bounded_1 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem bounded_zero_1 {σ : Type} (h : ℕ) : Bounded_1 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_of_variable_or_constant {σ : Type} (h : ℕ) : Bounded_1 h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coefficient_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [coefficient_height_one]
  exact Nat.one_le_two_pow

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change coefficient_height (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, coefficient_height_monomial_le, Int.natAbs_one]
  norm_num

private theorem coefficient_height_rename_le {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    coefficient_height (rename e p) ≤ coefficient_height p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, coefficient_height_monomial_le]

private theorem bounded_rename_of_le {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded_1 g p) : Bounded_1 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (coefficient_height_rename_le e p).trans hp.2⟩

private theorem abs_aeval_le_of_bounded {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ coefficient_height p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [coefficient_height, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_cast_1,
    Nat.cast_natAbs, Int.cast_abs]
  have height_bound_prod : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left height_bound_prod (abs_nonneg _)).trans (mul_one _).le

end CommonModulusApproximation_1

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem quot_of_size_mono {x : K} {g h : ℕ} (hx : Quo_100 g y x) (hgh : g ≤ h) :
    Quo_100 h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono ha hgh, effective_form_bound_mono hb hgh, h0, he⟩

private theorem valuation_bound_of_nonzero_eval {h : ℕ} {p : MvPolynomial τ ℤ} (hp : Bounded_1 h p) :
    Quo_100 h y (aeval y p) :=
  ⟨p, 1, hp, bounded_of_variable_or_constant h, by simp, by simp⟩

private theorem quot_of_size_inv {h : ℕ} {x : K} (hx : Quo_100 h y x) : Quo_100 h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, bounded_zero_1 h, bounded_of_variable_or_constant h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem exists_clear_denominators {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, Bounded_1 h' (a l)) (hb : ∀ l, Bounded_1 h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : Bounded_1 h p) : ∃ q : MvPolynomial τ ℤ, Bounded_1 (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (exponent_le_sum_1 s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, Bounded_1 (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s commuting_matrix_polynomial_relation l
    have exists_bounded_automorphy_factor_1 : s l + (h - s l) = h := by have := hs s commuting_matrix_polynomial_relation l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, exists_bounded_automorphy_factor_1]
    · change coefficient_height _ ≤ _
      refine (coefficient_height_mul_le _ _).trans ?_
      calc coefficient_height (a l ^ s l) * coefficient_height (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, exists_bounded_automorphy_factor_1, mul_comm]
  have height_bound_prod : ∀ s ∈ p.support,
      Bounded_1 (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s commuting_matrix_polynomial_relation
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s commuting_matrix_polynomial_relation l).1).trans ?_
      simp
    · change coefficient_height _ ≤ _
      refine (coefficient_height_prod_le _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s commuting_matrix_polynomial_relation l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s commuting_matrix_polynomial_relation => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (height_bound_prod s commuting_matrix_polynomial_relation).1.trans (by rw [mul_assoc]; omega)
  · change coefficient_height _ ≤ _
    refine (coefficient_height_sum_le_2 _ _).trans ?_
    calc ∑ s ∈ p.support, coefficient_height (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s commuting_matrix_polynomial_relation => (coefficient_height_mul_le _ _).trans ?_
          rw [C_apply, coefficient_height_monomial_le]
          exact Nat.mul_le_mul_left _ (height_bound_prod s commuting_matrix_polynomial_relation).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have exi_115 : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [exi_115, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s commuting_matrix_polynomial_relation => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have exists_bounded_automorphy_factor_1 : s l + (h - s l) = h := by have := hs s commuting_matrix_polynomial_relation l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, exists_bounded_automorphy_factor_1]]
    ring

private theorem quot_size_of_change {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, Quo_100 h' y (w l)) {x : K} (hx : Quo_100 h w x) :
    Quo_100 (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using hw
  obtain ⟨p, q, hp, hq, tan_101, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := exists_clear_denominators a b ha hb hab p hp
  obtain ⟨q', hq', h_loc_5649⟩ := exists_clear_denominators a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (analytic_polynomial_condition_of_special_linear l)
  refine ⟨p', q', hp', hq', by rw [h_loc_5649]; exact mul_ne_zero tan_101 hB, ?_⟩
  rw [h_loc_5649, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem quot_of_size_coordinate (b : Fin (P.M + 1)) : Quo_100 1 P.x (P.x b) :=
  ⟨X b, 1, degree_coeff_bound_variable b, bounded_of_variable_or_constant 1, by simp, by simp⟩

private theorem coordinate_ratio_quotient_size (j b : Fin (P.M + 1)) :
    Quo_100 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, degree_coeff_bound_variable j, degree_coeff_bound_variable b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section FiltrationBreakpoints
variable {G : ℕ → ℕ}

private theorem power_le_growth_bound_1 (a b : ℕ) : (b + 2) ^ 100 ≤ power_growth_bound a b := by
  unfold power_growth_bound
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem quadratic_le_growth (h_loc_15676 : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (h_loc_15676 b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end FiltrationBreakpoints

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem jacobian_quotient_size_bound (h_loc_15676 : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : height_index_condition g P T) {m k N : ℕ} {f : Fin N → P.K} (C : AffineRatioCover.SeparatingFormFamily P m k f)
    (hC : invariant_family_height_bound g C) (blo_104 : ∀ t a l, Quo_100 (G g) P.x (P.der_117 (C.u t a l)))
    (i : Fin N) : Quo_100 (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.exists_chart_for_parameter_fiber t = 0),
      generic_point_compatibility P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : generic_point_compatibility P (C.exists_chart_for_parameter_fiber t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold generic_point_compatibility at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := quadratic_le_growth h_loc_15676 g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have h_le_1744 : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.exists_chart_for_parameter_fiber t)) fun j => P.x j / P.x (C.exists_chart_for_parameter_fiber t))
      fun q => P.der_117 (C.u t q.1 q.2)
  have hW : ∀ l, Quo_100 (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact quot_of_size_mono (quot_of_size_coordinate P (C.exists_chart_for_parameter_fiber t)) h1
    · change Quo_100 _ _ (P.x j / P.x (C.exists_chart_for_parameter_fiber t))
      exact quot_of_size_mono (coordinate_ratio_quotient_size P j (C.exists_chart_for_parameter_fiber t)) h1
    · exact blo_104 t a l
  have hX : ∀ q,
      coefficient_height (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, coefficient_height_monomial_le, Int.natAbs_one]
  have exists_weighted_homogeneous_monic_relation : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have level_ne_one : coefficient_height (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m)) ℤ))
        ≤ C.valuation_monomial_lt_comparison * 2 ^ g := by
    refine (coefficient_height_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((coefficient_height_pow_le _ _).trans (by rw [hX, one_pow]))
      ((coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (coefficient_height_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((coefficient_height_rename_le _ _).trans (hC.2.2.1 t i a).2)
      ((coefficient_height_prod_le _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have h_le_1261 : C.valuation_monomial_lt_comparison ≤ 2 ^ g :=
    (show C.valuation_monomial_lt_comparison ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : Quo_100 (G g) W (f i) := by
    refine ⟨_, _,
      effective_form_bound_mono (⟨exists_weighted_homogeneous_monic_relation.trans (by have := hC.1; omega), level_ne_one.trans ?_⟩ : Bounded_1 (4 * g) _) h_le_1744,
      effective_form_bound_mono (bounded_rename_of_le (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.valuation_monomial_lt_comparison * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ h_le_1261
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold generic_point_compatibility at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.exists_chart_for_parameter_fiber t)) (C.s t) * f i =
        P.x (C.exists_chart_for_parameter_fiber t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.exists_chart_for_parameter_fiber t)) (C.c t i a) *
          ∏ l, P.der_117 (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.exists_chart_for_parameter_fiber t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.valuation_monomial_lt_comparison * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine quot_of_size_mono (quot_size_of_change hW hquot) ?_
  have hh := h_loc_15676 (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem number_field_quotient_bound : arithmetic_height_property := by
  classical
  intro a₀ G G' h_loc_22189 h_loc_4318 g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, h_le_3110⟩, hG'⟩ := h_loc_22189
  have h_loc_15676 : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (power_le_growth_bound_1 a₀ b).trans (h_le_3110 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => by
    have := quadratic_le_growth h_loc_15676 b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have h_loc_9611 : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family hi g).trans (hG' g)
  have hsq := quadratic_le_growth h_loc_15676 g
  have hgg := Nat.le_mul_self g
  have h_le_5658 : G (G g) ≤ G' g := h_loc_9611 (i := 2) (by norm_num)
  have continuous_matrix_eq : G g ≤ G' g := h_loc_9611 (i := 1) (by norm_num)
  have h_le_7478 : g ≤ G' g := le_trans (by linarith) continuous_matrix_eq
  have bounded_field_representation_one : 1 ≤ G' g := le_trans (by linarith) continuous_matrix_eq
  have blo_104 : ∀ t a l, Quo_100 (G g) P.x (P.der_117 (C.u t a l)) :=
    fun t a l => ((h_loc_4318 g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have h_loc_2874 : ∀ i, Quo_100 (G (G g)) P.x (f i) := jacobian_quotient_size_bound h_loc_15676 hP C hC blo_104
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, degree_budget⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m // P.der_117 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => quot_of_size_mono (h_loc_2874 i) h_le_5658,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.compact_product_measure_estimate * (C.valuation_monomial_lt_comparison * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) continuous_matrix_eq
    calc C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, Quo_100 s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (quot_of_size_mono hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (quot_of_size_coordinate P b) bounded_field_representation_one
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (quot_of_size_inv (quot_of_size_coordinate P b)) bounded_field_representation_one
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (h_loc_2874 i) h_le_5658
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (quot_of_size_inv (h_loc_2874 i₀)) h_le_5658
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (quot_of_size_inv (valuation_bound_of_nonzero_eval (hP.2.2.2 j₀))) h_le_7478
    have h_mem_2078 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A := fun t a l => hmem (blo_104 t a l) continuous_matrix_eq
    have hJi : ∀ t a l, (P.der_117 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (quot_of_size_inv (blo_104 t a l)) continuous_matrix_eq
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) h_le_7478
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (quot_of_size_inv (hC.2.2.2 t a l i)) h_le_7478
    have hy : z.val (f i₀) ≠ 0 := (map_inv_of_mem z (hf i₀) hfi hi₀).2
    choose transform_complex_function estimate_of_bounded_index constantH_1 hbF huF using fun w : FinitePlace F =>
      local_unit_coordinate_estimate P C z hx hxi hf h_mem_2078 hum hui hy
        (R := C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose combined_coordinate_index aI h_loc_6318 h_loc_14671 using fun w : InfinitePlace F =>
      infinite_place_coordinate_bound P C z hx hxi hf h_mem_2078 hy
        (R := C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (CompatibleTorsionAction := 2 ^ g) w
        (fun t ξ hξ => (abs_aeval_le_of_bounded w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (abs_aeval_le_of_bounded w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (map_inv_of_mem z (h_mem_2078 _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (map_inv_of_mem z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(combined_coordinate_index w, aI w, l), h_loc_6318 w l⟩, fun l w => e.symm ⟨(transform_complex_function w, estimate_of_bounded_index w, l), constantH_1 w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (place_aeval z P.x hx (P.g j₀)).2]
      exact (map_inv_of_mem z (place_aeval z P.x hx (P.g j₀)).1 hgi degree_budget).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using h_loc_14671 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end w_arith.V.CoprimeSumHypotheses
