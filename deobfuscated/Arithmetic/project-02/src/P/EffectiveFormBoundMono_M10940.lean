module
public import P.AdmissibleMultiIndex_M34581
public import P.LocalUnitCoordinateEstimate_M03396
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField MvPolynomial w_arith.V.AffineRatioCover w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily w_arith.V.EffectiveForm_1.Field
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_add_le coefficient_height_neg coefficient_height_monomial_le coefficient_height_sum_le_2 coefficient_height_prod_le
  coefficient_height_mul_le coefficient_height_pow_le coefficient_height_one)

section FiltrationBreakpoints
variable {G : ℕ → ℕ}

private theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem id_le_prime_power_window_1 (hG : Num_100 G) : id ≤ G := fun b => by
  have := (prime_power_window_bounds_1 hG b).1
  simp only [id]
  omega

private theorem maj_100 (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (id_le_prime_power_window_1 hG) hij b

private theorem succ_pow_five_le_majorant (hG : Num_100 G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end FiltrationBreakpoints

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p)
    (hgh : g ≤ h) : Bounded_1 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : Alg_102 g y x) (hgh : g ≤ h) : Alg_102 h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, effective_form_bound_mono hb hgh, he⟩

private theorem alg_of_size_one_of_nat_abs_le {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : Alg_102 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change coefficient_height (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (coefficient_height_add_le _ _).trans ?_
    rw [coefficient_height_neg, X, C_apply, coefficient_height_monomial_le, coefficient_height_monomial_le]
    simp only [Int.natAbs_one]
    omega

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

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def indexed_field_of_independent_coordinates (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem alg_of_size_inv_1 (hL : Pol_100.EquivariantRadialContraction G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : Alg_102 h (P.x ∘ T) a) : Alg_102 (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (indexed_field_of_independent_coordinates P T hT) h a a ha ha).2.2.2.1

private theorem alg_of_size_mul (hL : Pol_100.EquivariantRadialContraction G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : Alg_102 h (P.x ∘ T) a) (hb : Alg_102 h (P.x ∘ T) b) :
    Alg_102 (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (indexed_field_of_independent_coordinates P T hT) h a b ha hb).2.1

private theorem algebraic_size_of_quotient (hL : Pol_100.EquivariantRadialContraction G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, Alg_102 h (P.x ∘ T) (w l))
    (hx : Quo_100 h w x) : Alg_102 (G h) (P.x ∘ T) x :=
  (hL.2.1 (indexed_field_of_independent_coordinates P T hT) h ι).1 w x hw hx

private theorem independent_germ_family_bound {g : ℕ} (hP : height_index_condition g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem prime_power_window_algebraic_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {g : ℕ}
    (hP : height_index_condition g P T) (hD : admissible_multi_index P T) (v : Fin P.n → P.K)
    (wed_100 : ∀ i, Alg_102 (G g) (P.x ∘ T) (v i)) :
    Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 v) := by
  have hn : P.n ≤ G g := (independent_germ_family_bound hP).trans (by have := (prime_power_window_bounds_1 hG g).1; omega)
  have has_deriv_at_radial_eval : ∀ i j, Alg_102 (G (G g)) (P.x ∘ T) (P.aev_100 j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (indexed_field_of_independent_coordinates P T hP.2.1) (G g) (P.aev_100 j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (wed_100 i)
    refine alg_111 (alg_of_size_one_of_nat_abs_le _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (prime_power_window_bounds_1 hG g).2.2; omega)
    change P.aev_100 j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have h_loc_576 : ∀ i j, Alg_102 (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.aev_100 j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact alg_of_size_mul hL hP.2.1 (has_deriv_at_radial_eval i j) (alg_of_size_inv_1 hL hP.2.1 (wed_100 i))
  exact (hL.2.1 (indexed_field_of_independent_coordinates P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (maj_100 hG (show 1 ≤ 3 by norm_num) g)) h_loc_576

private theorem invariant_family_coordinate_size (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {g : ℕ}
    (hP : height_index_condition g P T) (hD : admissible_multi_index P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : AffineRatioCover.SeparatingFormFamily P m k f) (hC : invariant_family_height_bound g C) (i : Fin N) :
    Alg_102 (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.exists_chart_for_parameter_fiber t = 0),
      generic_point_compatibility P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : generic_point_compatibility P (C.exists_chart_for_parameter_fiber t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold generic_point_compatibility at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have integral_extension_eq : G g ≤ G^[4] g := maj_100 hG (show 1 ≤ 4 by norm_num) g
  have h_le_4488 : g ≤ G^[4] g := (id_le_prime_power_window_1 hG g).trans integral_extension_eq
  have h_le_1744 : 4 * g ≤ G^[4] g := (by have := (prime_power_window_bounds_1 hG g).1; omega : 4 * g ≤ G g).trans integral_extension_eq
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.valuation_monomial_lt_comparison × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.exists_chart_for_parameter_fiber t)) fun j => P.x j / P.x (C.exists_chart_for_parameter_fiber t))
      fun q => P.der_117 (C.u t q.1 q.2)
  have hW : ∀ l, Alg_102 (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact alg_111 (hP.2.2.1 (C.exists_chart_for_parameter_fiber t)) h_le_4488
    · change Alg_102 _ _ (P.x j / P.x (C.exists_chart_for_parameter_fiber t))
      rw [div_eq_mul_inv]
      exact alg_111 (alg_of_size_mul hL hT (alg_111 (hP.2.2.1 j) (id_le_prime_power_window_1 hG g))
        (alg_of_size_inv_1 hL hT (hP.2.2.1 (C.exists_chart_for_parameter_fiber t))))
        (maj_100 hG (show 2 ≤ 4 by norm_num) g)
    · exact prime_power_window_algebraic_bound hG hL hP hD _ fun i =>
        algebraic_size_of_quotient hL hT hP.2.2.1 (hC.2.2.2 t a l i)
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
  refine Function.iterate_succ_apply' G 4 g ▸ algebraic_size_of_quotient hL hT hW ⟨_, _,
    effective_form_bound_mono (⟨exists_weighted_homogeneous_monic_relation.trans (by have := hC.1; omega), level_ne_one.trans ?_⟩ : Bounded_1 (4 * g) _) h_le_1744,
    effective_form_bound_mono (bounded_rename_of_le (Sum.inl ∘ some) (hC.2.1 t).1) h_le_4488, ?_, ?_⟩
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

end Laws

theorem polynomial_specialization_of_lift : algebraic_point_of_lift_radial_contraction := by
  classical
  intro G G' h_le_8207 hL g P T m k N f C hf hP hD hC
  have hG := h_le_8207.1
  have hT := hP.2.1
  have h_loc_9611 : ∀ {i x}, i ≤ 99 → Alg_102 (G^[i] g) (P.x ∘ T) x → Alg_102 (G' g) (P.x ∘ T) x :=
    fun hi hx => alg_111 hx ((maj_100 hG hi g).trans (h_le_8207.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, degree_budget⟩ := P.proper
  have hu : ∀ t a l i, Alg_102 (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => algebraic_size_of_quotient hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have blo_104 : ∀ t a l, Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 (C.u t a l)) :=
    fun t a l => prime_power_window_algebraic_bound hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (prime_power_window_bounds_1 hG g).1
  have h_loc_13632 : 2 ^ g ≤ a := (prime_power_window_bounds_1 hG g).2.1
  have harnack_imaginary_part : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (independent_germ_family_bound hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (succ_pow_five_le_majorant hG (by have := C.den_pos; omega)).trans
      ((maj_100 hG (show 2 ≤ 99 by norm_num) g).trans (h_le_8207.2 g))
  have h_lt_190 : a ≤ a ^ 5 := le_self_pow₀ harnack_imaginary_part (by norm_num)
  have h_le_2910 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right harnack_imaginary_part (by norm_num)
  have h_le_2079 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right harnack_imaginary_part (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m // P.der_117 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m) ⊕ (Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m)) ⊕
      ((Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m × Fin P.n) ⊕
        (Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.der_117 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.der_117 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m //
        P.der_117 (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact h_loc_9611 (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact h_loc_9611 (i := 1) (by norm_num) (alg_of_size_inv_1 hL hT (hP.2.2.1 b))
    · exact h_loc_9611 (by norm_num) (invariant_family_coordinate_size hG hL hP hD C hC i)
    · refine h_loc_9611 (i := 2) (by norm_num) (alg_of_size_inv_1 hL hT (algebraic_size_of_quotient hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change coefficient_height (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [coefficient_height_one]
      exact Nat.one_le_two_pow
    · exact h_loc_9611 (i := 6) (by norm_num)
        (alg_of_size_inv_1 hL hT (invariant_family_coordinate_size hG hL hP hD C hC i₀))
    · exact h_loc_9611 (by norm_num) (blo_104 _ _ _)
    · exact h_loc_9611 (i := 5) (by norm_num) (alg_of_size_inv_1 hL hT (blo_104 _ _ _))
    · exact h_loc_9611 (i := 1) (by norm_num) (hu _ _ _ _)
    · exact h_loc_9611 (i := 2) (by norm_num) (alg_of_size_inv_1 hL hT (hu _ _ _ _))
  ·
    intro F _ _ z h_arg_13512
    have mem : ∀ q, gen q ∈ z.A := fun q => h_arg_13512 _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have h_mem_2078 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.der_117 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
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

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
