import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace DedekindValuations_1

open Polynomial IntermediateField

theorem valuation_of_unit_differences {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem valuation_of_transcendental_extension {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => valuation_of_unit_differences v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ symmetric_shear_conjugation
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => symmetric_shear_conjugation (Subtype.ext (by simp [e]))
  have abv_100 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := abv_100
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h_loc_9582 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_loc_9582
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_loc_9582

theorem curve_points_nonempty {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : IsCurveFunctionField k L) :
    (poi_100 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => valuation_of_transcendental_extension B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem ordered_family_iso_mul : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

theorem transcendental_of_adjoin_eq_top_2 {L : Type} [Field L] [Algebra ℂ L] (t x : L) (ht : ℂ⟮t⟯ = ⊤)
    (hx : Transcendental ℂ x) : Transcendental ℂ t := by
  intro h
  apply hx
  have : FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)

def int_to_lex : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0 : ℝ), a.toAdd + b.toAdd) = toLex ((0 : ℝ), a.toAdd) + toLex ((0 : ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem value_group_map_monotone : Monotone int_to_lex := by
  intro a b h
  show toLex ((0 : ℝ), a.toAdd) ≤ toLex ((0 : ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem level_map_eq_zero (γ : WithZero (Multiplicative ℤ)) :
    eta_100 (WithZero.map' int_to_lex γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [eta_100]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, eta_100, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl

theorem order_map_exp (n : ℤ) :
    sum_109 (WithZero.map' int_to_lex (WithZero.exp n)) = -n := by
  show sum_109 (WithZero.map' int_to_lex ((Multiplicative.ofAdd n : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, sum_109, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem int_valuation_eq_exp_neg_multiplicity (c : ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℂ[X]) (wed_100 : v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c : ℤ)) := by
  have key : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← wed_100,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]

theorem order_aeval_eq_root_multiplicity_1 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (c : ℂ) : ∃ v : Valuation L Γ, Place_1 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → sum_109 (v (aeval t Q)) = Q.rootMultiplicity c := by
  have eva_108 : ∀ Q : ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t : ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (eva_108 Q (nonZeroDivisors.ne_zero hQ)))
  have he : ∀ Q : ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t : ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (eva_108 Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj : Function.Surjective e := fun x => by
    have h1 : ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E : RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P : IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w : Valuation L Γ := ((P.valuation (RatFunc ℂ)).map (WithZero.map' int_to_lex)
    (WithZero.map'_mono value_group_map_monotone)).comap (E.symm : L →+* RatFunc ℂ)
  have hw : ∀ Q : ℂ[X], Q ≠ 0 → sum_109 (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1 : E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show sum_109 (WithZero.map' int_to_lex (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, int_valuation_eq_exp_neg_multiplicity c Q hQ P rfl, order_map_exp,
      neg_neg]
  refine ⟨w, ⟨fun g => level_map_eq_zero _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [sum_109]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]

theorem sum_compl_coordinates_mul_eq_add {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem place_order_one : sum_109 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]

theorem exists_place_at_infinity {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) : ∃ v : Valuation L Γ, Place_1 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → sum_109 (v (aeval t Q)) = -(Q.natDegree : ℤ) := by
  have t0 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs : ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have residue_approximation_of_discrete_norm : Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, wed_100, hQ⟩ := order_aeval_eq_root_multiplicity_1 t⁻¹ hs residue_approximation_of_discrete_norm 0
  refine ⟨v, wed_100, fun Q h_ne_zero_368 => ?_⟩
  let _ : Invertible t := invertibleOfNonzero t0
  have e : aeval t Q = aeval t⁻¹ Q.reverse * t ^ Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have tendsto_inv_pow_at_top_zero : Q.reverse ≠ 0 := fun z => h_ne_zero_368 (reverse_eq_zero.1 z)
  have h1 : sum_109 (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ tendsto_inv_pow_at_top_zero, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact h_ne_zero_368 (leadingCoeff_eq_zero.1 h)
  have h2 : sum_109 (v t⁻¹) = 1 := by
    have representation_comp_vars : rootMultiplicity (0 : ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, representation_comp_vars, Nat.cast_one]
  have filtered_prime_power_condition : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have h_ne_zero_405 : v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3 : sum_109 (v t) = -1 := by
    have := sum_compl_coordinates_mul_eq_add filtered_prime_power_condition h_ne_zero_405
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have def_101 := place_order_one
    omega
  have h4 : ∀ n : ℕ, sum_109 (v (t ^ n)) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [place_order_one]
    | succ n ih =>
      rw [pow_succ, map_mul, sum_compl_coordinates_mul_eq_add ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) filtered_prime_power_condition, ih,
        h3]
      push_cast; ring
  have a0 : aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact h_ne_zero_368 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, sum_compl_coordinates_mul_eq_add ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]

theorem exists_primitive_polynomial_tuple {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) :
    ∃ (g : L) (P : Fin 4 → ℂ[X]), g ≠ 0 ∧ (∀ i, P i ≠ 0) ∧
      (∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) ∧ ∀ i, u i = g * aeval t (P i) := by
  have hmem : ∀ i, ∃ r s : ℂ[X], u i = aeval t r / aeval t s := fun i => by
    have h : u i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (u i)).1 h
  choose r s hrs using hmem
  have hs : ∀ i, aeval t (s i) ≠ 0 := fun i e => hu i (by rw [hrs i, e, div_zero])
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → ℂ[X], ∀ i, R i = r i * ∏ k ∈ Finset.univ.erase i, s k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, h_loc_7783⟩ : ∃ Q : ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ : aeval t Q ≠ 0 := by
    rw [h_loc_7783, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have h_mem_55 : ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp : aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [h_loc_7783, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have eva_108 : ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ eva_108]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have hlo_118 : R 0 ≠ 0 := fun e => hu 0 (by rw [h_mem_55 0, e, map_zero, zero_div])
  have hG : Finset.univ.gcd R ≠ 0 := fun e => hlo_118 (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have h_loc_2815 : aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q * aeval t (S i) := fun i => by
    rw [h_mem_55 i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero h_loc_2815 hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))

theorem place_order_mul_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem order_le_of_le_level_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b) (h : a ≤ b) :
    sum_109 b ≤ sum_109 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith

theorem polynomial_tuple_place_estimate {L : Type} [Field L] [Algebra ℂ L] (t : L) (u : Fin 4 → L) (g : L)
    (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (hP : ∀ i, aeval t (P i) ≠ 0)
    (h_loc_5630 : ∀ i, u i = g * aeval t (P i)) (v : Valuation L Γ) (wed_100 : Place_1 ℂ v) (m : Fin 4 → ℤ)
    (hm : ∀ i, sum_109 (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = m i - m k := by
  have eva_108 : ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have eq_of_power_products_eq : v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu : ∀ i, sum_109 (v (u i)) = sum_109 (v g) + m i := fun i => by
    rw [h_loc_5630, map_mul, place_order_mul_3 eq_of_power_products_eq (eva_108 i), hm]
  have hu0 : ∀ i, v (u i) ≠ 0 := fun i => by rw [h_loc_5630, map_mul]; exact mul_ne_zero eq_of_power_products_eq (eva_108 i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA : n746359 v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle : v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := order_le_of_le_level_eq (hu0 j) (hu0 k) (by rw [wed_100.1, wed_100.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [valuation_pow_degree_le_of_total_degree_le, hA, hu]; ring

theorem transcendental_ratio_reduction {L : Type} [Field L] [Algebra ℂ L] (t : L) (tt : Transcendental ℂ t)
    (u : Fin 4 → L) (hsum : ∑ i, u i = 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (trace_bound_of_entry_bounds : ∃ i j, Transcendental ℂ (u i / u j)) (hat : four_integer_conditions ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g : L) (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (h0 : ∀ i, P i ≠ 0)
    (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (h_loc_5630 : ∀ i, u i = g * aeval t (P i))
    (hA : ∀ c : ℂ, ∃ v : Valuation L Γ, Place_1 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → sum_109 (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB : ∃ v : Valuation L Γ, Place_1 ℂ v ∧ ∀ Q : ℂ[X], Q ≠ 0 → sum_109 (v (aeval t Q)) = -(Q.natDegree : ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i + P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP : ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have exc_101 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have : g * aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← h_loc_5630]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [h_loc_5630, h_loc_5630, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := trace_bound_of_entry_bounds
    have hc : ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g * algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [h_loc_5630 k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, wed_100, h_loc_18550⟩ := hA c
    obtain ⟨k, hk, ho⟩ := polynomial_tuple_place_estimate t u g P hg hP h_loc_5630 v wed_100
      (fun i => ((P i).rootMultiplicity c : ℤ)) (fun i => h_loc_18550 _ (h0 i))
    obtain ⟨com_109, matrix_comparison_of_local_data⟩ := hcop _ (irreducible_X_sub_C c)
    have m0 : (P com_109).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => matrix_comparison_of_local_data (dvd_iff_isRoot.2 r)
    have h_le_515 := hk com_109
    simp only [m0] at h_le_515
    have h1 : sum_109 (v (aeval t (X - C c))) = 1 := by
      rw [h_loc_18550 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v wed_100 ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, wed_100, h_loc_18550⟩ := hB
    obtain ⟨k, hk, ho⟩ := polynomial_tuple_place_estimate t u g P hg hP h_loc_5630 v wed_100
      (fun i => -((P i).natDegree : ℤ)) (fun i => h_loc_18550 _ (h0 i))
    have hd : (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx : v t ≠ 0 := v.ne_zero_iff.2 exc_101
    have htv : sum_109 (v t) = -1 := by
      have := h_loc_18550 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have def_101 : sum_109 (1 : Γ) = 0 := by simp [sum_109]; rfl
    have mem_base_of_mem_dvr_localizations : sum_109 (v t⁻¹) = 1 := by
      have e := place_order_mul_3 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, def_101, htv] at e
      rw [map_inv₀]; omega
    have := hat v wed_100 ⟨_, mem_base_of_mem_dvr_localizations⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega

theorem primitive_polynomial_tuple_bound (hD : square_corner_absolute_value_condition) (P : Fin 4 → ℂ[X]) (h0 : ∀ i, P i ≠ 0) (hs : ∑ i, P i = 0)
    (hoff : ∀ i j, i ≠ j → P i + P j ≠ 0) (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i)
    (hnc : ∃ i, 0 < (P i).natDegree)
    (hm : ∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c)
    (hd : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree) : False := by
  have hsup : ∀ i, (P i).natDegree ≤ Finset.univ.sup fun k => (P k).natDegree :=
    fun i => Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, hi⟩ := hnc
    exact lt_of_lt_of_le hi (hsup i)
  have hex : ∃ i, (P i).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (P k).natDegree
    exact ⟨i, hi.symm⟩
  have exists_weighted_homogeneous_monic_relation : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree + 7 ≤ (Finset.univ.sup fun k => (P k).natDegree) + 0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have h_loc_2456 : ∀ i π, Irreducible π → π ∣ P i → π ^ 7 ∣ P i * 1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1 : X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3 : IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4 : 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5 : 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex exists_weighted_homogeneous_monic_relation one_ne_zero h_loc_2456
  rw [natDegree_one] at this
  omega

def discrete_value (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_integer_embedding (n : ℤ) : sum_109 (discrete_value n) = -n := by
  simp [sum_109, discrete_value]

theorem level_integer_embedding (n : ℤ) : eta_100 (discrete_value n) = 0 := by
  simp [eta_100, discrete_value]

theorem dedekind_integer_element_ne_zero (n : ℤ) : discrete_value n ≠ 0 := WithZero.coe_ne_zero

theorem order_embedding_add (a b : ℤ) :
    discrete_value (a + b) = discrete_value a * discrete_value b := by
  simp only [discrete_value, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk,
    add_zero]

theorem integer_embedding_le_iff (a b : ℤ) : discrete_value a ≤ discrete_value b ↔ a ≤ b := by
  simp [discrete_value, Prod.Lex.toLex_le_toLex]

theorem eq_integer_scale_of_log_zero {γ : Γ} (h : γ ≠ 0) (hl : eta_100 γ = 0) :
    γ = discrete_value (-sum_109 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y : ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [eta_100] at hl
  simp [sum_109, discrete_value, hl]

theorem order_embedding_zero_1 : discrete_value 0 = 1 := rfl

theorem one_order_eq_zero : sum_109 (1 : Γ) = 0 := by
  rw [← order_embedding_zero_1, order_integer_embedding, neg_zero]

theorem vertical_le_iff_order_ge {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : eta_100 γ = 0) (exists_square_decomposition_of_quartic : eta_100 δ = 0) :
    γ ≤ δ ↔ sum_109 δ ≤ sum_109 γ := by
  rw [eq_integer_scale_of_log_zero h1 l1, eq_integer_scale_of_log_zero h2 exists_square_decomposition_of_quartic, integer_embedding_le_iff,
    order_integer_embedding, order_integer_embedding, neg_neg, neg_neg, neg_le_neg_iff]

theorem order_mul_of_nonzero {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : eta_100 γ = 0) (exists_square_decomposition_of_quartic : eta_100 δ = 0) :
    sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  rw [eq_integer_scale_of_log_zero h1 l1, eq_integer_scale_of_log_zero h2 exists_square_decomposition_of_quartic, ← order_embedding_add,
    order_integer_embedding, order_integer_embedding, order_integer_embedding]
  ring

def normalized_valuation {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, eta_100 (w g) = 0) (h_loc_17015 : ∀ g, g ≠ 0 → (N : ℤ) ∣ sum_109 (w g)) : Valuation L Γ where
  toFun g := if g = 0 then 0 else discrete_value (-(sum_109 (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, one_order_eq_zero, Int.zero_ediv, neg_zero,
      order_embedding_zero_1]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      order_mul_of_nonzero ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (h_loc_17015 a ha), neg_add, order_embedding_add]
  map_add_le_max' a b := by
    by_cases hab : a + b = 0
    · simp [hab]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, integer_embedding_le_iff, neg_le_neg_iff]
    have hN' : (0 : ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      vertical_le_iff_order_ge ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      vertical_le_iff_order_ge ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)

theorem normalized_value_eq_integer_scale {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, eta_100 (w g) = 0) (h_loc_17015 : ∀ g, g ≠ 0 → (N : ℤ) ∣ sum_109 (w g)) {g : L} (hg : g ≠ 0) :
    normalized_valuation w N hN hlg h_loc_17015 g = discrete_value (-(sum_109 (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]

theorem order_normalized_valuation {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, eta_100 (w g) = 0) (h_loc_17015 : ∀ g, g ≠ 0 → (N : ℤ) ∣ sum_109 (w g)) (g : L) :
    sum_109 (normalized_valuation w N hN hlg h_loc_17015 g) = sum_109 (w g) / N := by
  by_cases hg : g = 0
  · subst hg
    have : (normalized_valuation w N hN hlg h_loc_17015) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [sum_109]
  rw [normalized_value_eq_integer_scale w N hN hlg h_loc_17015 hg, order_integer_embedding, neg_neg]

theorem level_normalized_valuation {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, eta_100 (w g) = 0) (h_loc_17015 : ∀ g, g ≠ 0 → (N : ℤ) ∣ sum_109 (w g)) (g : L) :
    eta_100 (normalized_valuation w N hN hlg h_loc_17015 g) = 0 := by
  by_cases hg : g = 0
  · subst hg
    have : (normalized_valuation w N hN hlg h_loc_17015) 0 = 0 := map_zero _
    rw [this]; simp [eta_100]
  rw [normalized_value_eq_integer_scale w N hN hlg h_loc_17015 hg, level_integer_embedding]

theorem exists_max_coordinate {L : Type} [Field L] (w : Valuation L Γ) (u : Fin 4 → L) :
    ∃ k, n746359 w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩


theorem four_integer_conditions_at_place {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j : L →+* F) (e : ℂ →+* K) (hj : ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) (hat : four_integer_conditions ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    four_integer_conditions K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v wed_100 _ i
  set w : Valuation L Γ := v.comap j with h_arg_5646
  have hwa : ∀ g, w g = v (j g) := fun g => rfl
  have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le v (fun i => j (u i)) i = valuation_pow_degree_le_of_total_degree_le w u i := rfl
  rw [h_loc_11950]
  have hlg : ∀ g, eta_100 (w g) = 0 := fun g => wed_100.1 (j g)
  have hw0 : ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → sum_109 (w (a * b)) = sum_109 (w a) + sum_109 (w b) := fun a b ha hb => by
    rw [map_mul, order_mul_of_nonzero (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ sum_109 (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, one_order_eq_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, one_order_eq_zero] at this
        omega }
  obtain ⟨a, hH⟩ := Int.subgroup_cyclic H
  have mem : ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [hH, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hdvd : ∀ g, g ≠ 0 → a ∣ sum_109 (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := exists_max_coordinate w u
  have h_loc_24133 : ∀ (w' : Valuation L Γ), valuation_pow_degree_le_of_total_degree_le w' u i = sum_109 (w' (u i)) - sum_109 (n746359 w' u) := fun _ => rfl
  by_cases a0 : a = 0
  · subst a0
    left
    rw [h_loc_24133, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N : ℕ := a.natAbs with h_loc_22791
  have hN : 0 < N := Int.natAbs_pos.2 a0
  have h_loc_17015 : ∀ g, g ≠ 0 → (N : ℤ) ∣ sum_109 (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, exc_101, h_loc_4764⟩ : (N : ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := normalized_valuation w N hN hlg h_loc_17015 with h_arg_11535
  have finite_criterion_of_specialization : ∀ g, sum_109 (w' g) = sum_109 (w g) / N := order_normalized_valuation w N hN hlg h_loc_17015
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have mat_106 : Place_1 ℂ w' := by
    refine ⟨level_normalized_valuation w N hN hlg h_loc_17015, fun c => ?_⟩
    rw [finite_criterion_of_specialization, hwa, hj, wed_100.2, Int.zero_ediv]
  have h1 : ∃ t, sum_109 (w' t) = 1 := ⟨t, by rw [finite_criterion_of_specialization, h_loc_4764, Int.ediv_self hN']⟩
  have hk' : n746359 w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm : w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [vertical_le_iff_order_ge (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : sum_109 (w (u k)) / N ≤ sum_109 (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [normalized_value_eq_integer_scale w N hN hlg h_loc_17015 (hu m),
      normalized_value_eq_integer_scale w N hN hlg h_loc_17015 (hu k),
      integer_embedding_le_iff]
    omega
  have key : valuation_pow_degree_le_of_total_degree_le w u i = N * valuation_pow_degree_le_of_total_degree_le w' u i := by
    rw [h_loc_24133, h_loc_24133, hk, hk', finite_criterion_of_specialization, finite_criterion_of_specialization, mul_sub, Int.mul_ediv_cancel' (h_loc_17015 _ (hu i)),
      Int.mul_ediv_cancel' (h_loc_17015 _ (hu k))]
  rw [key]
  rcases hat w' mat_106 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith

theorem exists_valuation_of_subring {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC : IsCurveFunctionField ℂ L) (j : L →+* F)
    (h_mem_1423 : ∀ O ∈ poi_100 ℂ L, ∃ v : Valuation F Γ, Place_1 K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v : Valuation F Γ, Place_1 K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := curve_points_nonempty hC
  obtain ⟨v, wed_100, h_iff_47⟩ := h_mem_1423 O hO
  obtain ⟨⟨t, ht, -⟩, -⟩ := hC
  have key : ∃ g, g ∉ O := by
    by_cases h : t ∈ O
    · obtain ⟨c, hc⟩ := hO.2 t h
      have h0 : t - algebraMap ℂ L c ≠ 0 := fun e =>
        ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
      refine ⟨(t - algebraMap ℂ L c)⁻¹, fun hm => ?_⟩
      have h1 := (O.valuation_le_one_iff _).2 hm
      have h2 : O.valuation (t - algebraMap ℂ L c) ≠ 0 := O.valuation.ne_zero_iff.2 h0
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
      exact (not_le.2 hc) h1
    · exact ⟨t, h⟩
  obtain ⟨g, hg⟩ := key
  exact ⟨v, wed_100, j g, lt_of_not_ge fun h => hg ((h_iff_47 g).1 h)⟩

theorem place_order_product {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold sum_109
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = _
  ring

theorem order_ne_zero_of_level_zero {a : Γ} (h1 : 1 < a) (hl : eta_100 a = 0) : sum_109 a ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold sum_109 at h0
  unfold eta_100 at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1

theorem valuation_exponent_div_first {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le w (fun k => u k / u 0) i = valuation_pow_degree_le_of_total_degree_le w u i := by
  have hc : w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn : n746359 w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1 : n746359 w (fun k => u k / u 0) = n746359 w u * w (u 0)⁻¹ := by
    unfold n746359
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [place_order_product ((map_ne_zero w).2 (hu i)) hc, place_order_product hn hc]
  ring

theorem four_integer_conditions_normalize (h_loc_14091 : SeparatingFormFamily) {K F : Type} [Field K] [Field F] [Algebra K F] (φ : ℂ ≃+* K)
    (D : Derivation K F F) (hF : IsCurveFunctionField K F) (hD : RegularDerivation D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (h_loc_9582 : four_integer_conditions K u fun _ e => e = 0 ∨ e = 8) (v : Valuation F Γ) (wed_100 : Place_1 K v)
    (hv1 : ∃ g, 1 < v g) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (j' : F →+* L') (a : Fin 4 → L'),
      IsCurveFunctionField ℂ L' ∧ prime_matrix_condition_of_siegel_geometry ℂ L' ≤ 1 ∧ (∀ i, a i ^ 8 = j' (u i / u 0)) ∧
      ∀ c : ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _ : Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA : ∀ c : ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k : K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP : ∀ w : Valuation F Γ, Place_1 K w → Place_1 ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w : Valuation F Γ, Place_1 ℂ w → Place_1 K w := fun w h =>
    ⟨h.1, fun c => by rw [hA']; exact h.2 _⟩
  let D' : Derivation ℂ F F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Algebra.smul_def, hA]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  have hAlg : ∀ x : F, IsAlgebraic ℂ x → IsAlgebraic K x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp, by
      rw [aeval_def, eval₂_map]; exact e⟩
  have h_loc_932 : ∀ x : F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h : (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC : IsCurveFunctionField ℂ F := by
    obtain ⟨⟨t, ht, hfin⟩, halg⟩ := hF
    refine ⟨⟨t, fun h => ht (hAlg t h), ?_⟩, fun x hx => ?_⟩
    · have hsub : ∀ x ∈ K⟮t⟯, x ∈ ℂ⟮t⟯ := by
        intro x hx
        have hle : K⟮t⟯.toSubfield ≤ ℂ⟮t⟯.toSubfield := by
          rw [adjoin_toSubfield]
          refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨k, rfl⟩
            rw [hA']
            exact ℂ⟮t⟯.algebraMap_mem _
          · rw [Set.singleton_subset_iff]
            exact mem_adjoin_simple_self ℂ t
        exact hle hx
      let _ : Algebra K⟮t⟯ ℂ⟮t⟯ := RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have : IsScalarTower K⟮t⟯ ℂ⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite K⟮t⟯ ℂ⟮t⟯ F
    · obtain ⟨c, hc⟩ := halg x (hAlg x hx)
      exact ⟨φ.symm c, (hA' c).symm.trans hc⟩
  have h_finite_128 : RegularDerivation D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat : four_integer_conditions ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [valuation_exponent_div_first w u hu i]
    rcases h_loc_9582 w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, h_mem_2490, ha, -⟩ := h_loc_14091 ℂ F D' (fun i => u i / u 0) v hC h_finite_128 hu'
    (div_self (hu 0)) hat (hP v wed_100) ⟨g, order_ne_zero_of_level_zero hg (wed_100.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, h_mem_2490, ha, fun c => j.commutes c⟩

theorem low_genus_tuple_criterion (hL : ValueGroupArithmetic.four_term_equation_condition_2) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J : L →+* L') (blo_104 : ∀ c : ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC : IsCurveFunctionField ℂ L') (hg : prime_matrix_condition_of_siegel_geometry ℂ L' ≤ 1) (u : Fin 4 → L) (hsum : ∑ i, u i = 0)
    (eva_108 : ∀ i, u i ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (trace_bound_of_entry_bounds : ∃ i j, Transcendental ℂ (u i / u j)) (a : Fin 4 → L') (ha : ∀ i, a i ^ 8 = J (u i / u 0)) :
    ValueGroupArithmetic.field_tower_principle_1 fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 8)
  have h_loc_8115 : (algebraMap ℂ L' ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0 : J (u 0 / u 0) = 1 := by rw [div_self (eva_108 0), map_one]
  have hlo_119 : ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have h_le_1261 : ValueGroupArithmetic.valuation_monomial_lt_comparison ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [ValueGroupArithmetic.valuation_monomial_lt_comparison, mul_pow, h_loc_8115, ha, -map_div₀]
  have h_loc_7251 : ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e : J ((u 0 + u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (eva_108 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine h_loc_7251 1 (by decide) ?_
      simp [mul_pow, h_loc_8115, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_loc_7251 2 (by decide) ?_
      simp [mul_pow, h_loc_8115, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_loc_7251 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [h_le_1261] at h
  · simp [mul_pow, h_loc_8115, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at hlo_119
    linear_combination hlo_119
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := trace_bound_of_entry_bounds
    have wed_100 : ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
        fun i => algebraMap ℂ L' (c i) * g := funext hc
    have hw : ∀ i, J (u i / u 0) = algebraMap ℂ L' (ValueGroupArithmetic.valuation_monomial_lt_comparison c i) * g ^ 8 := by
      intro i
      rw [← congrFun h_le_1261 i, wed_100]
      fin_cases i <;> simp [ValueGroupArithmetic.valuation_monomial_lt_comparison, mul_pow]
    have hc0 : algebraMap ℂ L' (ValueGroupArithmetic.valuation_monomial_lt_comparison c 0) * g ^ 8 = 1 := by rw [← hw 0, h0]
    have form_nonneg_of_mem : algebraMap ℂ L' (ValueGroupArithmetic.valuation_monomial_lt_comparison c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk : ∀ i, u i / u 0 = algebraMap ℂ L (ValueGroupArithmetic.valuation_monomial_lt_comparison c i / ValueGroupArithmetic.valuation_monomial_lt_comparison c 0) := by
      intro i
      apply J.injective
      rw [blo_104, hw i, map_div₀, eq_div_iff form_nonneg_of_mem]
      linear_combination (algebraMap ℂ L' (ValueGroupArithmetic.valuation_monomial_lt_comparison c i)) * hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (eva_108 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem field_tower_principle_map {R R' : Type} [Field R] [Field R'] (f : R →+* R') {u : Fin 4 → R}
    (h : ValueGroupArithmetic.field_tower_principle_1 u) : ValueGroupArithmetic.field_tower_principle_1 fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, abv_100]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]

theorem field_tower_principle_descent {R : Type} [Field R] {w u : Fin 4 → R} (β : R)
    (hw : ∀ i, β ^ 8 * w i = u i) (h : ValueGroupArithmetic.field_tower_principle_1 w) : ValueGroupArithmetic.field_tower_principle_1 u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  refine ⟨σ, α, β * A, β * B, β * C, β * E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β ^ 2 * abv_100
  · linear_combination β ^ 2 * h7

theorem field_tower_principle_relative_closure {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w : Fin 4 → L)
    (h : ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap L L' (w i)) :
    ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  have hm : ∀ (x : L') (c : L), (x ^ 8 = algebraMap L L' c ∨ x ^ 8 = -algebraMap L L' c) →
      x ∈ algebraicClosure L L' := by
    intro x c hx
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 8) (by norm_num) ?_
    rcases hx with hx | hx <;> rw [hx]
    · exact isIntegral_algebraMap
    · exact isIntegral_algebraMap.neg
  have hα : α ∈ algebraicClosure L L' := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [h1, ← map_ofNat (algebraMap L L') 2]
    exact isIntegral_algebraMap
  have hA := hm A _ (Or.inl h2)
  have hB := hm B _ (Or.inl h3)
  have hC := hm C _ (Or.inr h4)
  have hE := hm E _ (Or.inr h5)
  refine ⟨σ, ⟨α, hα⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, abv_100, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm

theorem field_tower_principle_algebraic_closure {L L' : Type} [Field L] [Field L'] (J : L →+* L') (u : Fin 4 → L)
    (hu : u 0 ≠ 0) (h : ValueGroupArithmetic.field_tower_principle_1 fun i => J (u i / u 0)) :
    ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap L L' (u i / u 0) := h
  have hM := field_tower_principle_relative_closure _ h'
  let φ : algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := field_tower_principle_map φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine field_tower_principle_descent β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]

end DedekindValuations_1

theorem field_valuation_property_1 : valuation_extension_condition_6 := by
  intro hG hDf hA hE h_loc_14091 hL L _ _ u hC hg hsum eva_108 hoff trace_bound_of_entry_bounds hat
  rcases hG ℂ L hC hg (DedekindValuations_1.curve_points_nonempty hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, map_ring_bifiltration_exp_mul_exp⟩
  · obtain ⟨i, k, hik⟩ := trace_bound_of_entry_bounds
    have tt := DedekindValuations_1.transcendental_of_adjoin_eq_top_2 t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, h_loc_5630⟩ := DedekindValuations_1.exists_primitive_polynomial_tuple t ht tt u eva_108
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ := DedekindValuations_1.transcendental_ratio_reduction t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop h_loc_5630 (DedekindValuations_1.order_aeval_eq_root_multiplicity_1 t ht tt) (DedekindValuations_1.exists_place_at_infinity t ht tt)
    exact (DedekindValuations_1.primitive_polynomial_tuple_bound hDf P h0 s1 s2 hcop mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos det_102).elim
  · obtain ⟨φ⟩ := DedekindValuations_1.ordered_family_iso_mul
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, h_mem_1423⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 map_ring_bifiltration_exp_mul_exp
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q rfl
    have h_loc_18718 := DedekindValuations_1.four_integer_conditions_at_place j φ.toRingHom hj u eva_108 hat
    have inj := j.injective
    have exists_local_modular_solution : LevelSeven_1.Com_101 D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (eva_108 i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := trace_bound_of_entry_bounds
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := bracket_quadratic_form_le.ker _ h0
        rw [← map_div₀] at hc
        have e1 : u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have h_loc_9582 := hE (PadicAlgCl 2) F D (fun i => j (u i)) exists_local_modular_solution bracket_quadratic_form_le definable_formula_exists_arrays eva_104 h_loc_18718
    obtain ⟨v, wed_100, hv1⟩ := DedekindValuations_1.exists_valuation_of_subring hC j h_mem_1423
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := DedekindValuations_1.four_integer_conditions_normalize h_loc_14091 φ D definable_formula_exists_arrays bracket_quadratic_form_le
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (eva_108 i)) h_loc_9582 v wed_100 hv1
    have blo_104 : ∀ c : ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have h_mem_1067 := DedekindValuations_1.low_genus_tuple_criterion hL (j'.comp j) blo_104 hC' hg' u hsum eva_108 hoff trace_bound_of_entry_bounds a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact DedekindValuations_1.field_tower_principle_algebraic_closure (j'.comp j) u (eva_108 0) h_mem_1067

end w_arith.distance_configuration_condition
