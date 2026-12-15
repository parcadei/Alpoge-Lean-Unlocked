module

public import P.ValuationUnitChart_M63323
public import P.MvPolynomialMulBoundedAdd_M21302
public import P.WeightedNormMulLe_M32271
public import P.DerivationMinorTerm_M90944
public import P.ExistsQuarticDuplicationMatrix_M17836

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

section h_arg_383
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem map_homogeneous_image {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (filtered_piece_le_homogeneous_image ℓ ρ θ u x j) = filtered_piece_le_homogeneous_image ℓ ρ θ u (φ ∘ x) j := by
  simp [filtered_piece_le_homogeneous_image, exists_homogeneous_tensor_poly, map_sum, map_mul, map_pow, map_intCast]

def relation_polynomials {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  filtered_piece_le_homogeneous_image ℓ ρ θ u X

def indexed_relation_polynomials {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  filtered_piece_le_homogeneous_image ℓ ρ θ u fun o => o.elim 1 X

def cleared_substitution_polynomial {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (indexed_relation_polynomials ℓ ρ θ u) Δ

def cyc_100 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (relation_polynomials ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem aeval_filtered_piece {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (relation_polynomials ℓ ρ θ u j) = filtered_piece_le_homogeneous_image ℓ ρ θ u f j := by
  have h := map_homogeneous_image (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [relation_polynomials, h]
  congr 1
  funext o
  simp

theorem aeval_clear_denominators {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (integer_constraint_entry : A)
    (hY : aeval f Y = aeval f (rename some den) * integer_constraint_entry) :
    aeval f (cyc_100 ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u f)).toRingHom integer_constraint_entry := by
  rw [cyc_100, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (relation_polynomials ℓ ρ θ u) (P.coeff i)) = aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (relation_polynomials ℓ ρ θ u j)) = filtered_piece_le_homogeneous_image ℓ ρ θ u f from funext (aeval_filtered_piece ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem aeval_zero_of_minor_relation {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : Specialises_1 w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    number_field_absolute_value_condition_33.IntegralSpecialization.aeval_option_elim _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have house_zero_2 := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) house_zero_2
    simpa [Polynomial.coeff_map] using this)
  rw [number_field_absolute_value_condition_33.IntegralSpecialization.aeval_option_elim, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem aeval_homogeneous_scale {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem homogeneous_chart_apply {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (indexed_relation_polynomials ℓ ρ θ u j) = filtered_piece_le_homogeneous_image ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := map_homogeneous_image (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [indexed_relation_polynomials, h]
  congr 1
  funext o
  cases o <;> simp

theorem aeval_clear_denominator {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (cleared_substitution_polynomial ℓ ρ θ u den Δ) = aeval x den * aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [cleared_substitution_polynomial, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (indexed_relation_polynomials ℓ ρ θ u j)) = filtered_piece_le_homogeneous_image ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (homogeneous_chart_apply ℓ ρ θ u x)]

theorem homogeneous_image_coordinate (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    cone_coordinates_1 C j = T * algebraMap K L (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := map_homogeneous_image (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, cone_coordinates_1, filtered_piece_le_homogeneous_image, filtered_piece_le_homogeneous_image, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [exists_homogeneous_tensor_poly, local_bound_of_relation_and_growth.derivation_minor_term, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem aeval_rename_denominator (den : MvPolynomial ι ℤ) :
    aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem aeval_cone_coordinates_ne_zero (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (cone_coordinates_1 C) Δ ≠ 0 := by
  have h : aeval (cone_coordinates_1 C) Δ = aeval (R := ℚ) (cone_coordinates_1 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem aeval_homogeneous_transform_ne_zero (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (cleared_substitution_polynomial C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [aeval_clear_denominator]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => aeval_cone_coordinates_ne_zero C hΔ ?_
  rw [show cone_coordinates_1 C = fun j => T * algebraMap K L (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (homogeneous_image_coordinate C), aeval_homogeneous_scale hh,
    show (fun j => algebraMap K L (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ filtered_piece_le_homogeneous_image C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem cone_numerator_identity (hT : Transcendental K T) (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, eval_nested_mv_polynomial C (num o) = aeval (cone_coordinates_1 C) Δ * local_bound_of_relation_and_growth.derivation_minor_term T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : Specialises_1 w x) (hoff : aeval x (cleared_substitution_polynomial C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [aeval_clear_denominator] at hoff
  obtain ⟨has_matrix_derivative_at_ratio, h_ne_zero_829⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ has_matrix_derivative_at_ratio]
  have h_le_6967 : aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) C.Y = aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) (rename some C.den) * C.y := by
    rw [aeval_rename_denominator, C.exists_relation_nonzero_mod_residue.1]
  have ten_101 : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ has_matrix_derivative_at_ratio
  refine ⟨filtered_piece_le_homogeneous_image C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, h_ne_zero_829, ?_, fun o => ?_⟩
  · have hL := aeval_clear_denominators C.ℓ ρ θ u C.Y C.den C.F le_rfl (local_bound_of_relation_and_growth.derivation_minor_term T w) C.y h_le_6967
    have hF : eval_nested_mv_polynomial C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (local_bound_of_relation_and_growth.derivation_minor_term T w))).toRingHom C.y = eval_nested_mv_polynomial C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := aeval_zero_of_minor_relation hT hx hL
    rw [aeval_clear_denominators C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left ten_101
  · set d := (num o).natDegree
    have h_loc_17584 : ∀ g : Option ι → L', aeval g (aeval (relation_polynomials C.ℓ ρ θ u) Δ) = aeval (filtered_piece_le_homogeneous_image C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (relation_polynomials C.ℓ ρ θ u j)) = filtered_piece_le_homogeneous_image C.ℓ ρ θ u g from funext (aeval_filtered_piece _ ρ θ u g)]
    have h_loc_17728 : aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) (aeval (relation_polynomials C.ℓ ρ θ u) Δ) = aeval (cone_coordinates_1 C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) (relation_polynomials C.ℓ ρ θ u j)) = cone_coordinates_1 C from
          funext (aeval_filtered_piece _ ρ θ u (local_bound_of_relation_and_growth.derivation_minor_term T w))]
    have hL : aeval (local_bound_of_relation_and_growth.derivation_minor_term T w) (cyc_100 C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (relation_polynomials C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, aeval_clear_denominators C.ℓ ρ θ u C.Y C.den (num o) le_rfl (local_bound_of_relation_and_growth.derivation_minor_term T w) C.y h_le_6967,
        show (num o).eval₂ (aeval (filtered_piece_le_homogeneous_image C.ℓ ρ θ u (local_bound_of_relation_and_growth.derivation_minor_term T w))).toRingHom C.y = eval_nested_mv_polynomial C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, h_loc_17728, aeval_X]
      ring
    have h1 := aeval_zero_of_minor_relation hT hx hL
    rw [map_sub, aeval_clear_denominators C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      h_loc_17584, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ has_matrix_derivative_at_ratio
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (filtered_piece_le_homogeneous_image C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (filtered_piece_le_homogeneous_image C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end h_arg_383


section analytic_image_condition_3
open number_field_absolute_value_condition_33.IntegralSpecialization

theorem height_polynomial_bound_mono_1 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => bounded_of_lift h (hq.2 k)⟩

theorem height_bound_const_mul {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : Bounded_1 g P) (hq : height_polynomial_bound g' q) : height_polynomial_bound (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact mv_polynomial_mul_bounded_add hP (hq.2 k)⟩

theorem bounded_optional_variable {ι : Type} (o : Option ι) :
    Bounded_1 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (bounded_int_const (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact degree_coeff_bound_variable i

theorem bounded_coordinate_expansion {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    Bounded_1 (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (indexed_relation_polynomials ℓ ρ θ u j) := by
  have h_loc_5629 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded_1 (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * exists_homogeneous_tensor_poly ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : Bounded_1 s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := bounded_int_const (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact mv_polynomial_mul_bounded_add hC (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_optional_variable none)
      (bounded_optional_variable _)) (bounded_pow_1 (bounded_optional_variable _) ρ)) (bounded_optional_variable _))
  exact ((bombieri_lang_height_conjecture_holds_1 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_loc_5629).1

theorem integral_extension_of_polynomial_data (hW : ValuationUnitChart) (hI : integral_polynomial_condition) (hL : invariant_pair_family) (hV : cone_evaluation_after_clearing_minors) : integral_extension_condition_10 := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu wed_100 hX C
  obtain ⟨D₁, N, exists_finite_bihomogeneous_relations, eqn, base, product, rel, h_le_4494, h_le_6526, hh₁, hsep, h_mem_1469, hbase, height_bound_prod, scaled_root_bound, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, h_loc_679, hh₂, h_loc_6109, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun eva_108 => h ⟨i, eva_108⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact wed_100 (funext fun j => not_not.mp fun eva_108 => h ⟨j, eva_108⟩)
  obtain ⟨D₃, p, h_mem_2249, hpb, h_le_429, h_mem_1507, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.le_iterate_of_growth _ _) hX C D₂ num hb₂ hnb h_loc_679 hh₂ h_loc_6109 hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.iterate_le_size_add_mul h le_rfl
  have det_eq_weight_two_minor : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [det_eq_weight_two_minor] at h_mem_2249 hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.le_iterate_of_growth _ _
  have h_loc_19218 : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have h_loc_24293 : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have h_le_7586 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.thousand_le_majorant s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.lev_100 (hG.up (hG.lev_100 h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have h_loc_12244 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.lev_100 (hG.up (hG.lev_100 h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.mat_101 (hG.up h_le_7586 (by norm_num)) (hG.mat_101 h_loc_24293 h_loc_24293)
  have constantH_1 : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.lev_100 (hG.lev_100 hsB h_loc_19218) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.lev_100 e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := cone_coordinates_1 C with ht
  have h_ne_zero_829 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero h_le_6526 h_loc_679) h_le_429
  have exists_weighted_homogeneous_monic_relation : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul h_mem_1507).totalDegree h_ne_zero_829
  have h_loc_16728 : Δ.IsHomogeneous Δ.totalDegree := by rw [exists_weighted_homogeneous_monic_relation]; exact (hh₁.mul hh₂).mul h_mem_1507
  have ht₁ : aeval t D₁ ≠ 0 := aeval_cone_coordinates_ne_zero C h_le_6526
  have ht₂ : aeval t D₂ ≠ 0 := aeval_cone_coordinates_ne_zero C h_loc_679
  have ht₃ : aeval t D₃ ≠ 0 := aeval_cone_coordinates_ne_zero C h_le_429
  have com_102 : ∀ k, (Polynomial.C (D₂ * D₃) * exists_finite_bihomogeneous_relations k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have h_ne_zero_1059 : ∀ o, eval_nested_mv_polynomial C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * local_bound_of_relation_and_growth.derivation_minor_term X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * eval_nested_mv_polynomial C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have h_loc_7477 : Bounded_1 (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (cleared_substitution_polynomial C.ℓ ρ θ u C.den Δ) :=
    mv_polynomial_mul_bounded_add C.size.2.2.2.2 ((bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_le_4494.1 hb₂) h_mem_2249) _ (bounded_coordinate_expansion C.ℓ ρ θ u C.size.2.2.1))
  have h_loc_4702 : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.mat_101 (hG.up h_loc_12244 (by norm_num)) constantH_1
    have e2 := hG.lev_100 (hG.up h_loc_12244 (by norm_num)) e1
    have spe_100 := hG.lev_100 (hG.up hsB (by norm_num)) e2
    exact hG.up spe_100 (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * exists_finite_bihomogeneous_relations k, eqn, base, product, rel, cleared_substitution_polynomial C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, h_ne_zero_829, aeval_homogeneous_transform_ne_zero C h_ne_zero_829 h_loc_16728⟩, ⟨C.monic, h_mem_1469⟩, ?_, ?_, C.indep,
    C.minimal, h_ne_zero_1059, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => cone_numerator_identity hX C Δ _ h_ne_zero_1059 L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.le_iterate_of_growth _ _
    refine ⟨C.size.1.trans hsS, height_polynomial_bound_mono_1 hsS C.size.2.1,
      bounded_of_lift (hS (h_loc_12244.trans (hle (by norm_num)))) (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add h_le_4494.1 hb₂) h_mem_2249),
      fun o => height_polynomial_bound_mono_1 (hS (h2B.trans (hle (by norm_num))))
        (height_bound_const_mul (mv_polynomial_mul_bounded_add h_le_4494.1 h_mem_2249) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      bounded_of_lift (hS h_loc_4702) h_loc_7477, h_le_4494.2.1.trans (hS hs1),
      fun k => ⟨height_polynomial_bound_mono_1 (hS (h2B.trans (hle (by norm_num))))
        (height_bound_const_mul (mv_polynomial_mul_bounded_add hb₂ h_mem_2249) (h_le_4494.2.2.1 k).1),
        height_polynomial_bound_mono_1 (hS hs1) (h_le_4494.2.2.1 k).2⟩,
      fun k => bounded_of_lift (hS hs1) (h_le_4494.2.2.2.1 k), fun k hk => h_le_4494.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨h_loc_16728, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases h_loc_6109 o k with h | ⟨d, hd, h_le_545⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul h_mem_1507).mul h_le_545⟩
      rw [exists_weighted_homogeneous_monic_relation]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * eval_nested_mv_polynomial C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * exists_finite_bihomogeneous_relations (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * exists_finite_bihomogeneous_relations (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations (product q)) = _
      rw [height_bound_prod q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := scaled_root_bound k
    rw [← com_102 k] at h
    exact h
  · have h := hrel
    rw [← funext com_102] at h
    exact h
  · have h := hclosed
    rw [← funext com_102] at h
    exact h

end analytic_image_condition_3

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10
