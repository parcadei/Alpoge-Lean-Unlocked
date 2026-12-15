import P.PolynomialConditionOfAdjointRelation_M74797
import P.PolynomialExpressionBoundMapOfMonomial_M04302
import P.PolynomialBoundCondition_M68205
import P.IntermediateFieldSpecializationPrincip_M63826

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.Q
open MvPolynomial SiegelGeometry SiegelGeometry.scalar_extension_condition_1 Finset

theorem eq_zero_of_algebraic_map_zero {A B F : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [CommRing F] (ψ : B →+* F)
    (h : Function.Injective (ψ.comp (algebraMap A B))) {b : B} (hb : IsAlgebraic A b) (h0 : ψ b = 0) : b = 0 := by
  by_contra exi_122
  obtain ⟨p, p0, hp⟩ := hb
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  rw [e, map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ exi_122),
    ← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp
  have := congrArg ψ hp
  rw [map_add, map_mul, h0, zero_mul, zero_add, map_zero ψ] at this
  rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
  exact hq (h (this.trans (map_zero (ψ.comp (algebraMap A B))).symm))

theorem polynomial_dependence_of_relations {κ ι B : Type} [CommRing B] [IsDomain B] (ψ : B →+* ℂ) (ξ : κ → B) (j : ι → κ)
    (hi : AlgebraicIndependent ℚ fun i => ψ (ξ (j i)))
    (h : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ aeval (fun o => ξ (o.elim i j)) P = 0)
    (f : MvPolynomial κ ℤ) (hf : ψ (aeval ξ f) = 0) : aeval ξ f = 0 := by
  letI : Algebra (MvPolynomial ι ℤ) B := (aeval fun i => ξ (j i) : _ →ₐ[ℤ] B).toRingHom.toAlgebra
  have am : ∀ p, algebraMap (MvPolynomial ι ℤ) B p = aeval (fun i => ξ (j i)) p := fun _ => rfl
  have inj : Function.Injective (ψ.comp (algebraMap (MvPolynomial ι ℤ) B)) := by
    convert eval_int_mv_polynomial_injective hi using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp [am, eval_int_mv_polynomial]
  refine eq_zero_of_algebraic_map_zero ψ inj ?_ hf
  have al : ∀ i, IsAlgebraic (MvPolynomial ι ℤ) (ξ i) := fun i => by
    obtain ⟨P, P0, hP⟩ := h i
    refine ⟨optionEquivLeft ℤ ι P, (map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).2 P0, Eq.trans ?_ hP⟩
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (Polynomial.aeval (ξ i)).toRingHom.comp (optionEquivLeft ℤ ι).toAlgHom.toRingHom)
      (g := (aeval (fun o : Option ι => ξ (o.elim i j)) : _ →ₐ[ℤ] B).toRingHom) (fun a => by simp)
      fun o => by cases o <;> simp [am]) P
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_int (R := MvPolynomial ι ℤ) (A := B) a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (al i)

theorem closed_embedding_of_expression_bound {σ : Type} {d L : ℕ} {p : MvPolynomial σ ℤ} (h : finite_encoding_bound.PolynomialExpressionBound d L p) : ClosedProjectiveEmbedding p d L := fun t ρ h1 h2 => by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity)))
  rw [finite_encoding_bound.sum_nat_abs_coeff_le, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, Finsupp.prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ i ∈ m.support, ρ ^ m i := by
        simp only [norm_pow]
        gcongr with i
        exact h2 i
    _ ≤ ρ ^ d := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ h1 ((le_totalDegree hm).trans h.1)

theorem sum_smul_mul_prod_distrib {σ : Type} {l : MvPolynomial σ ℤ} (hl : l ∈ Submodule.span ℤ (Set.range X)) {A : Type} [CommRing A]
    (c : A) (y z : σ → A) : aeval (fun i => c * y i - z i) l = c * aeval y l - aeval z l := by
  induction hl using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | smul n a _ ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]; simp only [zsmul_eq_mul]; ring

theorem mat_100 (h0 : integral_differential_tensor_lattice) (h3 : binary_cubic_covariant) {m r X Z N : ℕ} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {S : Fin m → ℂ}
    {T : Fin r → L} {ξ : Fin m → L} {ev : divisor_section_space_1 T →+* ℂ} (dyadic_quadratic_valuation_bound : ProjectiveImageCriterion S X Z T ξ ev N) (hX : 2 ≤ X) (x : Fin m → ℂ)
    (hx : ∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f (9 * X ^ 3) (2 ^ (9 * X ^ 3)) → aeval ξ f = 0 → aeval x f = 0)
    (f : MvPolynomial (Fin m) ℤ) (hf : aeval ξ f = 0) : aeval x f = 0 := by
  classical
  by_contra hfx
  choose G extend_with_witnesses G2 using dyadic_quadratic_valuation_bound.poly
  obtain ⟨φ, hφ⟩ := (h0 _ L T dyadic_quadratic_valuation_bound.basis ℂ).1 fun i => aeval x (G i)
  have is_compatible_lie_extension : (N : L) ≠ 0 := Nat.cast_ne_zero.2 dyadic_quadratic_valuation_bound.pos.ne'
  have exists_symplectic_action_with_shift : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 dyadic_quadratic_valuation_bound.pos.ne'
  have := dyadic_quadratic_valuation_bound.basis.isAlgebraic_field
  let matrices_over_subring := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  have : FiniteDimensional (matrix_submodule T) matrices_over_subring :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have mem : ∀ i, ξ i ∈ matrices_over_subring := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have matrix_relation_of_mem : ∀ (g : L ≃ₐ[matrix_submodule T] L) i, g (ξ i) ∈ divisor_section_space_1 T := fun g i => by
    have := mul_mem (rat_cast_mem T (N : ℚ)⁻¹) ((dyadic_quadratic_valuation_bound.hs i).algebraic_adjoin_of_dimension_gap g).matrix_relation_of_mem
    rwa [map_mul, map_natCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ is_compatible_lie_extension] at this
  have ga : ∀ (g : L ≃ₐ[matrix_submodule T] L) (p : MvPolynomial (Fin m) ℤ), g (aeval ξ p) = aeval (fun i => g (ξ i)) p :=
    fun g p => RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (g : L →+* L).comp (aeval ξ : _ →ₐ[ℤ] L).toRingHom) (g := (aeval (fun i => g (ξ i)) : _ →ₐ[ℤ] L).toRingHom)
      (fun a => by simp) fun i => by simp) p
  let pt : (matrices_over_subring →ₐ[matrix_submodule T] L) → Fin m → ℂ := fun e i => val φ (e ⟨ξ i, mem i⟩)
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119⟩ := finite_encoding_bound.exists_bounded_span_polynomial (d := 1) (L := 1) (𝓔 := Set.range MvPolynomial.X)
    (by rintro _ ⟨i, rfl⟩; exact finite_encoding_bound.PolynomialExpressionBound.X i) (fun (e : {e // aeval (pt e) f = 0}) i => 1 * x i - pt e i)
    (fun e => by
      by_contra hh
      push Not at hh
      refine hfx (Eq.trans (congrArg (fun y => aeval y f) (funext fun i => ?_)) e.2)
      simpa [sub_eq_zero] using hh _ ⟨i, rfl⟩) univ
  have hc : (univ : Finset {e // aeval (pt e) f = 0}).card ≤ X :=
    (Fintype.card_subtype_le _).trans ((AlgHom.card (matrix_submodule T) matrices_over_subring L).le.trans dyadic_quadratic_valuation_bound.rank)
  have exists_minor_with_bounded_coordinates_1 : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast Nat.lt_two_pow_self.le
  have tez_100 : (1 : ℝ) ≤ 2 ^ X := one_le_pow₀ one_le_two
  have exists_affine_fourth_power_repr : ClosedProjectiveEmbedding l 1 ((2 ^ X) ^ 2) := (closed_embedding_of_expression_bound exists_square_decomposition_of_quartic).mono le_rfl (by
    rw [mul_one, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 hc).trans exists_minor_with_bounded_coordinates_1) 2)
  have z0 : ∀ {A : Type} [CommRing A], aeval (fun _ => (0 : A)) l = 0 := fun {A} _ => by
    simpa using sum_smul_mul_prod_distrib l1 (1 : A) (fun _ => 0) fun _ => 0
  have complex_linear_part_basis : aeval (fun i => (N : L) * ξ i) l = N * aeval ξ l := by
    have := sum_smul_mul_prod_distrib l1 (N : L) ξ fun _ => 0
    rwa [z0, sub_zero, funext fun i => sub_zero ((N : L) * ξ i)] at this
  have ha : finite_place_sum T (N * aeval ξ l) X ((2 ^ X) ^ 3) := complex_linear_part_basis ▸ (finite_place_sum.comp exists_affine_fourth_power_repr tez_100 dyadic_quadratic_valuation_bound.hs).mono (by omega) (le_of_eq (by ring))
  set a := (N : L) * aeval ξ l with h_loc_17518
  have h_loc_19056 : a ∈ matrices_over_subring := mul_mem (natCast_mem _ _) (aeval_mem_of_integral_coeffs matrices_over_subring mem l)
  have hd : finrank_adjoin_le_card_of_galois_labels T a ≤ X := by
    have := minpoly.natDegree_le (A := matrix_submodule T) (⟨a, h_loc_19056⟩ : matrices_over_subring)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans dyadic_quadratic_valuation_bound.rank
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h3 _ L T dyadic_quadratic_valuation_bound.basis a ha.1
  have height_aeval_le : ∀ {A : Type} [CommRing A] (y : Fin m → A), aeval y (∑ k ∈ range (finrank_adjoin_le_card_of_galois_labels T a + 1),
      aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) = ∑ k ∈ range (finrank_adjoin_le_card_of_galois_labels T a + 1),
        aeval (fun i => aeval y (G i)) (p.coeff k) * (N * aeval y l) ^ k := fun y => by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_mul, ← AlgHom.comp_apply, comp_aeval]; simp
  have nd : (p.map (eval_int_mv_polynomial T)).natDegree = finrank_adjoin_le_card_of_galois_labels T a := (p1.natDegree_map _).trans p2
  have co : ∀ k, (p.map (eval_int_mv_polynomial T)).coeff k = aeval T (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have key := hx (∑ k ∈ range (finrank_adjoin_le_card_of_galois_labels T a + 1), aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) (by
      have n1 : ClosedProjectiveEmbedding (C (N : ℤ) * l) 1 ((2 ^ X) ^ 3) := ((ClosedProjectiveEmbedding.C (N : ℤ)).mul exists_affine_fourth_power_repr).mono le_rfl (by
        rw [pow_succ' _ 2, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast dyadic_quadratic_valuation_bound.le) (by positivity))
      have two : (2 : ℝ) ≤ 2 ^ X := le_self_pow₀ one_le_two (by omega)
      refine (ClosedProjectiveEmbedding.pol_100 _ (D := X * X * X + X) (B := (2 ^ X) ^ (4 * X) * (2 ^ X) ^ (X * X) * (2 ^ X) ^ (3 * X))
        fun k hk => ?_).mono (by nlinarith [Nat.le_self_pow three_ne_zero X]) ?_
      · have hk' : k ≤ X := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hd
        have c1 : ClosedProjectiveEmbedding (p.coeff k) (X * X) ((2 ^ X) ^ (4 * X)) :=
          (transpose_mul_form_eq_form_mul X _ (one_le_pow₀ tez_100) ha k).mono (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hd)) (by
            rw [pow_mul]
            exact (pow_le_pow_left₀ (by positivity) (by rw [pow_succ' _ 3]; gcongr) _).trans
              (pow_le_pow_right₀ (one_le_pow₀ tez_100) hd))
        refine ((c1.comp tez_100 extend_with_witnesses).mul ((n1.pow k).mono (D' := X) (by omega) ?_)).mono (le_of_eq (by ring)) le_rfl
        rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ tez_100) hk'
      · have : ((range (finrank_adjoin_le_card_of_galois_labels T a + 1)).card : ℝ) ≤ 2 ^ X := by
          rw [card_range]; exact_mod_cast (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul hX hX, Nat.mul_le_mul_left (X * X) hX]))
    (by
      rw [height_aeval_le, funext G2, sum_congr rfl fun k _ => by rw [← co], ← nd, ← Polynomial.eval_eq_sum_range, projection_eq_of_bracket_eq_zero,
        Polynomial.eval_map_algebraMap, minpoly.aeval])
  rw [height_aeval_le] at key
  obtain ⟨a', a1, a2, a3⟩ := (h0 _ L T dyadic_quadratic_valuation_bound.basis ℂ).2 φ (p.map (eval_int_mv_polynomial T)) (N * aeval x l) (p1.map _)
    (fun k => co k ▸ aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T) _) (by
      rw [nd, ← key]
      exact sum_congr rfl fun k _ => by rw [co, place_aeval φ (coordinate_mem_generated T), funext hφ])
  rw [projection_eq_of_bracket_eq_zero, Polynomial.eval_map_algebraMap] at a2
  have : IsAlgClosure (matrix_submodule T) L := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a) a2
  have valuation_bound_polynomial_eval : ∀ q : MvPolynomial (Fin m) ℤ, aeval (pt (g.toAlgHom.comp matrices_over_subring.val)) q = val φ (g (aeval ξ q)) := fun q => by
    rw [ga, place_aeval φ (matrix_relation_of_mem g)]; rfl
  refine exi_119 ⟨g.toAlgHom.comp matrices_over_subring.val, by rw [valuation_bound_polynomial_eval, hf, map_zero, place_val_zero]⟩ (mem_univ _) ?_
  rw [sum_smul_mul_prod_distrib l1, one_mul, valuation_bound_polynomial_eval, sub_eq_zero]
  refine mul_left_cancel₀ exists_symplectic_action_with_shift ?_
  rw [← a3, ← hg, h_loc_17518, map_mul, map_natCast, residue_congr_mul φ (natCast_mem _ _) (by rw [ga]; exact aeval_mem_of_integral_coeffs _ (matrix_relation_of_mem g) l)]
  simp

theorem exists_polynomial_cutout_weight (sc : projective_image_with_power_bounds) (re : weighted_degree_sequence_condition.intermediate_field_specialization_principle) (h0 : integral_differential_tensor_lattice) (h3 : binary_cubic_covariant) : polynomial_analytic_condition := fun κ ι _ S j R hR hκ hi h => by
  classical
  let e := Fintype.equivFin κ
  obtain ⟨c, c1, c2⟩ := re _ R hR hκ
  obtain ⟨C', C1, card_common_zeros_le_of_not_dvd⟩ := sc _ c (E 1 R) (hR.E 1) (exists_alg_hom_of_relations 1 hκ) c1
  have has_prescribed_valuation_weights_1 : 2 ≤ R := le_trans (by norm_num) hR
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, -, exists_minor_with_bounded_coordinates_1, log_product_ratio_le_matrix_bound, dyadic_quadratic_valuation_bound⟩ := card_common_zeros_le_of_not_dvd ℂ (S ∘ e.symm) R has_prescribed_valuation_weights_1
  rw [exp_iterate_add] at C1
  have hb : 9 * X ^ 3 ≤ E 5 R := con_101 hR (Le.mono (j := 5) (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.hei_100 log_product_ratio_le_matrix_bound
    (Le.pow (Le.measure_singleton_eq_zero (le_expansion 4 R)) (Le.measure_singleton_eq_zero C1))) Le.exists_exponential_counting_parameters)))
  have weighted_product_pos_and_bound : ∀ {σ τ : Type} (k : σ → τ) (p : MvPolynomial σ ℤ) D B, ClosedProjectiveEmbedding p D B → ClosedProjectiveEmbedding (rename k p) D B :=
    fun k p D B hp t ρ h1 h2 => by rw [aeval_rename]; exact hp _ ρ h1 fun i => h2 _
  have is_compatible_lie_extension : (N : L) ≠ 0 := Nat.cast_ne_zero.2 dyadic_quadratic_valuation_bound.pos.ne'
  have matrix_relation_of_mem : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => by
    have := mul_mem (rat_cast_mem T (N : ℚ)⁻¹) (dyadic_quadratic_valuation_bound.hs i).matrix_relation_of_mem
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ is_compatible_lie_extension] at this
  have co : ∀ {σ : Type} (k : σ → Fin (Fintype.card κ)) (p : MvPolynomial σ ℤ),
      ((aeval (fun i => (⟨ξ (k i), matrix_relation_of_mem _⟩ : divisor_section_space_1 T)) p : divisor_section_space_1 T) : L) = aeval (ξ ∘ k) p := fun k p =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (divisor_section_space_1 T).subtype.comp (aeval (fun i => (⟨ξ (k i), matrix_relation_of_mem _⟩ : divisor_section_space_1 T)) : _ →ₐ[ℤ] divisor_section_space_1 T).toRingHom)
      (g := (aeval (ξ ∘ k) : _ →ₐ[ℤ] L).toRingHom) (fun a => by simp) fun i => by simp) p
  have exi_145 : ∀ p : MvPolynomial (Fin (Fintype.card κ)) ℤ, val ev (aeval ξ p) = aeval (S ∘ e.symm) p := fun p => by
    rw [place_aeval ev matrix_relation_of_mem, funext dyadic_quadratic_valuation_bound.eval_eq_quadratic_remainder]
  have up' : ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval ξ (rename e f) = 0 := fun f hf => by
    have := polynomial_dependence_of_relations ev (fun i => (⟨ξ (e i), matrix_relation_of_mem _⟩ : divisor_section_space_1 T)) j
      (by convert hi using 2 with i; rw [← val_of_cross_mul ev, dyadic_quadratic_valuation_bound.eval_eq_quadratic_remainder]; simp)
      (fun i => by
        obtain ⟨P, P0, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := h i
        refine ⟨P, P0, Subtype.ext ((co (fun o : Option ι => e (o.elim i j)) P).trans ?_)⟩
        rw [← aeval_rename]
        refine c2 _ L _ X X _ T ξ ev N dyadic_quadratic_valuation_bound (has_prescribed_valuation_weights_1.trans exists_minor_with_bounded_coordinates_1) le_rfl le_rfl _
          ((weighted_product_pos_and_bound _ _ _ _ scaled_corrections_mem_valuation_subring).mono exists_minor_with_bounded_coordinates_1 (pow_le_pow_right₀ one_le_two exists_minor_with_bounded_coordinates_1)) ?_
        rw [aeval_rename, ← BinaryPolynomial_1]
        exact congrArg (fun y => aeval y P) (funext fun o => by simp))
      f (by
        rw [← val_eq_hom ev, co e, ← aeval_rename, exi_145, aeval_rename, ← hf]
        exact congrArg (fun y => aeval y f) (funext fun o => by simp))
    rw [aeval_rename, ← co e, this]; rfl
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {f : MvPolynomial κ ℤ | ClosedProjectiveEmbedding f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0}).1
      (IsNoetherian.noetherian (R := MvPolynomial κ ℤ) _)
  refine ⟨𝓔, fun f hf => e1 hf, fun x hx f hf => ?_⟩
  have := mat_100 h0 h3 dyadic_quadratic_valuation_bound (has_prescribed_valuation_weights_1.trans exists_minor_with_bounded_coordinates_1) (x ∘ e.symm) (fun p p1 p2 => by
    rw [← aeval_rename]
    refine (Ideal.span_le (I := RingHom.ker (aeval x : _ →ₐ[ℤ] ℂ).toRingHom)).2 hx
      (show rename e.symm p ∈ Submodule.span _ _ from e2 ▸ Submodule.subset_span ⟨?_, ?_⟩)
    · exact (weighted_product_pos_and_bound _ _ _ _ p1).mono hb (pow_le_pow_right₀ one_le_two hb)
    · rw [aeval_rename, ← exi_145, p2, place_val_zero]) _ (up' f hf)
  rw [aeval_rename] at this
  exact Eq.trans (congrArg (fun y => aeval y f) (funext fun o => by simp)) this

end PolynomialMatrix_4.Q
