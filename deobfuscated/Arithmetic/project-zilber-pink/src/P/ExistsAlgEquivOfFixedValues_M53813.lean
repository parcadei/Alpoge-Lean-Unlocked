import P.ExistsResidueSpecialization_M20525

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Polynomial IntermediateField NumberField Finset Filter
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
open Top.AbsoluteValueExtension

variable {p : ℕ} {a b : ℂ}
def exists_alg_equiv_of_fixed_values (v : Pad_200 p) (ρ : InvariantTensorStabilizer) : Pad_200 p := ⟨exists_computable_bound v.ν ρ, ρ⁻¹ * v.σ * ρ, is_nonarchimedean_induced_bound v.nonarchimedean_sum_le_one_mul _, ⟨v.hp.1, (congrArg v.ν (map_natCast _ p)).trans v.hp.2⟩,
  fun a => ⟨(congrArg v.ν (ρ.apply_symm_apply _)).trans (v.fr _).1, fun h => (congrArg v.ν (by
    rw [map_sub, map_pow]; exact congrArg (· - _) (ρ.apply_symm_apply _))).trans_lt ((v.fr (ρ a)).2 h)⟩⟩
theorem exists_monic_of_mem_valuation_subrings (v : Pad_200 p) (h : IsIntegral ℤ a) : v.ν a ≤ 1 := le_of_not_gt fun l => by
  obtain ⟨f, local_congruence_of_intertwining, e⟩ := h
  rw [eval₂_eq_sum_range, sum_range_succ, local_congruence_of_intertwining.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  refine (congrArg v.ν e).not_lt ?_
  rw [v.ν.map_neg, map_pow]
  exact sum_induction _ (fun x => v.ν x < _) (fun _ _ => abs_add_lt v.nonarchimedean_sum_le_one_mul) (v.ν.map_zero.trans_lt (by positivity)) fun i m => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (integer_specialization_nonvanishing v.nonarchimedean_sum_le_one_mul _)).trans_lt (pow_lt_pow_right₀ l (mem_range.1 m))
theorem valuation_nat_eq_prime_zpow (v : Pad_200 p) {t : ℕ} : v.ν t < 1 ↔ p ∣ t := ⟨fun h => by_contra fun c =>
  h.ne (Int.cast_natCast (R := ℂ) t ▸ exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (valuation_aeval_le_height_pow v) (Int.natCast_dvd_natCast.not.2 c)), fun ⟨s, e⟩ => by
    rw [e, Nat.cast_mul, map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.ν.nonneg _) (valuation_aeval_le_height_pow v) (weight_le_one_1 v.nonarchimedean_sum_le_one_mul s)⟩
theorem exists_derivation_extension_of_separable {F : Type} [Field F] [CharZero F] {y : F} (h : IsAlgebraic ℚ y) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ (D * y) := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 h).exists_integral_multiple
  refine ⟨(d * d).toNat, by have := mul_self_pos.2 d0; omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg d), ← zsmul_eq_mul, mul_smul]
  exact i.zsmul d
theorem is_integral_int_nat_cast {F : Type} [Ring F] (t : ℕ) : IsIntegral ℤ (t : F) := map_natCast (algebraMap ℤ F) t ▸ isIntegral_algebraMap
theorem algebraic_integer_cast_computable {x : ℚ} (h : IsIntegral ℤ (x : ℂ)) : ∃ z : ℤ, (z : ℚ) = x :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom Rat.cast_injective).1 h)
theorem integral_mul_sub_one_div {m : ℂ} (i : IsIntegral ℤ m) (m0 : m ≠ 0) (h : IsIntegral ℤ ((a - 1) / m)) (k : IsIntegral ℤ ((b - 1) / m)) :
    IsIntegral ℤ ((a * b - 1) / m) := by
  rw [show (a * b - 1) / m = m * ((a - 1) / m * ((b - 1) / m)) + (a - 1) / m + (b - 1) / m by field_simp; ring]
  exact ((i.mul (h.mul k)).add h).add k

theorem abs_norm_eq_prime : height_bound_condition_3 := fun K _ θ m h_loc_14783 m0 hm => by
  classical
  have : NumberField K := {}
  have com_124 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ fun _ => IsAlgClosed.splits _] at hα
  obtain ⟨c, c0, h_loc_10923⟩ := exists_derivation_extension_of_separable (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finite
    (Set.finite_range fun x : (K →ₐ[ℚ] ℂ) × (K →ₐ[ℚ] ℂ) => (x.2 θ - x.1 θ) / (m * c * (x.1 α - x.2 α)))
  have inj : ∀ φ ψ : K →ₐ[ℚ] ℂ, φ ≠ ψ → φ (θ + m * (r * (c * α))) - ψ (θ + m * (r * (c * α))) ≠ 0 := fun φ ψ ne e =>
    hr ⟨(φ, ψ), div_eq_of_eq_mul (mul_ne_zero (mul_ne_zero com_124 (Nat.cast_ne_zero.2 c0.ne')) (sub_ne_zero.2 (hα.ne ne))) (by
      simp only [map_add, map_mul, map_natCast] at e; linear_combination -e)⟩
  have ist_101 := (is_integral_int_nat_cast r).mul h_loc_10923
  generalize r * (c * α) = β at inj ist_101
  have ite_101 : ∀ (y : ℕ) (φ : K →ₐ[ℚ] ℂ), IsIntegral ℤ (φ (θ + m * β + m * y)) := fun y φ =>
    map_isIntegral_int φ ((h_loc_14783.add ((is_integral_int_nat_cast m).mul ist_101)).add ((is_integral_int_nat_cast m).mul (is_integral_int_nat_cast y)))
  have ite_102 : ∀ y : ℕ, IsIntegral ℤ ((θ + m * β + m * y - θ) / m) := fun y => by
    rw [add_assoc, add_sub_cancel_left, ← mul_add, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 m0.ne')]
    exact ist_101.add (is_integral_int_nat_cast y)
  generalize θ + m * β = η at inj ite_101 ite_102
  choose d d0 hd using fun φ : K →ₐ[ℚ] ℂ => exists_derivation_extension_of_separable (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) η).algHom φ).sub
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) η).algHom K.val)).inv
  choose w hw using @definable_formula_comp_1
  have ex : ∀ q : ℕ, ∃ y : ℕ, ∀ h : q.Prime, ¬ q ∣ m → ∀ φ : K →ₐ[ℚ] ℂ, ¬ (w h).ν (φ (η + m * y)) < 1 := fun q => by
    by_contra! z
    choose h nd φ l using z
    obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun y : Fin q => φ y) (by
      rw [Fintype.card_fin, AlgHom.card]; exact not_le.1 fun x => nd 0 (hm q (h 0) x))
    have := abs_sub_lt (w (h 0)).nonarchimedean_sum_le_one_mul (l x) (l y)
    rw [show φ x = φ y from e, ← map_sub, show η + m * (x : ℕ) - (η + m * (y : ℕ)) = ((m * ((x : ℕ) - (y : ℕ)) : ℤ) : K) by
      push_cast; ring, map_intCast, exists_adjoin_coeffs_of_valuation_cover (w (h 0)).nonarchimedean_sum_le_one_mul (h 0) (valuation_aeval_le_height_pow _) fun c => ((Nat.prime_iff_prime_int.1 (h 0)).dvd_or_dvd c).elim
        (fun c => nd 0 (Int.natCast_dvd_natCast.1 c)) fun c => ne (Fin.ext (by
          have := Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 (by omega)); omega))] at this
    exact this.false
  choose y hy using ex
  have padic_field_derivation : 0 < ∏ φ, d φ := prod_pos fun φ _ => d0 φ
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset y id (∏ φ, d φ).primeFactors (fun q h => (Nat.pos_of_mem_primeFactors h).ne')
    fun q h q' h' ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h) (Nat.prime_of_mem_primeFactors h')).2 ne
  have lim := tendsto_finset_prod (univ : Finset (K →ₐ[ℚ] ℂ)) fun φ _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (φ (η + m * Y))).add_const ((m * ∏ φ, d φ : ℕ) : ℂ)
  obtain ⟨s, s0, hs⟩ := ((eventually_gt_atTop 0).and ((Complex.continuous_re.tendsto _).comp lim |>.eventually_const_lt (u := 0) (by
    rw [zero_add, prod_const, ← Nat.cast_pow, Complex.natCast_re]; positivity))).exists
  obtain ⟨z, hz⟩ := algebraic_integer_cast_computable (x := Algebra.norm ℚ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) (by
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings]; exact IsIntegral.prod _ fun φ _ => ite_101 _ φ)
  replace hz : ∏ φ : K →ₐ[ℚ] ℂ, φ (η + m * (Y + (∏ φ, d φ) * s : ℕ)) = z := by
    rw [← Algebra.norm_eq_prod_embeddings, ← hz, map_intCast]
  have z0 : 0 < z := by
    have sc : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s0.ne'
    have := mul_pos (Nat.cast_pos.2 (pow_pos s0 (Fintype.card (K →ₐ[ℚ] ℂ)))) hs
    rwa [Function.comp, ← Complex.re_ofReal_mul, Complex.ofReal_natCast, Nat.cast_pow, ← card_univ, ← prod_const, ← prod_mul_distrib,
      (prod_congr rfl fun φ _ => ?_).trans hz, Complex.intCast_re, Int.cast_pos] at this
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul]
    field_simp; ring
  lift z to ℕ using z0.le
  refine ⟨_, z, ite_102 _, Int.natCast_pos.1 z0, hz, fun q hq derivation_eq_on_transcendence_basis nd => ?_⟩
  obtain ⟨φ, l⟩ : ∃ φ : K →ₐ[ℚ] ℂ, (w hq).ν (φ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) < 1 := by
    by_contra! x
    exact ((valuation_nat_eq_prime_zpow (w hq)).2 derivation_eq_on_transcendence_basis).ne (by
      rw [← Int.cast_natCast, ← hz, map_prod]; exact prod_eq_one fun φ _ => (exists_monic_of_mem_valuation_subrings _ (ite_101 _ φ)).antisymm (x φ))
  have degree_expression_le_exp : ¬ q ∣ ∏ φ, d φ := fun x => hy q hq nd φ (by
    obtain ⟨c, hc⟩ := ((Nat.ModEq.add (hY q (Nat.mem_primeFactors.2 ⟨hq, x, padic_field_derivation.ne'⟩)) (x.mul_right s).modEq_zero_nat)).dvd
    refine (congrArg _ ?_).trans_lt (abs_add_lt (w _).nonarchimedean_sum_le_one_mul l (b := ((m * c : ℤ) : ℂ) * q) (by
      rw [map_mul]; exact (mul_le_of_le_one_left ((w _).ν.nonneg _) (integer_specialization_nonvanishing (w _).nonarchimedean_sum_le_one_mul _)).trans_lt (valuation_aeval_le_height_pow _)))
    replace hc := congrArg (Int.cast : ℤ → ℂ) hc
    simp only [map_add, map_mul, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_sub, add_zero, id] at hc ⊢
    linear_combination m * hc)
  obtain ⟨ρ, hρ⟩ := ext K.val.toRingHom φ.toRingHom
  have c : val_166 (exists_alg_equiv_of_fixed_values (w hq) ρ) := let ⟨f, j, e⟩ := hw hq; ⟨f, ρ.trans j, fun _ => e _⟩
  replace l : (exists_alg_equiv_of_fixed_values (w hq) ρ).ν (K.val _) < 1 := (congrArg _ (hρ _)).trans_lt l
  generalize exists_alg_equiv_of_fixed_values (w hq) ρ = v at c l
  have u : ∀ ψ : K →ₐ[ℚ] ℂ, v.ν (ψ (η + m * (Y + (∏ φ, d φ) * s : ℕ))) < 1 → ψ = K.val := fun ψ x => by_contra fun ne => by
    have := mul_lt_one_of_nonneg_of_lt_one_right (exists_monic_of_mem_valuation_subrings v (hd ψ)) (v.ν.nonneg _) (abs_sub_lt v.nonarchimedean_sum_le_one_mul x l)
    simp only [map_add, map_mul ψ, map_mul K.val, map_natCast, add_sub_add_right_eq_sub] at this
    rw [← map_mul] at this
    exact degree_expression_le_exp (((valuation_nat_eq_prime_zpow v).1 ((congrArg v.ν (inv_mul_cancel_right₀ (inj _ _ ne) _).symm).trans_lt this)).trans (dvd_prod_of_mem _ (mem_univ _)))
  refine ⟨v, ⟨c, fun b hb ε e => ?_⟩, fun ψ ne => (exists_monic_of_mem_valuation_subrings v (ite_101 _ ψ)).eq_of_not_lt fun x => ne (u ψ x)⟩
  obtain ⟨L, le, _, _⟩ := exists_independent_descent K
  exact exists_approx_of_decomposition_invariant (F := ℚ) (a := (⟨b, le hb⟩ : L)) (is_nonarchimedean_induced_bound v.nonarchimedean_sum_le_one_mul L.val.toRingHom) hq.ne_zero ((congrArg v.ν (map_natCast _ q)).trans_lt (valuation_aeval_le_height_pow v))
    (fun σ i => Subtype.ext (DFunLike.congr_fun (u (L.val.comp (σ.toAlgHom.comp (inclusion le))) ((i _).trans_lt l)) (⟨b, hb⟩ : K))) e

theorem eval_eq_zero_of_mapped_theta_vanishing {R : Type} [CommRing R] [IsDedekindDomain R] {P J : Ideal R} (theta_conjugation_relation : P.IsMaximal) {c N : R} {r : ℕ}
    (blo_104 : Ideal.span {N} = P ^ r * J) (h : c ∉ P) (d : c ∣ N) : J ≤ Ideal.span {c} := by
  obtain ⟨y, i, hi, e⟩ := theta_conjugation_relation.exists_inv h
  exact Ideal.le_of_dvd ((Ideal.isCoprime_iff_exists.2 ⟨_, Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, i, hi, e⟩).pow_right.dvd_of_dvd_mul_left
    (blo_104 ▸ Ideal.dvd_span_singleton.2 (Ideal.mem_span_singleton.2 d)))

theorem integral_polynomial_relation_3 : integral_polynomial_condition_8 := fun dg k E p e m v τ _ exists_kernel_vector_detecting_rows coordinate_bound_of_growth ⟨e0, fr⟩ m0 cm => by
  classical
  obtain ⟨n, n0, hn⟩ := exists_uniform_stabilizer_power E
  have has_maximal_galois_displacement := Nat.one_lt_pow e0.ne' v.hp.1.one_lt
  have h_loc_3339 : p ∣ p ^ e := dvd_pow_self p e0.ne'
  generalize p ^ e = Q at fr has_maximal_galois_displacement h_loc_3339
  have m1 := Nat.sub_pos_of_lt (Nat.one_lt_pow n0.ne' has_maximal_galois_displacement)
  have pm : ¬ p ∣ Q ^ n - 1 := fun x => v.hp.1.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) (h_loc_3339.pow n0.ne')).1 x)
  have z := Complex.isPrimitiveRoot_exp _ m1.ne'
  generalize Complex.exp _ = ζ at z
  have sum_imaginary_smul_eq := (z.isIntegral m1).tower_top (A := ℚ)
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  obtain ⟨M, le, _, _⟩ := exists_independent_descent (E ⊔ ℚ⟮ζ⟯)
  have blo_106 := le (le_sup_right (a := E) (mem_adjoin_simple_self ℚ ζ))
  have tendsto_padic_of_pow_dvd_sub : τ ζ = ζ ^ Q := frobenius_eq_pow_of_root_of_unity v pm z.pow_eq_one (fr _ sum_imaginary_smul_eq.isAlgebraic)
  obtain ⟨K, _, map_affine_points⟩ : ∃ K : BoundedLieFiltration, FiniteDimensional ℚ K ∧ ∀ b, b ∈ K ↔ b ∈ M ∧ τ b = b :=
    ⟨M ⊓ (AlgHom.equalizer (exists_ring_realization_of_stabilizer τ) (AlgHom.id ℚ ℂ)).toIntermediateField fun b h => (map_inv₀ τ b).trans (congrArg _ h),
      .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left), fun _ => Iff.rfl⟩
  have kK : k ≤ K := fun b h => (map_affine_points b).2 ⟨le (le_sup_left (a := E) (exists_kernel_vector_detecting_rows h)), coordinate_bound_of_growth b h⟩
  have cyc : ∀ σ, bou_100 K σ → ∃ i : ℕ, ∀ b ∈ M, σ b = (τ ^ i) b := fun σ h => by
    obtain ⟨i, e⟩ := (mem_powers_iff_mem_zpowers.2 ((fixingSubgroup_fixedField (Subgroup.zpowers (exists_residue_specialization M τ))).le
      ((mem_fixingSubgroup_iff _ (exists_residue_specialization M σ)).2 fun b hb => Subtype.ext ((coe_residue_specialization M σ b).trans (h _ ((map_affine_points _).2 ⟨b.2,
        (coe_residue_specialization M τ b).symm.trans (congrArg _ ((mem_fixedField_iff _ _).1 hb _ (Subgroup.mem_zpowers _)))⟩))))))
    exact ⟨i, fun b h => (coe_residue_specialization M σ ⟨b, h⟩).symm.trans (by rw [← e]; simp only [← map_pow]; exact coe_residue_specialization M _ _)⟩
  have : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have ii : ∀ x, IsIntegral ℤ (ι x) := fun x => map_isIntegral_int K.val x.isIntegral_coe
  obtain ⟨P, ad_commutes_with_local_operators⟩ : ∃ P : Ideal (𝓞 K), ∀ x, x ∈ P ↔ v.ν (ι x) < 1 :=
    ⟨⟨⟨⟨{x | v.ν (ι x) < 1}, fun a b => (congrArg _ (map_add ι _ _)).trans_lt (abs_add_lt v.nonarchimedean_sum_le_one_mul a b)⟩, by simp⟩, fun c x h =>
      ((congrArg _ (map_mul ι c x)).trans (map_mul _ _ _)).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_right (exists_monic_of_mem_valuation_subrings v (ii c)) (v.ν.nonneg _) h)⟩, fun _ => Iff.rfl⟩
  have prime_measure_cutoff : ∀ t : ℕ, (t : 𝓞 K) ∈ P ↔ p ∣ t := fun t => by rw [ad_commutes_with_local_operators, map_natCast, valuation_nat_eq_prime_zpow]
  have P0 : P ≠ ⊥ := fun x => Nat.cast_ne_zero.2 v.hp.1.ne_zero (x.le ((prime_measure_cutoff p).2 dvd_rfl))
  have theta_conjugation_relation : P.IsMaximal := Ideal.IsPrime.isMaximal ⟨(Ideal.ne_top_iff_one _).2 (by simp [ad_commutes_with_local_operators]), fun {x y} h => by
    by_contra! c
    simp only [ad_commutes_with_local_operators, map_mul, not_lt] at h c
    exact h.not_ge (one_le_mul_of_one_le_of_one_le c.1 c.2)⟩ P0
  have coordinate_field_const : Ideal.absNorm P = Q := by
    let := Ideal.Quotient.field P
    have := P.finiteQuotientOfFreeOfNeBot P0
    have := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    refine le_antisymm (not_lt.1 fun l => FiniteField.X_pow_card_sub_X_ne_zero (𝓞 K ⧸ P) has_maximal_galois_displacement
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun x => ?_)
        (by rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ has_maximal_galois_displacement]))) ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eval_sub, eval_pow, eval_X, id, ← map_pow, sub_eq_zero, eq_comm, Ideal.Quotient.eq, ad_commutes_with_local_operators, map_sub, map_pow]
      exact (congrArg (fun y => v.ν (y - ι x ^ Q)) ((map_affine_points _).1 x.1.2).2).symm.trans_lt
        (fr (ι x) (ii x).tower_top.isAlgebraic (exists_monic_of_mem_valuation_subrings v (ii x)))
    · obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one Q n
      have z' := z.pow m1 (hc.trans (mul_comm _ _))
      let y : 𝓞 K := ⟨⟨ζ ^ c, (map_affine_points _).2 ⟨pow_mem blo_106 c, by
        rw [map_pow, tendsto_padic_of_pow_dvd_sub, pow_right_comm, ← pow_sub_one_mul (by omega), z'.pow_eq_one, one_mul]⟩⟩,
        (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 ((z.isIntegral m1).pow c)⟩
      have := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P y) fun x =>
        ((ad_commutes_with_local_operators _).1 (Ideal.Quotient.eq_zero_iff_mem.1 x)).ne (valuation_eq_one_of_pow_eq_one_1 (by omega) z'.pow_eq_one)
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq, ad_commutes_with_local_operators, map_sub, map_pow, map_one] at this
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (z'.dvd_of_pow_eq_one _ (eq_of_pow_eq_of_valuation_sub_lt_one v (m := Q - 1)
        (fun x => pm (hc ▸ x.mul_right c)) (by rw [pow_right_comm, z'.pow_eq_one, one_pow, one_pow]) v.ν.map_one this))
      have := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = m * (Q ^ n - 1) * ((Module.finrank ℚ K).factorial * (p * p)) := ⟨_, rfl⟩
  have is_compatible_lie_extension : 0 < N := hN ▸ mul_pos (mul_pos m0 m1) (mul_pos (Nat.factorial_pos _) (mul_pos v.hp.1.pos v.hp.1.pos))
  obtain ⟨J, is_admissible_sequence, blo_104⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {(N : 𝓞 K)})
    (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')) P
  generalize Multiset.count P _ = r at blo_104
  obtain ⟨π, h_loc_14093, h_loc_9111⟩ := Ideal.exists_mem_pow_notMem_pow_succ P P0 theta_conjugation_relation.ne_top 1
  obtain ⟨u, hu, y, hy, uy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.pow_sup_eq_top (n := 2) is_admissible_sequence))
  obtain ⟨a, t, ia, t0, ht, ha⟩ := dg K (u + π * y : 𝓞 K) N (RingOfIntegers.isIntegral_coe _) is_compatible_lie_extension fun q h l =>
    hN ▸ ((Nat.dvd_factorial h.pos l).mul_right _).mul_left _
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, ((u + π * y + b * N : 𝓞 K) : K) = a := by
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 ia
    exact ⟨b, by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast, hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')]
      exact add_sub_cancel _ _⟩
  have a1 : u + π * y + b * N - π ∈ P ^ 2 := by
    rw [show u + π * y + b * N - π = (1 - π) * u + b * N by linear_combination π * uy, hN]
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (pow_two P ▸ Ideal.mul_mem_mul ((prime_measure_cutoff p).2 dvd_rfl) ((prime_measure_cutoff p).2 dvd_rfl)))))
  have a2 : u + π * y + b * N - 1 ∈ J := by
    rw [show u + π * y + b * N - 1 = (π - 1) * y + b * N by linear_combination uy]
    exact add_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ (Ideal.dvd_span_singleton.1 ⟨_, blo_104.trans (mul_comm _ _)⟩))
  generalize u + π * y + b * N = a at ht ha a1 a2
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 ((P.sub_mem_iff_left (pow_one P ▸ h_loc_14093)).1 (Ideal.pow_le_self two_ne_zero a1))
  have is_term_binary_apply : t = Q * Ideal.absNorm A := by
    rw [← coordinate_field_const, ← map_mul, ← hA, Ideal.absNorm_span_singleton, ← Int.natAbs_natCast t]
    refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
    rw [Int.cast_natCast, ← ht, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  have exists_monic_division_degree_bound : ∀ c : ℕ, 0 < c → ¬ p ∣ c → c ∣ N → IsIntegral ℤ (((a : K) - 1) / c) := fun c c0 h d => by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (eval_eq_zero_of_mapped_theta_vanishing theta_conjugation_relation blo_104 ((prime_measure_cutoff c).not.2 h) (Nat.cast_dvd_cast d) a2)
    replace hx := congrArg (algebraMap (𝓞 K) K) hx
    rw [map_mul, map_sub, map_one, map_natCast] at hx
    exact (div_eq_of_eq_mul (Nat.cast_ne_zero.2 c0.ne') hx.symm).symm ▸ x.isIntegral_coe
  have pl : ∀ q, ∃ i : ℕ, q ∈ (Ideal.absNorm A).primeFactors → ¬ q ∣ N ∧ ∃ w : Pad_200 q, One w K ∧
      (∀ b ∈ M, w.σ b = (τ ^ i) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1 := fun q => by
    by_cases h : q ∈ (Ideal.absNorm A).primeFactors; swap
    · exact ⟨0, fun x => (h x).elim⟩
    obtain ⟨hq, d, -⟩ := Nat.mem_primeFactors.1 h
    have nd : ¬ q ∣ N := fun x => by
      obtain ⟨R, represents_uniformized_map, h1, h2⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq A d
      have rational_matrix_to_real_1 : (N : 𝓞 K) ∈ R := map_natCast (algebraMap ℤ (𝓞 K)) N ▸
        Ideal.mem_comap.1 (h1.ge (Ideal.mem_span_singleton.2 (Int.natCast_dvd_natCast.2 x)))
      rcases represents_uniformized_map.isPrime.mul_le.1 (blo_104.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 rational_matrix_to_real_1)) with l | l
      · obtain rfl := theta_conjugation_relation.eq_of_le represents_uniformized_map.ne_top (Ideal.IsPrime.le_of_pow_le (hP := represents_uniformized_map.isPrime) l)
        exact h_loc_9111 (((P ^ 2).sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ pow_two P ▸ mul_dvd_mul_left P h2))).1 a1)
      · exact (Ideal.ne_top_iff_one _).1 represents_uniformized_map.ne_top ((R.sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ h2.mul_left P))).1 (l a2))
    obtain ⟨w, o, hw⟩ := ha q hq (is_term_binary_apply ▸ d.mul_left Q) nd
    obtain ⟨i, hi⟩ := cyc _ o.exists_base_coordinates_of_galois_stable_line
    exact ⟨i, fun _ => ⟨nd, w, o, hi, hw⟩⟩
  choose i hi using pl
  rw [← Nat.prod_factorization_pow_eq_self (n := Ideal.absNorm A) (by rintro x; rw [x] at is_term_binary_apply; omega)] at is_term_binary_apply
  refine ⟨K, ‹_›, a, _, (Ideal.absNorm A).factorization, i, kK, exists_monic_division_degree_bound m m0 (v.hp.1.coprime_iff_not_dvd.1 cm.symm)
    (hN ▸ (dvd_mul_right _ _).mul_right _), is_term_binary_apply ▸ ht, ?_, fun q h => ?_⟩
  · obtain ⟨c, hc⟩ := algebraic_integer_cast_computable (x := (t - 1) / (Q ^ n - 1 : ℕ)) (by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast, ← ht]
      exact prod_induction _ (fun x => IsIntegral ℤ ((x - 1) / _)) (fun _ _ => integral_mul_sub_one_div (is_integral_int_nat_cast _) (Nat.cast_ne_zero.2 m1.ne'))
        (by simpa using isIntegral_zero) fun φ _ => by
          simpa using map_isIntegral_int φ (exists_monic_division_degree_bound _ m1 pm (hN ▸ (dvd_mul_left _ _).mul_right _)))
    have h1 : 1 ≡ t [MOD Q ^ n - 1] := Nat.modEq_iff_dvd.2 ⟨c, Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, hc, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m1.ne')]; simp)⟩
    have h2 := h1.trans (is_term_binary_apply ▸ Nat.ModEq.mul_left Q (Nat.ModEq.prod fun q h => Nat.ModEq.pow _ (show q ≡ Q ^ i q [MOD Q ^ n - 1] by
      obtain ⟨nd, w, -, hw, -⟩ := hi q h
      rw [z.eq_orderOf, ← (z.isOfFinOrder m1.ne').pow_eq_pow_iff_modEq, ← automorphism_pow_apply_of_power tendsto_padic_of_pow_dvd_sub, ← hw _ blo_106]
      exact (frobenius_eq_pow_of_root_of_unity w (fun x => nd (hN ▸ (x.mul_left _).mul_right _)) z.pow_eq_one (w.fr ζ).2).symm)))
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← pow_succ'] at h2
    have h3 := Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2)
    rw [Nat.pow_sub_one_mod_pow_sub_one] at h3
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero (by_contra fun x => (Nat.sub_pos_of_lt (Nat.one_lt_pow x has_maximal_galois_displacement)).ne' h3)
    rw [add_comm]
    exact hs ▸ pow_mul' τ n s ▸ hn _
  · obtain ⟨nd, w, o, hw, u⟩ := hi q h
    exact ⟨fun x => nd (x.trans (hN ▸ mul_dvd_mul (dvd_mul_right _ _) ((dvd_mul_left _ _).mul_left _))), w, o.mono kK,
      fun b h => hw b (le (le_sup_left (a := E) h)), u⟩

end finite_scale_index.has_prescribed_valuation_exponents
