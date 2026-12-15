import P.AbsLieMatrixEntryLe_M65984
import P.IsTranscendenceBasisSumElim_M10181

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.X
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations NumberField
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
theorem prime_bound_of_iteration_1 {F : ℕ → ℕ} (g : PolynomialMethods.GradedFractionGenerators F) (f670928 : analytic_matrix_data.idempotent_component_hom) (lie_normalizer_bound : PolynomialMethods.M.scale_valuation_extension_condition F) : PolynomialMethods.M.polynomial_valuation_condition_14 (PolynomialMethods.mem_succ_of_bounded_iteration F) := by
  intro D M R sd lm inu_100
  have ch := g.exi_103 sd.1
  have lv := fun N => (canonical_heights D N).1
  let G := (fun γ : matrix_transformation_group D.n => γ.1 ^ 1) '' D.norm_kronecker_eq_mul M
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ F (F R) ∧ ∀ (A : Type) [CommRing A] W, (∀ g ∈ projective_filtration_family A '' G, Commute W g) →
      ∀ x, Commute W ((c : A) • ad D.L A x) := by
    refine ⟨(F R).factorial, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), g.factorial_mem_prime_of_log_norm_bound (F R), fun A _ W h x => ?_⟩
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨s, c, q, r⟩ := lie_normalizer_bound D M R sd lm inu_100 i
    choose! z hz using fun γ (m : γ ∈ s) => show ∃ z : ℤ, (z : ℚ) = (((F R).factorial : ℕ) : ℤ) * c γ by
      obtain ⟨w, e⟩ := Nat.dvd_factorial (c γ).pos ((PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (PolynomialMethods.M.exists_bounded_annihilator_rat (q γ m).2)).2.2.2.2.2.2 _ rfl).1
      exact ⟨w * (c γ).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
    generalize (((F R).factorial : ℕ) : ℤ) = t at hz
    have : t • D.L.c i = ∑ γ ∈ s, z γ • γ.1 := representation_ext (by
      rw [map_zsmul, ← show ad D.L ℚ (Pi.single i 1) = projective_filtration_family ℚ (D.L.c i) by simp [ad, Pi.single_apply], r, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun γ m => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ t, ← Int.cast_smul_eq_zsmul ℚ (z γ), hz γ m, smul_smul]; rfl)
    rw [smul_comm, Int.cast_smul_eq_zsmul, show t • (D.L.c i).map Int.cast = _ from (map_zsmul (projective_filtration_family A) t _).symm, this, map_sum]
    refine (Commute.sum_right _ _ _ fun γ m => ?_).smul_right _
    rw [map_zsmul]
    exact (h _ ⟨_, ⟨γ, (q γ m).1, pow_one _⟩, rfl⟩).smul_right _
  have c2 := PolynomialMethods.M.nat_abs_det_le g (show PolynomialMethods.ContainsSpecialLinear_1 (F R) from ch.1.trans ch.2.1) (sd.2.1.1.trans ch.2.1) (E := scaled_mul_mem_filtration D.L ℤ) (PolynomialMethods.M.abs_lie_matrix_entry_le g sd)
  replace c2 : ((scaled_mul_mem_filtration D.L ℤ).det * c).natAbs ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := (Int.natAbs_mul _ _).trans_le ((g.mul (F (F (F R))) c2).trans (by omega))
  have κ : ∀ (A : Type) [CommRing A], (scaled_mul_mem_filtration D.L A).det = ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (scaled_mul_mem_filtration D.L ℤ)).symm
  replace c0 : (scaled_mul_mem_filtration D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => killing_det_ne_zero (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, c2, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', exi_145⟩ _ _ w prime_dvd_of_deriv_eq_zero_of_residue_eq_zero => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, projective_filtration_family ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (exi_145 a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, projective_filtration_family ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (exi_145 b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : transform_compatible D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (projective_filtration_family A (u N)) →
      Commute π (projective_filtration_family A Δ') → (∀ γ ∈ D.norm_kronecker_eq_mul M, Commute π (projective_filtration_family A γ.1) ∧ ∃ d d' : matrix_transformation_group D.n, projective_filtration_family A ((d⁻¹ * γ ^ 1).1 - 1) * π = 0 ∧ inv_height_bound_iff_mul_mem d' * δ = δ * inv_height_bound_iff_mul_mem d ∧
        projective_filtration_family A (u N * d.1 - d'.1 * u N) * π = 0) → projective_filtration_family A (((scaled_mul_mem_filtration D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π is_compatible_lie_extension z p1 p2 projection_eq_of_bracket_eq_zero h => by
    have j : ∀ {Δ Δ' δ β}, projective_filtration_family ℚ Δ = p ^ i • δ → projective_filtration_family ℚ Δ' = p ^ i • β → δ * β = (1 : transform_compatible D.n ℚ) → projective_filtration_family A Δ * projective_filtration_family A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from representation_ext (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := exists_quartic_duplication_matrix (hc A) (exists_inverse_filtration_pair w is_compatible_lie_extension z).2 (exists_inverse_filtration_pair w is_compatible_lie_extension z).1 (j d1 d2 b') (j d2 d1 b) (is_transcendence_basis_sum_elim fun x => congrArg _ (representation_ext (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, ← aeval_preserves_congruence,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, ad_eq_structure_matrix (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 projection_eq_of_bracket_eq_zero (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, spe_100⟩ := h γ m
        refine ⟨map_pow (projective_filtration_family A) _ _ ▸ c.pow_right 1, projective_filtration_family A d.1, projective_filtration_family A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at spe_100⟩
        · have := congrArg (projective_filtration_family A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from representation_ext (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N is_compatible_lie_extension h => ?_, fun h j x x1 deformed_anticommutator l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos is_compatible_lie_extension (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, spe_100⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, filtration_eq_of_period_lattice z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at spe_100
      have := congrArg (projective_filtration_family (ZMod N')) (representation_ext (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact spe_100))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (projective_filtration_family _ _)] at this⟩
    rw [mul_one] at this
    choose Z int_109 using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (zpow_mul_mem_padic_int_iff this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.cyclotomic_exponents_compatible N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (int_109 x y)
    have a2 := zpow_mul_mem_padic_int_iff d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, is_compatible_lie_extension, h1, h2⟩ := proj f670928 D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) is_compatible_lie_extension.ne') p hp.one_lt.ne'
  obtain ⟨J, blo_104⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : transform_compatible D.n v.V := ∑ k, (⟨_, InvariantOrthogonalityConditions.exists_monic_of_mem_valuation_subrings v.V (h1 k).1⟩ : v.V) • projective_filtration_family _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (projective_filtration_family _ B : transform_compatible D.n _) = projective_filtration_family A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, InvariantOrthogonalityConditions.exists_monic_of_mem_valuation_subrings v.V (h1 k).1⟩ • projective_filtration_family A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (intermediate_field_of_polynomial_hypotheses (projective_filtration_family ℚ B)) → Commute (f.mapMatrix π) (projective_filtration_family _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, uniform_polynomial_criterion v D J α β → projective_filtration_family ℚ B = α - β → projective_filtration_family _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => zpow_mul_mem_padic_int_iff (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (commute_cast_adjoint (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, filtration_eq_of_period_lattice z0 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show intermediate_field_of_polynomial_hypotheses (p ^ i • β) = p ^ i • intermediate_field_of_polynomial_hypotheses β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (lift_mul_inv_and_inv_mul γ).1 ((canonical_heights D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, spe_100⟩ := h J γ a
        rw [one_mul] at spe_100
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ spe_100 (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (zpow_mul_mem_padic_int_iff this a b))
  choose Z int_109 using (w.cyclotomic_exponents_compatible (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (blo_104 ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x deformed_anticommutator] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (zpow_mul_mem_padic_int_iff d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (int_109 l b)
  obtain ⟨ε, le_one_sub_inv_mul⟩ := Int.dvd_natAbs.2 (dvd_refl ((scaled_mul_mem_filtration D.L ℤ).det * c))
  have iterate_two_pow_le_ack := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, le_one_sub_inv_mul] at iterate_two_pow_le_ack
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (dist_le_of_observable_family_close.T.inv_mem' _ (exists_fixed_tripotent_of_idempotent hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at iterate_two_pow_le_ack ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [blo_104, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * iterate_two_pow_le_ack + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end finite_scale_index.ValuationLinearAlgebra.X
