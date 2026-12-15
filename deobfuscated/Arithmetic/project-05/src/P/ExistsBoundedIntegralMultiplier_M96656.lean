import P.NonarchimedeanPlaceBound_M37235
import P.ExistsModularBoundInBall_M03497
import P.Jump_M35996

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField ExplicitBounds_1.torsion_conjecture ramification_subgroup_condition MvPolynomial w_arith.V.EffectiveForm_1
namespace place_compatibility_1

theorem coeff_unique_alg_equiv (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem exists_bounded_integral_multiplier {E : Type} [Field E] {g : ℕ} {t : E} (h : Exceptional_1 g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, h_ne_zero_173, ⟨-, hHs⟩, h_loc_19150⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 h_ne_zero_173
  have h_loc_11712 : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact h_loc_19150
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) h_loc_11712⟩
  rw [Polynomial.leadingCoeff, coeff_unique_alg_equiv]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end place_compatibility_1

open place_compatibility_1 in
theorem place_compatibility_law : place_compatibility_1 := by
  intro G G' blo_104 g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((blo_104.1.2 g).trans ((blo_104.1.le_jump_of_two_iterate_bounds g).trans (by simpa using blo_104.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] rational_alg_closure := IsAlgClosure.equiv ℚ E rational_alg_closure
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : rational_alg_closure →+* PadicAlgCl p := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] PadicAlgCl p).toRingHom
  let odd_box_size_mul_square := eA.comp (φ : E →+* rational_alg_closure)
  refine ⟨p, extended_valuation_subring odd_box_size_mul_square, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [valuation_subring_lt_one_iff, map_natCast]
    exact ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := exists_bounded_integral_multiplier (hV.2 t ht)
    have := norm_le_one_of_integral_2 (hci.map odd_box_size_mul_square.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, padic_norm_int_eq_one_1 p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := exists_approximate_frobenius_automorphism F odd_box_size_mul_square
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, ramification_of_norm_congruence odd_box_size_mul_square _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact exists_fixed_element_valuation_bound F φ eA

end Corollaries_1.LogCotangent_1
