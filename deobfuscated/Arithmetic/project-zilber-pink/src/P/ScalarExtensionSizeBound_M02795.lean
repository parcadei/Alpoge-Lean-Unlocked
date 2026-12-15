import Mathlib
import P.WeightedIrreducibilityBounds_M22481
import P.ExistsValuationAdaptedCoordinates_M14856

set_option autoImplicit false
namespace PolynomialMethods.analytic_descent_1.Pol_101
open Polynomial SiegelGeometry.scalar_extension_condition_1 finite_scale_index.H.IntermediateFieldIntegrals

def recursive_integral_bound : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * recursive_integral_bound n + 2

theorem power_series_lift_successor : ∀ n, integral_extension_bound_3 n (recursive_integral_bound n)
  | 0 => finite_scale_index.H.IntermediateFieldIntegrals.exists_valuation_adapted_coordinates
  | n + 1 => finite_scale_index.H.IntermediateFieldIntegrals.con_101 (power_series_lift_successor n)

theorem integral_bound_succ_le (n : ℕ) : recursive_integral_bound n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [recursive_integral_bound]
  | succ n ih => rw [recursive_integral_bound, pow_succ]; omega

theorem five_mul_integral_bound_le {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * recursive_integral_bound n ≤ PolynomialMatrix_4.E 2 R := by
  have a1 := integral_bound_succ_le n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * recursive_integral_bound n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have le_one_sub_inv_mul : 4 * (n + 1) ≤ 2 ^ R := by
    have := PolynomialMatrix_4.reduced_gram_coordinate_bound (x := R) hR
    nlinarith
  have iterate_two_pow_le_ack : 2 ^ 2 ^ R ≤ PolynomialMatrix_4.E 2 R := by
    refine le_trans ?_ (PolynomialMatrix_4.exp_bound_mono (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ PolynomialMatrix_4.E (0 + 1) R
    rw [PolynomialMatrix_4.growth_succ_1, PolynomialMatrix_4.initial_exponent]
    refine le_trans ?_ (PolynomialMatrix_4.refinement_mono_left (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos le_one_sub_inv_mul).trans iterate_two_pow_le_ack)

theorem scalar_extension_size_bound {n c : ℕ} (h : integral_extension_bound_3 n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, SiegelGeometry.scalar_extension_condition_1.finite_place_sum T (x i) Y (2 ^ Y)) →
    Module.finrank (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) (IntermediateField.adjoin (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) (Set.range x)) ≤ Y → (∀ φ : SiegelGeometry.scalar_extension_condition_1.divisor_section_space_1 T →+* ℂ, ∃ i, SiegelGeometry.scalar_extension_condition_1.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (SiegelGeometry.scalar_extension_condition_1.mem_valuation_subring_of_over T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : SiegelGeometry.scalar_extension_condition_1.mem_valuation_subring_of_over T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) (Set.range x)
  haveI : FiniteDimensional (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have h_loc_6950 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have tez_100 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have mixed_anticommutator_eq_scaled_delta : ∀ a, SiegelGeometry.scalar_extension_condition_1.finite_place_sum T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (SiegelGeometry.scalar_extension_condition_1.finite_place_sum.pol_100 _ fun i _ => ((SiegelGeometry.scalar_extension_condition_1.finite_place_sum.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (finsupp_weight_bound hY a (tez_100 i) hκ).1) (by positivity))).mono le_rfl (finsupp_weight_bound hY a le_rfl hκ).2
  have y2 : ∀ a, finrank_adjoin_le_card_of_galois_labels T (y a) ≤ Y := fun a => by
    haveI : Module.Free (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (h_loc_6950 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_le_4472 : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      SiegelGeometry.scalar_extension_condition_1.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * SiegelGeometry.scalar_extension_condition_1.val φ (v i) := fun F _ A φ v wed_100 a => by
    rw [place_val_linear_combination φ _ fun i _ => mul_mem (natCast_mem _ _) (wed_100 i)]
    exact Finset.sum_congr rfl fun i _ => by rw [residue_congr_mul φ (natCast_mem _ _) (wed_100 i), val_nat_cast, Nat.cast_pow]
  choose p p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul using fun a => box_parametrization_principle.binary_cubic_covariant_holds _ L T hT (y a) (mixed_anticommutator_eq_scaled_delta a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, ClosedProjectiveEmbedding ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (transpose_mul_form_eq_form_mul a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (mixed_anticommutator_eq_scaled_delta a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have curve_point_vanishing_of_fiber_hypotheses : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (ApproximateDerivation_1.lie_residual_commutes _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := eq_zero_of_grid_vanishing (Fin.val_injective.comp (Fintype.equivFin κ).injective) tez_100
      (Finset.univ.image fun (ι : E →ₐ[SiegelGeometry.scalar_extension_condition_1.matrix_submodule T] L) i => SiegelGeometry.scalar_extension_condition_1.val φ (ι ⟨x i, h_loc_6950 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (ApproximateDerivation_1.lie_residual_commutes _ L T hT ℂ).2 φ ((p a).map (eval_int_mv_polynomial T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show SiegelGeometry.scalar_extension_condition_1.val φ (eval_int_mv_polynomial T _) = _ from place_aeval φ (coordinate_mem_generated T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := exists_minpoly_factorization_by_conjugates (K := SiegelGeometry.scalar_extension_condition_1.matrix_submodule T) (y a)
    rw [projection_eq_of_bracket_eq_zero, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ SiegelGeometry.scalar_extension_condition_1.divisor_section_space_1 T) => map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((val_of_cross_mul _ (h1 i).matrix_relation_of_mem).trans (val_of_cross_mul φ (g1 _ (h1 i).matrix_relation_of_mem)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_le_4472 ℂ _ φ _ (fun i => g1 _ (h1 i).matrix_relation_of_mem) a).symm.trans r2
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 curve_point_vanishing_of_fiber_hypotheses
  refine ⟨N, n1, pow_mul Y 5 c ▸ power_growth_estimate_of_le_pow, fun 𝔪 h_ne_224 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (SiegelGeometry.scalar_extension_condition_1.mem_valuation_subring_of_over T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have psi_middle_block : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (SiegelGeometry.scalar_extension_condition_1.mem_valuation_subring_of_over T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (psi_middle_block _).1 ((map_natCast ψ N).trans (polynomial_bound_by_sixth_power _ (fun i => SiegelGeometry.scalar_extension_condition_1.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (eval_int_mv_polynomial T) (y a) = 0 := by rw [← eval_map, projection_eq_of_bracket_eq_zero, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, eval_int_mv_polynomial T ((p a).coeff k) ∈ SiegelGeometry.scalar_extension_condition_1.mem_valuation_subring_of_over T := fun k => aeval_mem_of_integral_coeffs _ (generator_mem_1 T) _
  have spe_100 : SiegelGeometry.scalar_extension_condition_1.val ψ (y a) = 0 := (h_le_4472 _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [val_of_cross_mul ψ (h1 i).1, (psi_middle_block _).2 (hx i _), mul_zero])
  have finite_prime_condition_of_max_valuation_diff := congrArg (SiegelGeometry.scalar_extension_condition_1.val ψ) e1
  rw [eval₂_eq_sum_range, place_val_linear_combination ψ _ fun k _ => mul_mem (e2 k) (pow_mem (mixed_anticommutator_eq_scaled_delta a).1 k), Finset.sum_range_succ'] at finite_prime_condition_of_max_valuation_diff
  simp only [residue_congr_mul ψ (e2 _) (pow_mem (mixed_anticommutator_eq_scaled_delta a).1 _), valuation_bound_of_curve_expansion ψ (mixed_anticommutator_eq_scaled_delta a).1, spe_100] at finite_prime_condition_of_max_valuation_diff
  rw [← place_aeval ψ (generator_mem_1 T)]
  simpa using finite_prime_condition_of_max_valuation_diff

theorem intermediate_field_continuity_4 : eval_zero_set_volume_zero := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := scalar_extension_size_bound (power_series_lift_successor n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, power_growth_estimate_of_le_pow.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (five_mul_integral_bound_le hR hn))), polynomial_bound_by_sixth_power⟩

end PolynomialMethods.analytic_descent_1.Pol_101
