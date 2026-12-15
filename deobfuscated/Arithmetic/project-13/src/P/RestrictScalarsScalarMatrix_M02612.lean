import P.DistLeOfRareResidueError_M31223
import P.ImageTopEqPower_M50779
import P.RelTriangle_M51352
import P.MemBotOfEmptyVariables_M47759
import P.IsAlgebraicOfMemAdjoin_M49428
import P.UniformTestBounds_M22142

section

open scoped ENNReal
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]

private theorem restrict_scalars_scalar_matrix (b : Basis n R S) (c : S) :
    exists_lift_of_reduction b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [exists_lift_of_reduction, h, Matrix.one_apply]

private theorem scalar_matrix_lift_mul [Fintype ι] (b : Basis n R S) (c c' : S) :
    exists_lift_of_reduction b (c • (1 : Matrix ι ι S)) * exists_lift_of_reduction b (c' • (1 : Matrix ι ι S)) =
      exists_lift_of_reduction b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [restrict_scalars_scalar_matrix, restrict_scalars_scalar_matrix, restrict_scalars_scalar_matrix, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem restrict_scalars_rational_matrix [Fintype ι] (b : Basis n R S) (r : R) :
    exists_lift_of_reduction b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [restrict_scalars_scalar_matrix, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem integral_basis_coordinates (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem map_reduction_lift_1 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : cast_int_matrix ℚ (exists_lift_of_reduction ω t) = exists_lift_of_reduction b (integer_matrix_to_field t) := by
  ext k i
  simp only [cast_int_matrix, exists_lift_of_reduction, integer_matrix_to_field, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, integral_basis_coordinates ω b hb]

end Cast

private theorem integer_matrix_smul_one {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [integer_matrix_to_field, h]

private theorem cast_smul_one_matrix {ι : Type} [DecidableEq ι] (q : ℤ) :
    cast_int_matrix ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : DenseRationalPlaceSystem} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem scalar_matrix_image_bound {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.disjoint_average_norm_dist_bounds ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.disjoint_average_norm_dist_bounds ℓ S).exi_108 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.local_lattice_map_eq_inf ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [cast_smul_one_matrix, int_102.Sub.matrix_map_unit_smul (Int.cast_ne_zero.2 hq).isUnit, int_102.Sub.comap_valuation_eq_one_iff_3,
      top_inf_eq,
    Ari_102.DenseRationalPlaceSystem.image_top_eq_power] at h

private theorem local_matrix_error_eq_rel {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (S : A.M.Sub κ)
    (ht : S.map (cast_int_matrix ℚ t) = S) (hs : S.map (cast_int_matrix ℚ s) = S) :
    A.local_matrix_error ℓ t S = (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have h_loc_4551 : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.disjoint_average_norm_dist_bounds ℓ S := (A.local_subspace_map ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.disjoint_average_norm_dist_bounds ℓ S).map s ≤ A.disjoint_average_norm_dist_bounds ℓ S := (A.local_subspace_map ℓ s S).trans_eq (by rw [hs])
  have h_loc_23015 : A.disjoint_average_norm_dist_bounds ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.prime_congruence_1 ℓ S).1).2.1
  have h_loc_14297 : (A.disjoint_average_norm_dist_bounds ℓ S).map t = A.disjoint_average_norm_dist_bounds ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf h_loc_4551 (int_102.Sub.map_monomial_1 t h_loc_23015)) ?_
    have hc : (A.disjoint_average_norm_dist_bounds ℓ S).exi_108 t ≤ (A.disjoint_average_norm_dist_bounds ℓ S).exi_108 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← int_102.Sub.matrix_pullback_comp]
      exact int_102.Sub.monotone_setoid_comap t (int_102.Sub.map_le_iff_le_comap_2.1 hXs)
    have combine_arithmetic_bounds : (A.pl ℓ).T.o.pow κ ⊓ (A.disjoint_average_norm_dist_bounds ℓ S).exi_108 t ≤ A.disjoint_average_norm_dist_bounds ℓ S :=
      (inf_le_inf_left _ hc).trans (scalar_matrix_image_bound ℓ hq S).ge
    rw [inf_comm, ← int_102.Sub.map_inf_comap]
    exact int_102.Sub.map_monomial_1 t combine_arithmetic_bounds
  rw [Ari_102.DenseRationalPlaceSystem.local_matrix_error, ht]
  refine MatrixSubspaces_1.rel_eq_of_inf_eq (A.pl ℓ).T.toRelativeSubmoduleMeasure ?_
  rw [inf_eq_right.2 h_loc_4551, h_loc_14297]

private theorem local_matrix_error_sum {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (polynomial_criterion_of_level_bounds : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (cast_int_matrix ℚ t) = S) :
    A.local_matrix_error ℓ s S + A.local_matrix_error ℓ t S = ENNReal.ofReal (padicValInt ℓ q * Fin_101.eta_100 S) := by
  have exists_det_difference_representation : int_102.Sub.exi_108 (cast_int_matrix ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc int_102.Sub.exi_108 (cast_int_matrix ℚ s) ⊥ ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ s) (int_102.Sub.exi_108 (cast_int_matrix ℚ t) ⊥) :=
          int_102.Sub.monotone_setoid_comap _ bot_le
      _ = int_102.Sub.exi_108 (cast_int_matrix ℚ (t * s)) ⊥ := by
          rw [int_102.Sub.matrix_pullback_comp]
          congr 1
          ext i j
          simp [cast_int_matrix, Matrix.mul_apply]
      _ = ⊥ := by
        rw [polynomial_criterion_of_level_bounds, cast_smul_one_matrix, int_102.Sub.matrix_map_unit_smul (Int.cast_ne_zero.2 hq).isUnit,
            int_102.Sub.comap_valuation_eq_one_iff_3]
  have h := Ari_102.DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ s t S
  have h_loc_2541 : Ari_102.DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S = S := ht
  have bounded_field_representation_one : A.local_matrix_error ℓ (1 : Matrix κ κ ℤ) S = 0 := Ari_102.DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ (Matrix.mul_one 1) S
  have h_loc_16501 : Ari_102.DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (1 : Matrix κ κ ℤ) S = S := by
    show S.map (cast_int_matrix ℚ 1) = S
    rw [cast_int_matrix, Matrix.map_one _ Int.cast_zero Int.cast_one, int_102.Sub.map_one_1]
  have hk : Ari_102.DenseRationalPlaceSystem.local_bound_matrix_image s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [exists_det_difference_representation, inf_bot_eq]
  rw [h_loc_2541, hk, Ari_102.DenseRationalPlaceSystem.local_image_bot, (A.pl ℓ).T.ree_100 bot_le, add_zero, hst,
    Ari_102.DenseRationalPlaceSystem.local_matrix_error_smul ℓ hq, bounded_field_representation_one, zero_add, h_loc_16501] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [Con_101 L]

private theorem lattice_valuation_difference_bound_1 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * Con_101.is_term_conditional_prod x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * Con_101.is_term_conditional_prod x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [Con_101.is_term_conditional_prod]
    linarith
  have h₂ : F y - F x ≤ c * Con_101.is_term_conditional_prod x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [Con_101.is_term_conditional_prod]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem lattice_lipschitz_estimate {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (wed_100 : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * Con_101.is_term_conditional_prod x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ Con_101.is_term_conditional_prod x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ Con_101.is_term_conditional_prod x y :=
        (Con_101.abs_val_sub_le_controlled_product y x).trans_eq (Con_101.controlled_product_with_indicator_comm y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg wed_100])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := Con_101.controlled_product_nonneg_1 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ wed_100]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem prime_integrality_theorem : scalar_stability := by
  intro differential_membership_iff hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with h_arg_8980
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [h_arg_8980] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [h_arg_8980] using h
  obtain ⟨a', ha'⟩ := hdvd
  have h_lt_1251 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have wed_100 : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by
    simp [h_arg_8980, padicValInt, Int.natAbs_abs]
  set t := exists_lift_of_reduction ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with h_arg_6956
  set s := exists_lift_of_reduction ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with h_arg_4937
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [h_arg_4937, h_arg_6956, scalar_matrix_lift_mul, mul_comm, ← ha', hqc, restrict_scalars_rational_matrix]
  have polynomial_criterion_of_level_bounds : t * s = q • 1 := by
    rw [h_arg_4937, h_arg_6956, scalar_matrix_lift_mul, ← ha', hqc, restrict_scalars_rational_matrix]
  have h_le_267 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (cast_int_matrix ℚ (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [map_reduction_lift_1 ω E.b E.b_eq, integer_matrix_smul_one, ← E.st.map,
        int_102.Sub.map_unit_smul hc'.isUnit,
      int_102.Sub.map_one_1]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.local_matrix_error ℓ s (E.st.e ι S) + A.local_matrix_error ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * Fin_101.eta_100 S) := by
    intro S
    rw [local_matrix_error_sum ℓ hq hst polynomial_criterion_of_level_bounds _ (h_le_267 a ha S), E.st.eta_100, hd, mul_assoc]
  have h_loc_16927 : ∀ S : E.B.M.Sub ι, A.local_matrix_error ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have h_loc_15979 : ∀ S : E.B.M.Sub ι, A.local_matrix_error ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (cast_int_matrix ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (cast_int_matrix ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.local_matrix_error ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [local_matrix_error_eq_rel ℓ hq hwu _ (hu S) (hw' S), local_matrix_error_eq_rel ℓ hq hwu _ (hu S') (hw' S')]
    exact MatrixSubspaces_1.rel_monotone_left _ ((A.disjoint_average_norm_dist_bounds ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have h_loc_6074 := hmono hst (h_le_267 a ha) (h_le_267 a' h_lt_1251)
  have h_loc_23008 := hmono polynomial_criterion_of_level_bounds (h_le_267 a' h_lt_1251) (h_le_267 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.local_matrix_error ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.local_matrix_error ℓ s (E.st.e ι S)).toReal with hG
  have h_monic_9 : Monotone F := fun S S' h => ENNReal.toReal_mono (h_loc_16927 S') (h_loc_6074 h)
  have h_measurable_43 : Monotone G := fun S S' h => ENNReal.toReal_mono (h_loc_15979 S') (h_loc_23008 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (h_loc_15979 S) (h_loc_16927 S),
        ENNReal.toReal_ofReal (mul_nonneg hc (Fin_101.subspace_measure_nonneg_1 S))] at h
    rw [Fin_101.val_eq_ratio_multiplier, ← h, hF, hG]
    ring
  have hlip := lattice_valuation_difference_bound_1 h_monic_9 h_measurable_43 hFG
  have h_loc_15247 : ∀ S', E.B.GeneratedSublattice S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal
        (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 S')),
      Fin_101.val_eq_ratio_multiplier]
  have key := lattice_lipschitz_estimate hc (Nat.cast_nonneg _) hlip _ h_loc_15247
      (fun S ε hε => (differential_membership_iff A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (h_loc_16927 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, Fin_101.val_eq_ratio_multiplier]

end w_arith.AllDegreesForm_1

end

section

open scoped Kronecker
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Matrix number_field_prime_condition_33

namespace PrimeIdealArithmetic

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem integral_multiplication_kronecker_identity {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    cast_int_matrix K (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ integral_multiplication_matrix_1 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [exists_lift_of_reduction, cast_int_matrix, integral_multiplication_matrix_1, Matrix.one_apply]
  · simp [exists_lift_of_reduction, cast_int_matrix, integral_multiplication_matrix_1, Matrix.one_apply, h]

theorem lift_integer_matrix_eq_cast {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : exists_lift_of_reduction b (integer_matrix_to_field t) = cast_int_matrix ℚ (exists_lift_of_reduction ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem ring_hom_eq_basis_sum {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem multiplication_matrix_intertwining {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
    (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : integral_basis_matrix P ω τ f * integral_multiplication_matrix_1 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * integral_basis_matrix P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [integral_basis_matrix, integral_multiplication_matrix_1, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, ring_hom_eq_basis_sum ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end PrimeIdealArithmetic

open PrimeIdealArithmetic in
theorem number_field_prime_theorem : prime_arithmetic_condition_1 := by
  intro hprime aev_102 A 𝔽 _ _ ω E h_loc_15541 π ι _ S
  classical
  obtain ⟨P, h_arg_12500⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* prime_field_alg_closure P := Pair.exists_residue_specialization ⟨P, h_arg_12500⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_arg_12500
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := exists_card_quotient_eq_prime_pow (P : ℕ) τ
  obtain ⟨a, b, ha0, analytic_polynomial_condition_of_special_linear, h_loc_878, hva, hvb, h_mem_1638⟩ := exists_nonzero_pair_bounded_norm_valuation (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := exists_matrix_of_kernel_annihilator (P : ℕ) ω τ hf h_mem_1638
  set V := integral_basis_matrix (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [integer_matrix_to_field, h]
    rw [e, matrix_action_smul, one_matrix_action]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [integer_matrix_to_field, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, matrix_action_smul, one_matrix_action, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuation_nested_eval_le : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map
      (cast_int_matrix ℚ (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, lift_integer_matrix_eq_cast ω E.b_eq]
  have hstab : ∀ c, UniformTestBounds X (integral_multiplication_matrix_1 ω c) := by
    intro c
    rw [UniformTestBounds, ← integral_multiplication_kronecker_identity]
    refine (A.relation_bound_map_int_matrix P _ _).1.trans ?_
    rw [valuation_nested_eval_le]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_loc_14589 : ∀ c : 𝓞 𝔽, c ≠ 0 → Fin_101.eta_100 X - Fin_101.eta_100
      (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S := by
    intro c hc
    have h2 := (A.relation_bound_map_int_matrix P (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuation_nested_eval_le, smul_eq c hc, integral_multiplication_kronecker_identity] at h2
    have hidx := aev_102 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X)
        (B := X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : Fin_101.eta_100 X = ((A.res P).M.rel X
        (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c))).toReal +
        Fin_101.eta_100 (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) := by
      rw [Fin_101.eta_100, hsplit, ENNReal.toReal_add (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (Fin_101.rel_ne_top_of_generic_fiberwise _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_loc_13050 : Fin_101.eta_100 X = (finrank ℚ 𝔽 : ℝ) * Fin_101.eta_100 S := by
    rw [hX, A.eventually_exists_bounded_ratio_multiplier_1, E.st.eta_100, Fintype.card_fin]
  have h_le_5901 : 0 ≤ Fin_101.eta_100 S := ENNReal.toReal_nonneg
  have height_bihomogeneous_le : ∀ i : ℕ, Fin_101.eta_100 (X.map (basis_image_matrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [basis_image_matrix, residue_basis_matrix, hτ]
    | succ i ih =>
      rw [← ih, ← h_loc_15541 P (basis_image_matrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [basis_image_matrix, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (exists_distinguishing_frobenius_element (P : ℕ) τ hf i.2 j.2
        (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (exists_distinguishing_frobenius_element (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := rank_kronecker_map_eq_sum (integral_multiplication_matrix_1 (K := prime_field_alg_closure P) ω) V
      (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (multiplication_matrix_intertwining ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, Fin_101.eta_100 (X.map (basis_image_matrix ι (V i))) = L := fun i => height_bihomogeneous_le i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have polynomial_degree_condition_holds_11 : V * integral_multiplication_matrix_1 (K := prime_field_alg_closure P) ω a = 0 := by
    rw [hV, multiplication_matrix_intertwining, h_loc_878]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have height_linear_forms_le := rank_kronecker_map_le V X polynomial_degree_condition_holds_11 (hstab a)
  have hca := h_loc_14589 a ha0
  have hei_109 := rank_kronecker_map_mono X C V hC
  have hcb := h_loc_14589 b analytic_polynomial_condition_of_special_linear
  have h_loc_13830 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_loc_16412 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast eq_zero_of_rat_mul_integral
  show Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) = Fin_101.eta_100 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * Fin_101.eta_100 S := by nlinarith
  have h2 : (f : ℝ) * Fin_101.eta_100 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end w_arith.AllDegreesForm_1

end

end
