import P.RestrictScalarsScalarMatrix_M50729
import P.NonemptySubspaceDegree_M55384

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem integral_multiplication_preserves_space {a : 𝓞 𝔽} (ha : a ≠ 0) : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_multiplication_matrix ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, multiplication_matrix_eq_scalar_lift ω E.b E.b_eq (ι := ι), ← E.st.map, int_102.Sub.map_unit_smul (IsUnit.mk0 _ ha'),
    int_102.Sub.map_one_1]

private theorem multiplication_matrix_kernel_eq_bot {a : 𝓞 𝔽} (ha : a ≠ 0) :
    int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_multiplication_matrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : cast_int_matrix ℚ (integral_multiplication_matrix ω ι b) * cast_int_matrix ℚ (integral_multiplication_matrix ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : cast_int_matrix ℚ (integral_multiplication_matrix ω ι b * integral_multiplication_matrix ω ι a) =
        cast_int_matrix ℚ (integral_multiplication_matrix ω ι b) * cast_int_matrix ℚ (integral_multiplication_matrix ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← integral_multiplication_matrix_mul, mul_comm, ← hb, multiplication_matrix_int_cast]
    ext i j
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_multiplication_matrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_multiplication_matrix ω ι a)) (int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_multiplication_matrix ω ι b)) ⊥) :=
        int_102.Sub.monotone_setoid_comap _ bot_le
    _ = ⊥ := by
        rw [int_102.Sub.matrix_pullback_comp, hinv, int_102.Sub.matrix_map_unit_smul (IsUnit.mk0 _ hN), int_102.Sub.comap_valuation_eq_one_iff_3]

theorem local_matrix_error_add_bound (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.local_matrix_error ℓ (integral_multiplication_matrix ω ι (a * b)) (E.st.e ι S) =
      A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S) + A.local_matrix_error ℓ (integral_multiplication_matrix ω ι b) (E.st.e ι S) := by
  have h := DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ (integral_multiplication_matrix ω ι a) (integral_multiplication_matrix ω ι b) (E.st.e ι S)
  rw [integral_multiplication_preserves_space E S hb, DenseRationalPlaceSystem.local_bound_matrix_image, multiplication_matrix_kernel_eq_bot ha, inf_bot_eq, DenseRationalPlaceSystem.local_image_bot,
    (A.pl ℓ).T.ree_100 bot_le, add_zero, ← integral_multiplication_matrix_mul] at h
  exact h

theorem finite_rank_valuation_bound (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.local_matrix_error ℓ (integral_multiplication_matrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * Fin_101.eta_100 S)) := by
  have h1 : cast_int_matrix ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [cast_int_matrix, Matrix.one_apply]
  rw [multiplication_matrix_int_cast, DenseRationalPlaceSystem.local_matrix_error_smul ℓ hq, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ (Matrix.one_mul 1), zero_add, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, h1,
    int_102.Sub.map_one_1, E.st.eta_100, Fintype.card_fin]

theorem local_matrix_error_ne_top_1 (hS : A.GeneratedSublattice (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempty_subspace_degree A
  exact DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ hS)

theorem log_residue_norm_formula (char : character_eq_mul_log_residue_norm) (hS : A.GeneratedSublattice (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.local_component_lifting (integral_multiplication_matrix ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * Fin_101.eta_100 S * log_residue_norm a := by
  obtain ⟨d⟩ := nonempty_subspace_degree A
  have hlg : Fin_101.eta_100 (E.st.e ι S) = finrank ℚ 𝔽 * Fin_101.eta_100 S := by rw [E.st.eta_100, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := multiplication_matrix_size_le ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := Fin_101.eta_100 (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.local_component_lifting (integral_multiplication_matrix ω ι x) (E.st.e ι S)) (Fin_101.eta_100 (E.st.e ι S)) C (Fin_101.subspace_measure_nonneg_1 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [DenseRationalPlaceSystem.local_component_lifting]
    rw [← (DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable _ _ hS)).tsum_add (DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.matrix_weight_eq_to_real, local_matrix_error_add_bound E S p hx hy,
      ENNReal.toReal_add (local_matrix_error_ne_top_1 E S hS p x) (local_matrix_error_ne_top_1 E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have h_loc_2541 := d.prime_degree_bounds_map_cast_int_matrix (integral_multiplication_matrix ω ι x) (E.st.e ι S) hS (multiplication_matrix_mul_vec_injective ω hx)
    rw [integral_multiplication_preserves_space E S hx] at h_loc_2541
    have h1 := hC₁ x hx
    have h2 := matrix_bound_le_of_row_sparse (integral_multiplication_matrix ω ι x)
    have h3 : Fin_101.eta_100 (E.st.e ι S) * Real.log (valued_linear_size (integral_multiplication_matrix ω ι x)) ≤ Fin_101.eta_100 (E.st.e ι S) * (lie_hom_of_commutator x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (Fin_101.subspace_measure_nonneg_1 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : cast_int_matrix ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [cast_int_matrix, Matrix.one_apply]
    have h0 : A.matrix_subspace_measure (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.local_component_lifting (integral_multiplication_matrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [DenseRationalPlaceSystem.local_component_eq_to_real (d.summable _ _ hS), multiplication_matrix_int_cast, DenseRationalPlaceSystem.auxiliary_space_log_estimate hq, h0, zero_add, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, h1,
      int_102.Sub.map_one_1, ENNReal.toReal_ofReal (mul_nonneg (Fin_101.subspace_measure_nonneg_1 _) (Real.log_nonneg tangent_size_one_of_height_axioms)), derivation_finset_prod,
      max_eq_right tangent_size_one_of_height_axioms]

end w_arith.AllDegreesForm_1
