module
public import P.Sized_M75717
import P.ExistsFiniteBihomogeneousRelations_M87662
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem four_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem bounded_of_variable_or_constant {σ : Type} (b : ℕ) : Bounded_1 b (1 : MvPolynomial σ ℤ) := by
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem bounded_variable_mul {b : ℕ} (hb : 3 ≤ b) :
    Bounded_1 b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, Bounded_1 1 (X i : MvPolynomial (Fin 3) ℤ) := (bombieri_lang_height_conjecture_holds_1 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (bombieri_lang_height_conjecture_holds_1 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (bombieri_lang_height_conjecture_holds_1 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (bombieri_lang_height_conjecture_holds_1 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem etale_of_subsingleton_target {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open PolynomialLocalization_1 in
private theorem etale_localization_of_evaluation_kernel {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (eval2_smul_of_is_homogeneous : Function.Injective (v ∘ e) → Algebra.FormallySmooth (rat_adjoin_range (v ∘ e)) (induced_coefficient_subalgebra v e t) →
      Algebra.Smooth (generated_subring_at_level N (v ∘ e)) (polynomial_value_algebra v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have h_loc_17364 : (polynomial_value_hom v e t a.natAbs).Etale := (localized_quotient_coordinate_map v e t I hI a ha hu).1 het
  have hinj := injective_aeval_of_etale v e t a.natAbs h_loc_17364
  have h_inj_15 : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := formally_etale_coefficient_subalgebra v e t a.natAbs h_loc_17364 hinj
  have := eval2_smul_of_is_homogeneous h_inj_15 inferInstance
  have hU := formally_unramified_polynomial_value_algebra v e t N
  have h_mem_1411 : Algebra.Etale (generated_subring_at_level N (v ∘ e)) (polynomial_value_algebra v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : polynomial_value_hom v e t N = (algebraMap (generated_subring_at_level N (v ∘ e)) (polynomial_value_algebra v e t N)).comp (generated_subring_evaluation v e N) :=
    integer_polynomial_hom_ext_1 fun i => Subtype.ext (by
      change (polynomial_value_hom v e t N (X i) : K) = (generated_subring_evaluation v e N (X i) : K)
      rw [cast_polynomial_value_eq_aeval, cast_eval_eq_aeval_comp])
  have hθ : (polynomial_value_hom v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (etale_of_injective_aeval v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 h_mem_1411)
  exact (localized_quotient_coordinate_map v e t I hI (N : ℤ) hN' hu).2 hθ

theorem frame_polynomial_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B : ℕ} (hP : WeightedGeneratorSizeBound P s) (hsB : s ≤ B) (hlo_168 : polynomial_level_condition g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (h_le_6269 : ∀ f, Bounded_1 B (W f)) (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    (h_loc_20842 : ∀ E, Bounded_1 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n))
    (h_le_3899 : ∀ k, Bounded_1 B (ch k))
    (h_loc_9690 : ∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g))
    (h_loc_17854 : ∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2))
    (h_le_8577 : ∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient
      (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f i)))) : MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.1.2.1
  have hSA : smooth_at_level_of_formally_smooth G := hT.2.2.2.2.2.1
  let v : P.sta_100 → period_scalar_algebra g := fun l => period_fraction_map g (P.standard_monomial l)
  have hI : ∀ p, p ∈ P.valuation_approximation_of_dedekind ↔ aeval v p = 0 := by
    intro p
    rw [P.mem_ideal_iff_aeval_eq_zero, ← PolynomialLocalization_1.map_aeval_int (period_fraction_map g) P.standard_monomial p,
      map_eq_zero_iff _ (period_fraction_map g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact etale_of_subsingleton_target _
  have lie_103 : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, exists_chart_for_parameter_fiber, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.exists_affine_ratio_cover hlo_168.2.2.2.1 hlo_168.2.2.2.2.1
    hlo_168.2.2.2.2.2.2.2.1 hc W h_loc_9690 hW D h_loc_17854 hD ch h_le_8577 hch
  refine etale_localization_of_evaluation_kernel v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.valuation_approximation_of_dedekind hI hu a ha (het k f E)
    N lie_103 fun hinj pairing_sub_left => ?_
  obtain ⟨τ, _, y, hy, map_product_le_add_degree_1⟩ := hP.sized
  let NaturalMatrixEmbedding : FinitelyIndexedField := { K := period_scalar_algebra g, τ := τ, y := y, indep := hy }
  have h_lt_646 : B < G B := lt_prime_power_window hG B
  have h_le_5658 : G B ≤ G (G B) := hG.1 h_lt_646.le
  have h4 : 4 ≤ G B := four_le_prime_power_window_1 hG B
  have hcard : card P.sta_100 ≤ s := by
    have := map_product_le_add_degree_1.2.1
    rw [card_sum] at this
    omega
  have com_102 : ∀ l, Alg_102 B y (v l) := fun l => alg_111 hsB (map_product_le_add_degree_1.2.2 (Sum.inl l))
  have complex_function_pairing : ∀ F : MvPolynomial P.sta_100 ℤ, Bounded_1 B F → Alg_102 (G B) y (aeval v F) := fun F hF =>
    (h_loc_22492 NaturalMatrixEmbedding B P.sta_100).1 v (aeval v F) com_102 ⟨F, 1, hF, bounded_of_variable_or_constant B, by simp, by simp⟩
  have hinv : Alg_102 (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (h_loc_22492 NaturalMatrixEmbedding (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, bounded_of_variable_or_constant _, bounded_variable_mul (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [complex_function_pairing _ (h_le_3899 k), complex_function_pairing _ (h_loc_20842 E), complex_function_pairing _ (h_le_6269 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA NaturalMatrixEmbedding (G (G B)) (polynomial_grid g) (Option P.sta_100) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ pairing_sub_left N lie_103 hN
  · exact le_trans map_product_le_add_degree_1.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact alg_111 (by omega) (com_102 _)
  · exact le_trans map_product_le_add_degree_1.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact alg_111 (by omega) (com_102 l)

end w_arith.AbelianHeights_1.PolynomialRelations_11
