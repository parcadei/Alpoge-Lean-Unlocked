module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open IntermediateField Polynomial Module

section torus_action_condition
variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [CharZero F] [CharZero A]

noncomputable def generator_separation_polynomial {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) : A[X] :=
  ∑ k : Fin n, C (φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
    ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩) * X ^ (k : ℕ)

noncomputable def adjoined_generator {n : ℕ} (g : Fin n → A) (j : ℕ) : adjoin F (Set.range g) :=
  ⟨∑ k : Fin n, (j : A) ^ (k : ℕ) * g k, sum_mem fun k _ =>
    mul_mem (pow_mem (IntermediateField.natCast_mem _ j) _) (subset_adjoin F _ (Set.mem_range_self k))⟩

theorem nat_degree_embedding_difference_le {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) :
    (generator_separation_polynomial g φ ψ).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans k.2.le

theorem embedding_difference_ne_zero {n : ℕ} (g : Fin n → A) {φ ψ : adjoin F (Set.range g) →ₐ[F] A} (h : φ ≠ ψ) :
    generator_separation_polynomial g φ ψ ≠ 0 := by
  intro hP
  apply h
  apply adjoin_algHom_ext
  rintro x ⟨k, rfl⟩
  have hc : (generator_separation_polynomial g φ ψ).coeff k = φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
      ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    simp only [generator_separation_polynomial, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hP, coeff_zero] at hc
  exact sub_eq_zero.mp hc.symm

theorem eval_embedding_difference {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) (j : ℕ) :
    (generator_separation_polynomial g φ ψ).eval (j : A) = φ (adjoined_generator g j) - ψ (adjoined_generator g j) := by
  have hs : adjoined_generator (F := F) g j = ∑ k : Fin n, (j : adjoin F (Set.range g)) ^ (k : ℕ) *
      ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    apply Subtype.ext
    simp [adjoined_generator]
  rw [hs, map_sum, map_sum, ← Finset.sum_sub_distrib, generator_separation_polynomial, eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_natCast]
  ring

theorem exists_bounded_primitive_element_1 {n : ℕ} (g : Fin n → A) [FiniteDimensional F (adjoin F (Set.range g))] :
    ∃ j : ℕ, j ≤ finrank F (adjoin F (Set.range g)) ^ 2 * n ∧
      F⟮∑ k : Fin n, (j : A) ^ (k : ℕ) * g k⟯ = adjoin F (Set.range g) := by
  classical
  set E := adjoin F (Set.range g) with hE
  haveI : Fintype (E →ₐ[F] A) := Fintype.ofFinite _
  set m := finrank F E
  set encard_bounded_polynomial_pairs_le := (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).filter fun p => p.1 ≠ p.2
  set Q := ∏ p ∈ encard_bounded_polynomial_pairs_le, generator_separation_polynomial g p.1 p.2
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => embedding_difference_ne_zero g (Finset.mem_filter.mp hp).2
  have hcard : encard_bounded_polynomial_pairs_le.card ≤ m ^ 2 := by
    calc encard_bounded_polynomial_pairs_le.card ≤ (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).card := Finset.card_filter_le _ _
      _ = Nat.card (E →ₐ[F] A) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_eq_nat_card, sq]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left (card_algHom_le_finrank ..) 2
  have exists_weighted_homogeneous_monic_relation : Q.natDegree ≤ m ^ 2 * n := by
    calc Q.natDegree ≤ ∑ p ∈ encard_bounded_polynomial_pairs_le, (generator_separation_polynomial g p.1 p.2).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _p ∈ encard_bounded_polynomial_pairs_le, n := Finset.sum_le_sum fun p _ => nat_degree_embedding_difference_le g _ _
      _ = encard_bounded_polynomial_pairs_le.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ 2 * n := Nat.mul_le_mul_right _ hcard
  obtain ⟨j, hj⟩ : ∃ j : Fin (m ^ 2 * n + 1), Q.eval ((j : ℕ) : A) ≠ 0 := by
    by_contra! h
    exact hQ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (f := fun j : Fin (m ^ 2 * n + 1) => ((j : ℕ) : A))
      (fun a b hab => Fin.ext (Nat.cast_injective hab)) h (by rw [Fintype.card_fin]; omega))
  refine ⟨j, Nat.lt_succ_iff.mp j.2, ?_⟩
  have hinj : Function.Injective fun φ : E →ₐ[F] A => φ (adjoined_generator g j) := by
    intro φ ψ h
    by_contra eva_108
    have hp : (φ, ψ) ∈ encard_bounded_polynomial_pairs_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eva_108⟩
    have h_ne_zero_207 := Finset.prod_ne_zero_iff.mp (by rwa [eval_prod] at hj) (φ, ψ) hp
    rw [eval_embedding_difference] at h_ne_zero_207
    exact h_ne_zero_207 (sub_eq_zero.mpr h)
  have htop := (Field.primitive_element_iff_algHom_eq_of_eval' F A (fun _ => IsAlgClosed.splits _)
    (adjoined_generator g j)).mpr hinj
  have hl := congr_arg lift htop
  rw [lift_adjoin_simple, lift_top] at hl
  exact hl

end torus_action_condition

def integrality_bound (b : ℕ) : ℕ := 2 * b + (b ^ 3 + 1) * b

theorem arithmetic_point_mono {X a b s : ℕ} {y : integral_coordinate_family_1 s} (hX : 2 ≤ X) (hab : a ≤ b) (h : arithmetic_point_condition X a y) :
    arithmetic_point_condition X b y := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact (h χ r hr hχ).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hr) hab)

theorem nat_cast_le_pow_of_two_le {t : ℝ} (ht : 2 ≤ t) (c : ℕ) : (c : ℝ) ≤ t ^ c :=
  calc (c : ℝ) ≤ 2 ^ c := by exact_mod_cast (Nat.lt_two_pow_self).le
    _ ≤ t ^ c := pow_le_pow_left₀ (by norm_num) ht c

theorem integral_coordinate_power_sum_bound {X b s n j : ℕ} (g : Fin n → integral_coordinate_family_1 s) (hX : 2 ≤ X) (hn : n ≤ b) (hj : j ≤ b ^ 3)
    (hg : ∀ k, arithmetic_point_condition X b (g k)) :
    arithmetic_point_condition X (integrality_bound b) (∑ k : Fin n, (j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k) := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : (2 : ℝ) ≤ X * r := by nlinarith
  set t : ℝ := X * r
  have h_loc_5629 : ∀ k : Fin n, ‖χ ((j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k)‖ ≤ ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := by
    intro k
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul ?_ (hg k χ r hr hχ) (norm_nonneg _) (by positivity)
    have h1 : j ^ (k : ℕ) ≤ (b ^ 3 + 1) ^ b :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hc := nat_cast_le_pow_of_two_le ht (b ^ 3 + 1)
  have hb := nat_cast_le_pow_of_two_le ht b
  calc ‖χ (∑ k : Fin n, (j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k)‖
      = ‖∑ k : Fin n, χ ((j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k)‖ := by rw [map_sum]
    _ ≤ ∑ k : Fin n, ‖χ ((j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := Finset.sum_le_sum fun k _ => h_loc_5629 k
    _ = n * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ b * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ ≤ t ^ b * ((t ^ (b ^ 3 + 1)) ^ b * t ^ b) := by
      refine mul_le_mul hb (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hc b
    _ = t ^ integrality_bound b := by
      rw [integrality_bound, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem minpoly_bound_of_pointwise_bound (G : ℕ → ℕ) (hG : ∀ b, integrality_bound b ≤ G b) : degree_growth_condition G := by
  intro X b s n g hX hn hg exists_weighted_homogeneous_monic_relation
  haveI : FiniteDimensional (extension_index_2 s) (adjoin (extension_index_2 s) (Set.range fun k => (g k : integral_index_type s))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨j, hj, hadj⟩ := exists_bounded_primitive_element_1 (F := extension_index_2 s) (fun k => (g k : integral_index_type s))
  have h_loc_6251 : j ≤ b ^ 3 := hj.trans (by
    calc finrank (extension_index_2 s) (adjoin (extension_index_2 s) (Set.range fun k => (g k : integral_index_type s))) ^ 2 * n
        ≤ b ^ 2 * b := Nat.mul_le_mul (Nat.pow_le_pow_left exists_weighted_homogeneous_monic_relation 2) hn
      _ = b ^ 3 := by ring)
  set Θ : integral_coordinate_family_1 s := ∑ k : Fin n, (j : integral_coordinate_family_1 s) ^ (k : ℕ) * g k with h_arg_925
  have hΘ : (Θ : integral_index_type s) = ∑ k : Fin n, (j : integral_index_type s) ^ (k : ℕ) * (g k : integral_index_type s) := by
    simp [h_arg_925]
  refine ⟨Θ, arithmetic_point_mono hX (hG b) (integral_coordinate_power_sum_bound g hX hn h_loc_6251 hg), ?_, fun k => ?_⟩
  · have hint : IsIntegral (integral_parameter_space s) (Θ : integral_index_type s) := Θ.2
    have h1 : minpoly (integral_parameter_space s) Θ = minpoly (integral_parameter_space s) (Θ : integral_index_type s) :=
      (minpoly.algebraMap_eq Subtype.val_injective Θ).symm
    have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) hint
    have h3 : (minpoly (extension_index_2 s) (Θ : integral_index_type s)).natDegree =
        finrank (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ :=
      (adjoin.finrank (Algebra.IsIntegral.isIntegral _)).symm
    rw [h1, ← natDegree_map_eq_of_injective (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s)), ← h2, h3,
      hΘ, hadj]
    exact exists_weighted_homogeneous_monic_relation
  · rw [hΘ, hadj]
    exact subset_adjoin _ _ ⟨k, rfl⟩

theorem minimal_polynomial_sequence_principle : sequence_predicate_principle degree_growth_condition :=
  ⟨integrality_bound, fun G _ hG => minpoly_bound_of_pointwise_bound G hG⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
