module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.MapPolynomialLeOfMapVariableLe_M47436
public import P.MulVecInjectiveOfDetNeZero_M50673

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial
open scoped ENNReal

variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem local_matrix_error_mono (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.local_matrix_error ℓ P S' ≤ A.local_matrix_error ℓ P S := by
  classical
  have exists_det_difference_representation : S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ P) ⊥ = ⊥ := by
    have hb : A.disjoint_average_norm_dist_bounds ℓ (S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ P) ⊥) = ⊥ := by
      rw [DenseRationalPlaceSystem.map_inf_int_matrix_ker ℓ P S]
      exact Ari_102.polynomial_matrix_compatibility.inf_kernel_eq_bot_of_injective A ℓ hP (A.prime_congruence_1 ℓ S).1.1
    have hlg : Fin_101.eta_100 (S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ P) ⊥) = 0 := by
      rw [← (A.prime_congruence_1 ℓ _).2, hb]
      exact ((A.pl ℓ).T.bot_basis_and_rank (ι := ι)).2
    by_contra eva_108
    have hlt := Fin_101.subspace_measure_strict_mono (bot_lt_iff_ne_bot.mpr eva_108)
    rw [Fin_101.bottom_weight_eq_zero, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ int_102.Sub.exi_108 (cast_int_matrix ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, exists_det_difference_representation, sup_bot_eq]
  have key : (A.disjoint_average_norm_dist_bounds ℓ S).map P ⊓ A.disjoint_average_norm_dist_bounds ℓ (S'.map (cast_int_matrix ℚ P)) = (A.disjoint_average_norm_dist_bounds ℓ S').map P := by
    rw [← int_102.Sub.map_inf_comap, ← A.local_lattice_map_eq_inf ℓ P S (S'.map (cast_int_matrix ℚ P)), int_102.Sub.inf_comap_map_eq_sup, hS]
  have hm : A.disjoint_average_norm_dist_bounds ℓ (S'.map (cast_int_matrix ℚ P)) ≤ A.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ P)) :=
    (A.disjoint_average_norm_dist_bounds ℓ).monotone (int_102.Sub.map_monomial_1 _ h)
  have hle := RelativeSubmoduleMeasure.rel_inf_le_2 _ (A.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ P))) ((A.disjoint_average_norm_dist_bounds ℓ S).map P)
    (A.disjoint_average_norm_dist_bounds ℓ (S'.map (cast_int_matrix ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem ideal_average_estimate (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (blo_104 : (J.map (cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ J) ((A.disjoint_average_norm_dist_bounds ℓ J).map (rectangular_polynomial_matrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * Fin_101.eta_100 J) :=
  Loc.PolynomialReduction.local_relation_of_constant_ne_zero ℓ blo_104 hf

theorem relative_power_bound_1 (T : Closed_1) {I J : T.Sub ι} (hI : I ∈ T.C ι) (blo_104 : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic e J) ≤ e * T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.zero_stage_eq_self blo_104, sup_eq_right.mpr h]
    exact T.ree_100 le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J ≤ I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J :=
      sup_le_sup_left (T.span_power_bound_antitone_1 (by linarith) blo_104) I
    have h_le_7274 : I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J ≤ J := sup_le h (T.ackermann_iterate_bound _ (Nat.cast_nonneg n) J blo_104)
    rw [T.rel_add hle h_le_7274]
    have e1 : T.rel (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J) =
        T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J)
      rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have hlo_148 : T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) ≤ I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J := by
      rw [T.transform_sup _ hI (T.iterate_mem_ratio_closure 1 J blo_104), ← T.matrix_pow_prod_add_single _ _ blo_104]
      exact sup_le_sup_right (T.ackermann_iterate_bound _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) := by
      rw [e1, ← T.rel_transform_eq (n : ℝ) blo_104 (Sublattice.sup_mem hI (T.iterate_mem_ratio_closure 1 J blo_104))]
      calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J)
          ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J)) +
            T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J)) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J) := RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
        _ = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J)) := by rw [T.ree_100 hlo_148, add_zero]
    calc T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) + T.rel (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) J) (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) + T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) := by ring

theorem relative_rank_difference (T : Closed_1) {I J : T.Sub ι} (hI : T.PrincipalPartBasis I) (blo_104 : T.PrincipalPartBasis J) (h : I ≤ J) :
    T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) = ENNReal.ofReal (T.exi_111 J - T.exi_111 I) := by
  classical
  have hJ1 := blo_104.rel_transform_eq (t := 1) zero_le_one
  have hI1 := hI.rel_transform_eq (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have log_height_add_le_of_finrank_le := T.rel_add (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic 1 J ≤ I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) (sup_le h (T.ackermann_iterate_bound 1 zero_le_one J blo_104.1))
  have e2 : T.rel (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) (T.exists_uniform_valuation_bound_of_is_algebraic 1 J) = T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.exists_uniform_valuation_bound_of_is_algebraic 1 J)
    rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at e0
    rw [e0, ← T.rel_inf_right I (T.exists_uniform_valuation_bound_of_is_algebraic 1 J)]
    congr 1
    rw [← blo_104.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at log_height_add_le_of_finrank_le
  have hrk : 0 ≤ T.exi_111 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, log_height_add_le_of_finrank_le, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem interval_mass_eq_rank_sub (T : Closed_1) {I J : T.Sub ι} (hI : I ∈ T.C ι) (blo_104 : T.PrincipalPartBasis J) (h : I ≤ J) :
    T.rel J (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) = ENNReal.ofReal (T.exi_111 J - T.exi_111 I) := by
  classical
  have hJ1 := blo_104.rel_transform_eq (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have log_height_add_le_of_finrank_le := T.rel_add (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic 1 J ≤ I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) (sup_le h (T.ackermann_iterate_bound 1 zero_le_one J blo_104.1))
  have e2 : T.rel (I ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 J) (T.exists_uniform_valuation_bound_of_is_algebraic 1 J) = T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.exists_uniform_valuation_bound_of_is_algebraic 1 J)
    rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at e0
    rw [e0, ← T.rel_inf_right I (T.exists_uniform_valuation_bound_of_is_algebraic 1 J), ← T.rel_inf_right I (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι))]
    congr 1
    rw [← blo_104.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at log_height_add_le_of_finrank_le
  have eva_108 : T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (log_height_add_le_of_finrank_le.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.exi_111 I) = T.rel I (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι)) := ENNReal.ofReal_toReal eva_108
  have h_le_3796 : 0 ≤ T.exi_111 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ h_le_3796, log_height_add_le_of_finrank_le, hrk, ENNReal.add_sub_cancel_right eva_108]

theorem product_coeff_at_zero {σ : Type} [Fintype σ] (exists_continuous_polynomial_divided_difference : σ → ℤ) (hd : ∀ s, exists_continuous_polynomial_divided_difference s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, exists_continuous_polynomial_divided_difference s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s) ∣ q (Polynomial.C (exists_continuous_polynomial_divided_difference s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s) ∣
      q (Polynomial.C (∏ s, exists_continuous_polynomial_divided_difference s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, exists_continuous_polynomial_divided_difference s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem rel_eq_map_add_kernel (T : Closed_1) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ int_102.Sub.exi_108 r ⊥) (B ⊓ int_102.Sub.exi_108 r ⊥) := by
  classical
  have hKA : A' ⊓ int_102.Sub.exi_108 r ⊥ ≤ A' := inf_le_left
  have orbit_height : A' ⊓ (B ⊔ int_102.Sub.exi_108 r ⊥) = B ⊔ (A' ⊓ int_102.Sub.exi_108 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ int_102.Sub.exi_108 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← int_102.Sub.subspace_correspondence_map_sup, sup_eq_left.mpr h, int_102.Sub.inf_comap_map_eq_sup] at e0
    rw [e0, ← T.rel_inf_right A' (B ⊔ int_102.Sub.exi_108 r ⊥), orbit_height]
  have h2 : T.rel (B ⊔ (A' ⊓ int_102.Sub.exi_108 r ⊥)) B =
      T.rel (A' ⊓ int_102.Sub.exi_108 r ⊥) (B ⊓ int_102.Sub.exi_108 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ int_102.Sub.exi_108 r ⊥) B
    rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3, sup_comm] at e0
    rw [e0, ← T.rel_inf_right (A' ⊓ int_102.Sub.exi_108 r ⊥) B, ← T.rel_inf_right (A' ⊓ int_102.Sub.exi_108 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ int_102.Sub.exi_108 r ⊥)) (sup_le h hKA), h1, h2]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
