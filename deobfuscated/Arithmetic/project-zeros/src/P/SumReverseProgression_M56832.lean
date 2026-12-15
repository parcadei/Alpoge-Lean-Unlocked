module

public import P.ModelPairSubobject_M62985
public import P.LocalDegreeQuadraticEstimate_M13931
public import P.RelAntitoneRight_M18295
public import P.PowMulModByMonic_M83759
public import P.ValueDirectSumGeLogCard_M55779
public import P.AevalNeZeroOfInvariantSpecialization_M73654
public import P.ModelPairAverageEstimate_M90939

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone
open scoped ENNReal NNReal

namespace PolynomialMatrixMinors

theorem submodule_map_zero (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← int_102.Sub.ring_map_comp_compatible, h1, int_102.Sub.map_bot_1]

theorem sum_reverse_progression {M : Type} [AddCommMonoid M] {local_pair_relation b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation)
    (f : ℕ → M) :
    ∑ i ∈ pair_prime_index_set local_pair_relation b, f i = ∑ t ∈ Finset.range (2 * local_pair_relation / b), f (2 * local_pair_relation - t * b) := by
  unfold pair_prime_index_set
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * local_pair_relation / b * b = 2 * local_pair_relation := Nat.div_mul_cancel h_mem_1178
  refine Finset.sum_nbij' (fun s => 2 * local_pair_relation / b - s) (fun t => 2 * local_pair_relation / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * local_pair_relation / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem reverse_progression_mem {b t : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) (ht : t < 2 * F.local_pair_relation / b) :
    t * b + b ≤ 2 * F.local_pair_relation ∧ 2 * F.local_pair_relation - t * b ∈ pair_prime_index_set F.local_pair_relation b := by
  have hnb : 2 * F.local_pair_relation / b * b = 2 * F.local_pair_relation := Nat.div_mul_cancel h_mem_1178
  have h1 : (t + 1) * b ≤ 2 * F.local_pair_relation / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold pair_prime_index_set
  refine Finset.mem_image.2 ⟨2 * F.local_pair_relation / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem model_pair_image_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    (B : ℕ → SaturatedSiegelFamilyData A.M) {t : ℕ} (ht : t < 2 * F.local_pair_relation / b) (e : ℕ) :
    (A.disjoint_average_norm_dist_bounds ℓ ((B (2 * F.local_pair_relation - t * b)).b e)).map (F.block_integer_matrix b e) ≤
      (value_direct_sum_ge_log_card (A.pl ℓ).T (A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform))) (fun s => block_coefficient_matrix_1 F b (s * b)) t).map
        (block_coefficient_matrix_1 F b (t * b)) := by
  obtain ⟨hR, hi⟩ := reverse_progression_mem F hb h_mem_1178 ht
  rw [← polynomial_matrix_mul_lift F (m := t * b) hR e, ← int_102.Sub.ring_map_comp_compatible]
  apply int_102.Sub.map_monomial_1
  have hsub : 2 * F.local_pair_relation - (2 * F.local_pair_relation - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := lift_image_le_model_pair_image F hb h_mem_1178 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.disjoint_average_norm_dist_bounds ℓ ((B (2 * F.local_pair_relation - t * b)).b e)).map (lift F (t * b) e) ≤
      value_direct_sum_ge_log_card (A.pl ℓ).T (A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform))) (fun s => block_coefficient_matrix_1 F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have qua_113 : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.disjoint_average_norm_dist_bounds ℓ ((B (2 * F.local_pair_relation - t * b)).b e)).map (lift F (t * b) e)).map
        (block_coefficient_matrix_1 F b (s * b)) = ⊥ := by
      rw [int_102.Sub.ring_map_comp_compatible, polynomial_matrix_mul_lift_eq_zero F qua_113 e, submodule_map_zero]
    exact int_102.Sub.map_le_iff_le_comap_1.1 h0.le

theorem of_real_sum_le_sum_of_real (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end PolynomialMatrixMinors

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

open PolynomialMatrixMinors in
theorem local_pair_valuation_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) {B : ℕ → SaturatedSiegelFamilyData A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) :
    ENNReal.ofReal (1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) ≤
      A.local_matrix_error ℓ F.lie_coordinate_transform (F.model_pair_submodule b B) +
        ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have h_loc_23078 : A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform)) ∈ (A.pl ℓ).T.C _ := (A.prime_congruence_1 ℓ _).1.1
  have h_loc_7283 : (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map F.lie_coordinate_transform ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.matrix_mem_1 F.lie_coordinate_transform _ (A.prime_congruence_1 ℓ _).1.1
  have hBA : (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map F.lie_coordinate_transform ≤ A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform)) :=
    A.local_subspace_map ℓ F.lie_coordinate_transform _
  have hsplit := relative_sum_le_relative_value (A.pl ℓ).T h_loc_23078 h_loc_7283 hBA (fun s => block_coefficient_matrix_1 F b (s * b))
    (2 * F.local_pair_relation / b)
  have hN2 : 1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.local_pair_relation / b), (B (2 * F.local_pair_relation - t * b)).exi_111 *
        (((2 * F.local_pair_relation - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) := by
    unfold model_sequence_weight
    generalize (∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) = s
    rw [sum_reverse_progression hb h_mem_1178, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have h_loc_11950 : ∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.local_pair_relation / b),
        ∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B (2 * F.local_pair_relation - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sum_reverse_progression hb h_mem_1178]
  have hy : ∀ t ∈ Finset.range (2 * F.local_pair_relation / b),
      0 ≤ ∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B (2 * F.local_pair_relation - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (com_125.valuation_exponent_nonneg ℓ (hfin _) _ _)
    unfold prime_coordinate_weight_2
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) ≤
        A.local_matrix_error ℓ F.lie_coordinate_transform (F.model_pair_submodule b B) +
          ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.local_pair_relation / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, h_loc_11950, ENNReal.ofReal_sum_of_nonneg hy]
    refine (of_real_sum_le_sum_of_real _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((value_direct_sum_ge_log_card (A.pl ℓ).T (A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform))) (fun s => block_coefficient_matrix_1 F b (s * b)) t).map
          (block_coefficient_matrix_1 F b (t * b)))
        ((value_direct_sum_ge_log_card (A.pl ℓ).T ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map F.lie_coordinate_transform) (fun s => block_coefficient_matrix_1 F b (s * b)) t).map
          (block_coefficient_matrix_1 F b (t * b))) +
        ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B (2 * F.local_pair_relation - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := reverse_progression_mem F hb h_mem_1178 ht'
      have pri_105 : b ≤ 2 * F.local_pair_relation - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.local_degree_quadratic_estimate ℓ (hfin (2 * F.local_pair_relation - t * b)) hb pri_105 (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (PrimeMatrixPolynomials.rel_monotone_left _ (model_pair_image_bound F ℓ hb h_mem_1178 B ht' e)).trans
        (PrimeMatrixPolynomials.rel_antitone_right_1 _ (model_pair_average_estimate F ℓ hb h_mem_1178 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.local_pair_relation / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.local_pair_relation / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
