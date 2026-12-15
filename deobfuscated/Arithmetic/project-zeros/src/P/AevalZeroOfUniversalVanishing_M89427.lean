module
public import P.ImageTopEqPower_M50779
public import P.OneMatrixAction_M26162
public import P.PerturbedIntersectionBound_M88711

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace specialization_growth_condition_1
open DenseRationalPlaceSystem

section h_arg_6051
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def integral_transition_matrix_1 : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def transform_exponents (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def matrix_boundary_coordinates : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem augmented_vector_none (v : ι' → ℤ) : transform_exponents e v (e none) = 1 := by simp [transform_exponents]
theorem augmented_vector_some (v : ι' → ℤ) (j : ι') : transform_exponents e v (e (some j)) = v j := by simp [transform_exponents]

variable [Fintype ι']
theorem inclusion_mul_vec_none (u : ι' → ℤ) : (integral_transition_matrix_1 e).mulVec u (e none) = 0 := by simp [integral_transition_matrix_1, Matrix.mulVec, dotProduct]
theorem inclusion_mul_vec_some (u : ι' → ℤ) (j : ι') : (integral_transition_matrix_1 e).mulVec u (e (some j)) = u j := by
  simp only [integral_transition_matrix_1, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

def augment_integer_matrix {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (transform_exponents e v k) fun i => (integral_transition_matrix_1 e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem augmented_matrix_zero (k : ι) : augment_integer_matrix e v w k 0 = transform_exponents e v k := rfl
theorem augmented_matrix_succ (k : ι) (i : Fin n) :
    augment_integer_matrix e v w k i.succ = (integral_transition_matrix_1 e).mulVec (fun j => w j i) k := by simp [augment_integer_matrix]

theorem intersection_bound_none : perturbed_intersection_bound (augment_integer_matrix e v w) (e none) = 1 := by
  simp [perturbed_intersection_bound, Fin.sum_univ_succ, augmented_matrix_zero, augmented_matrix_succ, augmented_vector_none, inclusion_mul_vec_none]
theorem intersection_bound_some (j : ι') :
    perturbed_intersection_bound (augment_integer_matrix e v w) (e (some j)) = (if v j = 0 then 0 else 1) + perturbed_intersection_bound w j := by
  simp only [perturbed_intersection_bound, Fin.sum_univ_succ, augmented_matrix_zero, augmented_matrix_succ, augmented_vector_some, inclusion_mul_vec_some]

theorem sum_partial_sums_eq_weighted_sum_2 [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end h_arg_6051

variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ S') (A.disjoint_average_norm_dist_bounds ℓ S ⊔ int_102.Sub.homogeneous_gradient_estimate v (A.pl ℓ).T.o)

theorem eventually_reflects_inclusion_of_fg (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  DenseRationalPlaceSystem.image_top_eq_power (A := A) (ι := ι) ℓ ▸ (A.disjoint_average_norm_dist_bounds ℓ).monotone le_top

theorem local_lattice_map_eq_inf (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.disjoint_average_norm_dist_bounds ℓ (T.exi_108 (cast_int_matrix ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.disjoint_average_norm_dist_bounds ℓ T).exi_108 s := by
  simpa [DenseRationalPlaceSystem.image_top_eq_power] using A.local_lattice_map_eq_inf ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : MatrixSplittingConditions s r c d)
include h

theorem MatrixSplittingConditions.index_auxiliary_image_eq_local_error (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((prime_degree_bounds_map_cast_int_matrix s S).exi_108 (cast_int_matrix ℚ s)) S c = A.local_matrix_error ℓ s S := by
  rw [index, local_lattice_map_eq_inf, ← h.inf_comap_map_eq_sup _ (eventually_reflects_inclusion_of_fg ℓ S)]
  exact h.rel_inf_preimage_eq _ _ (eventually_reflects_inclusion_of_fg ℓ _) _

theorem MatrixSplittingConditions.index_invariant_under_matrix_map (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.exi_108 (cast_int_matrix ℚ s)) (T.exi_108 (cast_int_matrix ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, local_lattice_map_eq_inf, local_lattice_map_eq_inf, ← h.inf_preimage_sup_gradient]
  exact h.rel_inf_preimage_eq _ _ (eventually_reflects_inclusion_of_fg ℓ _) _

theorem MatrixSplittingConditions.auxiliary_image_eq_sup (S : A.M.Sub ι) :
    (prime_degree_bounds_map_cast_int_matrix s S).exi_108 (cast_int_matrix ℚ s) = S ⊔ int_102.Sub.homogeneous_gradient_estimate (fun k => (c k : ℚ)) ⊤ := by
  have := (h.derivation_valuation_bound_mono (Int.castRingHom ℚ)).inf_comap_map_eq_sup (M := A.M.toint_102) ⊤ (Z := S) (by rw [top_pow_eq_top]; exact le_top)
  rwa [top_pow_eq_top, top_inf_eq] at this

theorem MatrixSplittingConditions.matrix_map_sup_singleton (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => (u j : ℚ)) ⊤).exi_108 (cast_int_matrix ℚ s) =
      T.exi_108 (cast_int_matrix ℚ s) ⊔ int_102.Sub.homogeneous_gradient_estimate (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.derivation_valuation_bound_mono (Int.castRingHom ℚ)).inf_preimage_sup_gradient (M := A.M.toint_102) ⊤ T fun j => (u j : ℚ)
  rw [top_pow_eq_top, top_inf_eq, top_inf_eq] at this
  convert this using 3
  ext k; simp [Matrix.mulVec, dotProduct]

theorem MatrixSplittingConditions.exists_ratio_multiplier_of_codimension_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    Fin_101.eta_100 (M := A.M) (T.exi_108 (cast_int_matrix ℚ s)) = Fin_101.eta_100 T + 1 := by
  rw [← A.mass]; exact (h.derivation_valuation_bound_mono (Int.castRingHom ℚ)).relative_measure_map_formula A.M hc T

end Step

structure SuccessiveJoinChain (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  wedge_derivative_formula : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (Fin_101.eta_100 (T (i + 1)) - Fin_101.eta_100 (T i)) -
    ∑ j, Real.log (c j + perturbed_intersection_bound v j : ℕ)

omit [Fintype ι] in
theorem subspace_eq_of_is_empty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  subobject_ext fun x => by simp [Subsingleton.elim x 0, zero_mem]

theorem SuccessiveJoinChain.aeval_zero_of_universal_vanishing [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    SuccessiveJoinChain S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, subspace_eq_of_is_empty _ _, fun _ i => i.elim0, by simp, by simp⟩

theorem SuccessiveJoinChain.bound_of_adjoint_spectral_condition [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : MatrixSplittingConditions s (integral_transition_matrix_1 e) (transform_exponents e u) (matrix_boundary_coordinates e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : SuccessiveJoinChain (prime_degree_bounds_map_cast_int_matrix s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    SuccessiveJoinChain S a c (A.matrix_subspace_measure s S + X) (y + a (e none) * (Fin_101.eta_100 S - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix s S)) - Real.log (1 + c (e none)))
      (augment_integer_matrix e u v) (fun i => i.rec S fun i _ => (T i).exi_108 (cast_int_matrix ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hc : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_option, Fintype.card_congr e]
  have h_loc_6702 (k : ℕ) : Fin_101.eta_100 (M := A.M) ((T k).exi_108 (cast_int_matrix ℚ s)) = Fin_101.eta_100 (T k) + 1 := hs.exists_ratio_multiplier_of_codimension_one hc _
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, augmented_matrix_zero]
      exact h.first ▸ hs.auxiliary_image_eq_sup S
    · simp only [Fin.val_succ, augmented_matrix_succ]
      exact (congrArg _ (h.next i)).trans (hs.matrix_map_sup_singleton _ _)
  · show (T n).exi_108 (cast_int_matrix ℚ s) = ⊤
    rw [h.last, matrix_comap_top]
  · obtain ⟨o, rfl⟩ := e.surjective j
    refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji
    · rw [augmented_matrix_zero] at hji ⊢
      cases o with
      | none => simp [augmented_vector_none]
      | some j => rw [augmented_vector_some] at hji ⊢; exact hu j hji
    · rw [augmented_matrix_succ] at hji ⊢
      cases o with
      | none => exact absurd (inclusion_mul_vec_none e _) hji
      | some j => rw [inclusion_mul_vec_some] at hji ⊢; exact h.wedge_derivative_formula j i hji
  · rw [h.ind, DenseRationalPlaceSystem.matrix_subspace_measure, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · simp only [Fin.val_zero, augmented_matrix_zero]
      exact (h.first ▸ hs.index_auxiliary_image_eq_local_error ℓ S).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, augmented_matrix_succ]
      exact (hs.index_invariant_under_matrix_map ℓ _ _ _).symm
  · have hm (j : κ) : ((c (e (some j)) + perturbed_intersection_bound (augment_integer_matrix e u v) (e (some j)) : ℕ) : ℝ) =
        ((c (e (some j)) + if u j = 0 then 0 else 1) + perturbed_intersection_bound v j : ℕ) := by
      rw [intersection_bound_some, add_assoc]
    rw [sum_partial_sums_eq_weighted_sum_2 e a, sum_partial_sums_eq_weighted_sum_2 e, Fin.sum_univ_succ, intersection_bound_none]
    simp only [hm, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, h_loc_6702, Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

theorem SuccessiveJoinChain.evaluation_sum_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : SuccessiveJoinChain (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * Fin_101.eta_100 (U j) + Real.binEntropy (Fin_101.eta_100 (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.exists_prime_matrix n U v T hU h.first h.next h.last
  replace hX : X ≤ ENNReal.ofReal (int_real_matrix_pairing (Matrix.fromCols 1 v) w) := by rw [h.ind]; exact hX
  have hX' : X.toReal ≤ int_real_matrix_pairing (Matrix.fromCols 1 v) w := ENNReal.toReal_le_of_le_ofReal (stochastic_matrix_pairing_nonneg hw) hX
  have hc := block_matrix_entropy_bound hw h.wedge_derivative_formula c
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib] at hc ⊢
  linarith

end specialization_growth_condition_1
end Ari_102
