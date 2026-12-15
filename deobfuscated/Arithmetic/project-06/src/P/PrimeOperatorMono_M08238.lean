import P.SharpPairingEstimates_M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField

variable {A : MaskedCoefficientBounds} {ℓ : Nat.Primes}

private def atlas_prime_submodule (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (i : ℕ) : (A.exi_101 ℓ).T.toint_102.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.exi_101 ℓ).T.o

private theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101) {S S' : (A.exi_101 ℓ).T.toint_102.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem average_distance_le_annihilator_bound (S : A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ S ≤ (A.exi_101 ℓ).T.o := by
  rw [A.B.pointwise_eq, ← (A.exi_101 ℓ).image_top_eq_power]
  exact (A.exi_101 ℓ).disjoint_average_norm_dist_bounds.mono le_top

private theorem singleton_matrix_mul_2 (b c : A.Pol_101) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem unit_matrix_eq_smul_one (c : A.Pol_101) :
    integer_matrix_to_field (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [integer_matrix_to_field]

private theorem masked_prime_bound (c : A.Pol_101) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ A.B.disjoint_average_norm_dist_bounds ℓ S := by
  refine (A.B.matrix_bound ℓ _ S).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ?_)
  rw [unit_matrix_eq_smul_one]
  exact (int_102.Sub.map_smul_le _ _ S).trans_eq (int_102.Sub.map_one_1 S)

private theorem map_pow_le_pow_2 (c : A.Pol_101) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.exi_101 ℓ).T.o ≤ (A.exi_101 ℓ).T.o := by
  have h := masked_prime_bound (ℓ := ℓ) c ⊤
  rwa [A.B.pointwise_eq, (A.exi_101 ℓ).image_top_eq_power] at h

private theorem atlas_prime_submodule_antitone (a : A.Pol_101) {i j : ℕ} (h : i ≤ j) : atlas_prime_submodule A ℓ a j ≤ atlas_prime_submodule A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [atlas_prime_submodule, atlas_prime_submodule, pow_add, ← singleton_matrix_mul_2, A.B.op_mul]
  exact prime_operator_mono _ (map_pow_le_pow_2 _)

private theorem prime_submodule_le_sup (a : A.Pol_101) {Z : ℕ → A.M.Sub Unit} (int_109 : Monotone Z) {i r : ℕ} (hi : i < r) :
    masked_prime_submodule A ℓ a Z r ≤ A.B.disjoint_average_norm_dist_bounds ℓ (Z i) ⊔ atlas_prime_submodule A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (atlas_prime_submodule_antitone a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((masked_prime_bound _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (int_109 hj)))
  · exact le_sup_of_le_right ((prime_operator_mono _ (average_distance_le_annihilator_bound _)).trans (atlas_prime_submodule_antitone a hj))

private theorem padic_val_norm_pow (a : A.Pol_101) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem measure_bound_of_norm_valuation (a : A.Pol_101) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a i) (atlas_prime_submodule A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * Fin_101.eta_100 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * Fin_101.eta_100 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)) (Fin_101.subspace_measure_nonneg_1 S)
  have scalar : ∀ n : ℕ, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S) (atlas_prime_submodule A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [atlas_prime_submodule, A.B.scalar_test_bound ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, MaskedCoefficientBounds.dim]
    ring_nf
  have hle : atlas_prime_submodule A ℓ a (i + 1) ≤ atlas_prime_submodule A ℓ a i := atlas_prime_submodule_antitone a (Nat.le_succ i)
  have key := (A.exi_101 ℓ).T.rel_add (A := A.B.disjoint_average_norm_dist_bounds ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a i ⊓ atlas_prime_submodule A ℓ a (i + 1) =
      A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ atlas_prime_submodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.exi_101 ℓ).T.rel_inf_right, (A.exi_101 ℓ).T.rel_inf_right, ← e, (A.exi_101 ℓ).T.rel_inf_right, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem local_multiplier_relation_bound (a : A.Pol_101) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0) ≤
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ atlas_prime_submodule A ℓ a i)
        (A.B.disjoint_average_norm_dist_bounds ℓ (Z i) ⊔ atlas_prime_submodule A ℓ a (i + 1)) := by
  set P := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ atlas_prime_submodule A ℓ a i
  set Y := A.B.disjoint_average_norm_dist_bounds ℓ (Z i)
  set C := atlas_prime_submodule A ℓ a (i + 1)
  have wed_100 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ atlas_prime_submodule A ℓ a i := atlas_prime_submodule_antitone a (Nat.le_succ i)
  have exi_200 := (A.exi_101 ℓ).T.rel_triangle_1 P (Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C) C
  rw [(A.exi_101 ℓ).T.rel_sup_right_1, measure_bound_of_norm_valuation a ha U i, measure_bound_of_norm_valuation a ha (Z i) i] at exi_200
  have orbit_height : Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ atlas_prime_submodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.exi_101 ℓ).T.rel P (Y ⊓ atlas_prime_submodule A ℓ a i ⊔ C) = (A.exi_101 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.exi_101 ℓ).T.rel_eq_of_inf_eq ?_
    rw [orbit_height, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ atlas_prime_submodule A ℓ a i)]
  rw [hP] at exi_200
  refine le_trans ?_ (tsub_le_iff_right.2 exi_200)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg wed_100 (Fin_101.subspace_measure_nonneg_1 _))]
  rcases le_total (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem ideal_divisibility_condition_holds : masked_prime_rel_lower_bound := by
  intro A ℓ a Z r U ha int_109
  set X := masked_prime_submodule A ℓ a Z r
  set V := A.B.disjoint_average_norm_dist_bounds ℓ U
  set W : ℕ → (A.exi_101 ℓ).T.toint_102.Sub Unit := fun i => V ⊓ (X ⊔ atlas_prime_submodule A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (atlas_prime_submodule_antitone a h) _)
  have chain : ∀ n, (A.exi_101 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.exi_101 ℓ).T.ree_100 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.exi_101 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0) ≤
      (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ atlas_prime_submodule A ℓ a (i + 1) ≤ X ⊔ atlas_prime_submodule A ℓ a i :=
      sup_le_sup_left (atlas_prime_submodule_antitone a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ atlas_prime_submodule A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.exi_101 ℓ).T.rel_inf_right]
    refine (local_multiplier_relation_bound a ha Z i U).trans ((A.exi_101 ℓ).T.integral_criterion_of_unit_scaling (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (prime_submodule_le_sup a int_109 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : atlas_prime_submodule A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.exi_101 ℓ).T.rel (W 0) (W r) = (A.exi_101 ℓ).T.rel (W 0) X := by
    refine (A.exi_101 ℓ).T.rel_eq_of_inf_eq ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have wed_100 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg wed_100 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.exi_101 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.exi_101 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.exi_101 ℓ).T.rel_monotone_left inf_le_left X

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
