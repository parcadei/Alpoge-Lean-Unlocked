import P.SharpPairingEstimates_M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem singleton_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem singleton_matrix_mul_1 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem initial_term_expansion {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    weighted_atlas_transform.binary_monomial_row (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • weighted_atlas_transform.exists_geometric_bound_of_generators R e i := by
  ext x c
  simp [weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.exists_geometric_bound_of_generators, Matrix.sum_apply, Fin.val_inj]

private theorem map_weighted_sum_le {K : Type} [Field K] {M : Fin_101.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V).map (weighted_atlas_transform.exists_geometric_bound_of_generators K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (weighted_atlas_transform.mem_coordinate_product_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [binary_map_apply_eq_sum, weighted_atlas_transform.exists_geometric_bound_of_generators, Fin.val_inj]

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes)

private theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101) {S S' : (A.exi_101 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem average_operator_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.Pol_101) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ (A.exi_101 ℓ).T.o := by
  refine (A.B.matrix_bound ℓ t S).trans ?_
  rw [← (A.exi_101 ℓ).image_top_eq_power, ← A.B.pointwise_eq]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

private theorem map_scalar_matrix_le_1 (c : A.Pol_101) (V : A.M.Sub Unit) : V.map (integer_matrix_to_field (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction_1 A.M.W (integer_matrix_to_field (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [binary_map_apply_eq_sum]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem scalar_op_le (c : A.Pol_101) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V) ≤ A.B.disjoint_average_norm_dist_bounds ℓ V :=
  (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (map_scalar_matrix_le_1 A _ _))

private theorem nat_scalar_op_eq {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ V) = A.B.disjoint_average_norm_dist_bounds ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) = cast_int_matrix A.Pol_101 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have wed_100 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrix_identity_at_prime, A.B.exists_monic_annihilator_of_commute ℓ _ (A.B.prime_congruence_1 ℓ V).1.1 _ hm0, wed_100, Nat.cast_zero,
    Closed_1.zero_stage_eq_self (A.B.prime_congruence_1 ℓ V).1.1]

private theorem scalar_op_congr (c d : A.Pol_101) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.Pol_101) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.disjoint_average_norm_dist_bounds ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ V)) := by rw [nat_scalar_op_eq A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.disjoint_average_norm_dist_bounds ℓ V) := by rw [← singleton_matrix_mul_1, mul_comm, h]

theorem prime_nat_estimate_1 : ideal_residue_condition := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.Pol_101 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with int_109
  set g : Matrix (Fin 2) (Fin 2) A.Pol_101 := !![1, (N v : A.Pol_101); 0, 1] with hg
  set ChainMatrixConditions : Fin e → Matrix Unit (Fin e) A.Pol_101 := fun i => weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 e i * weighted_atlas_transform.symmetric_power_matrix g e with hCf
  have hG : C.E.map_111 e ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => Z j).map (weighted_atlas_transform.symmetric_power_matrix (cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))) e) := by
    have h0 : C.E.map_111 e ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (weighted_atlas_transform.symmetric_power_matrix (C.E.g v) e) :=
      iInf_le (fun w => (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (weighted_atlas_transform.symmetric_power_matrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.exists_factorial_unit_threshold_of_std v, C.scaled_pair_sum v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (ChainMatrixConditions i) (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e)) ≤ A.B.disjoint_average_norm_dist_bounds ℓ (Z i) := by
    intro i
    refine (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((int_102.Sub.map_monomial_1 _ hG).trans ?_))
    have hgn : cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v)) * g.map (algebraMap A.Pol_101 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 e i).map (algebraMap A.Pol_101 A.F) = weighted_atlas_transform.exists_geometric_bound_of_generators A.F e i := by
      ext x c
      simp [weighted_atlas_transform.exists_geometric_bound_of_generators, apply_ite (algebraMap A.Pol_101 A.F)]
    have ht : integer_matrix_to_field (ChainMatrixConditions i) * weighted_atlas_transform.symmetric_power_matrix (cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))) e = weighted_atlas_transform.exists_geometric_bound_of_generators A.F e i := by
      rw [integer_matrix_to_field, Matrix.map_mul, hc, weighted_atlas_transform.map_symmetric_power_matrix, Matrix.mul_assoc, ← weighted_atlas_transform.symmetric_power_matrix_mul, hgn, weighted_atlas_transform.symmetric_power_matrix_one,
        Matrix.mul_one]
    rw [int_102.Sub.ring_map_comp_compatible, ht]
    exact map_weighted_sum_le _ i
  have exi_115 : weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.Pol_101) ^ (e - 1 - i)) * ChainMatrixConditions i := by
    have h1 : weighted_atlas_transform.symmetric_power_matrix !![1, -(N v : A.Pol_101); 0, 1] e * weighted_atlas_transform.symmetric_power_matrix g e = 1 := by
      rw [← weighted_atlas_transform.symmetric_power_matrix_mul]
      have : g * !![1, -(N v : A.Pol_101); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, weighted_atlas_transform.symmetric_power_matrix_one]
    calc weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e
        = weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e * weighted_atlas_transform.symmetric_power_matrix !![1, -(N v : A.Pol_101); 0, 1] e * weighted_atlas_transform.symmetric_power_matrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = weighted_atlas_transform.binary_monomial_row (u, (Q : A.Pol_101)) e * weighted_atlas_transform.symmetric_power_matrix g e := by
          rw [weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [initial_term_expansion, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, singleton_matrix_mul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have commute_adjoin_of_commute_pow : ∀ i : ℕ, ((m ^ i : ℕ) : A.Pol_101) * (u ^ i * (Q : A.Pol_101) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.Pol_101) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [exi_115]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.Pol_101)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))
  rw [A.B.op_mul]
  refine (prime_operator_mono A ℓ _ (coef i)).trans ?_
  rw [scalar_op_congr A ℓ _ _ (hm' i) (commute_adjoin_of_commute_pow i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [singleton_matrix_mul_1, A.B.op_mul]
    refine le_sup_of_le_left ((prime_operator_mono A ℓ _ (scalar_op_le A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.disjoint_average_norm_dist_bounds ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.Pol_101) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, singleton_matrix_mul_1, A.B.op_mul]
    exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
