module
public import P.ScalarSubobjectTransform_M21319
public import P.DomainMul_M02695

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem map_integer_matrix_le {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [binary_map_apply_eq_sum, Finset.sum_apply]

theorem scalar_transform_one_2 (S : T.Sub (κ × D)) : scalar_subobject_transform T ω 1 S = S := by
  classical
  show int_102.Sub.map _ _ = _
  rw [one_smul, equivariant_domain_map_of_growth, int_102.Sub.map_one_1]

theorem map_add_le_sup_2 {R : Type} [CommRing R] {M : int_102 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.val_sup_1]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [witt_action_add]
  exact Submodule.add_mem_sup (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩)

theorem scalar_transform_add_le_sup_1 (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω (a + b) S ≤ scalar_subobject_transform T ω a S ⊔ scalar_subobject_transform T ω b S := by
  classical
  show int_102.Sub.map _ _ ≤ int_102.Sub.map _ _ ⊔ int_102.Sub.map _ _
  rw [add_smul, equivariant_domain_closed_under_addition]
  exact map_add_le_sup_2 _ _ S

theorem scalar_transform_comp (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (scalar_subobject_transform T ω b S) = scalar_subobject_transform T ω (a * b) S := by
  classical
  show int_102.Sub.map _ (int_102.Sub.map _ _) = int_102.Sub.map _ _
  rw [int_102.Sub.ring_map_comp_compatible, ← domain_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem frame_base_change_int_smul_one [DecidableEq D] (q : ℤ) :
    derivation_frame_base_change ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← equivariant_domain_map_of_growth ω]
  exact map_zsmul (AddMonoidHom.mk' (derivation_frame_base_change ω (ι := κ) (κ := κ)) (equivariant_domain_closed_under_addition ω)) q 1

theorem relative_power_bound (a : O) (r : ℝ) :
    scalar_subobject_transform T ω a (T.exists_uniform_valuation_bound_of_is_algebraic r (T.o.pow (κ × D))) ≤ T.exists_uniform_valuation_bound_of_is_algebraic r (T.o.pow (κ × D)) := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  show int_102.Sub.map _ _ ≤ _
  rw [← Closed_1.map_end_pow_apply r _ h_loc_4813]
  exact (Closed_1.transform_le_transform_iff r (T.matrix_mem_1 _ _ h_loc_4813) h_loc_4813).2 (map_integer_matrix_le T _)

theorem scalar_transform_le_of_mem_span_pow {p : ℕ} (hp : p.Prime) (hT : T.matrix_measure_condition p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω c (T.o.pow (κ × D)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_loc_9808 : scalar_subobject_transform T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_1 _ _ h_loc_4813
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ h_loc_9808 _ hq
  have wed_100 : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : scalar_subobject_transform T ω (((p : ℤ) ^ N : ℤ) : O) (scalar_subobject_transform T ω d (T.o.pow (κ × D))) =
      T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (scalar_subobject_transform T ω d (T.o.pow (κ × D))) := by
    show int_102.Sub.map _ _ = _
    rw [frame_base_change_int_smul_one, key, wed_100]
  rw [mul_comm, ← scalar_transform_comp, hP, e1]
  exact (Closed_1.transform_le_transform_iff _ h_loc_9808 h_loc_4813).2 (map_integer_matrix_le T _)

theorem compatible_subobject_le_sup {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : subobject_family_compatible T ω ε u) (N : ℕ) :
    u κ ≤ scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem compatible_family_le_pow {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_loc_4779 : T.exists_uniform_valuation_bound_of_is_algebraic ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed_1.zero_stage_eq_self h_loc_4813
  exact (compatible_subobject_le_sup T ω hu 0).trans (sup_le (map_integer_matrix_le T _) h_loc_4779.le)

theorem compatible_family_indexed {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : subobject_family_compatible T ω ε u) : indexed_submodule_condition T ω (u κ) := by
  intro a
  have h_mem_1737 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed_1.le_of_forall_le_sup (T.matrix_mem_1 _ _ h_mem_1737) h_mem_1737 fun n => ?_
  show _ ≤ u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : scalar_subobject_transform T ω a (u κ) ≤ scalar_subobject_transform T ω a (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D))) ⊔
      scalar_subobject_transform T ω a (T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))) :=
    (int_102.Sub.map_monomial_1 _ (compatible_subobject_le_sup T ω hu n)).trans (int_102.Sub.subspace_correspondence_map_sup _ _ _).le
  refine h1.trans (sup_le_sup ?_ (relative_power_bound T ω a _))
  rw [scalar_transform_comp, mul_comm, ← scalar_transform_comp]
  exact int_102.Sub.map_monomial_1 _ (map_integer_matrix_le T _)

theorem compatible_family_basis_and_indexed {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) :
    T.PrincipalPartBasis (u κ) ∧ indexed_submodule_condition T ω (u κ) := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_mem_1737 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := compatible_family_le_pow T ω hu
  refine ⟨⟨h_mem_1737, huo, fun t ht => ?_⟩, compatible_family_indexed T ω hu⟩
  have h_le_6820 : T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.iterate_mem_ratio_closure t _ h_loc_4813
  have hSC : u κ ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_mem_1737 h_le_6820
  have h_mem_2328 : T.exists_uniform_valuation_bound_of_is_algebraic t (u κ) ∈ T.C (κ × D) := T.iterate_mem_ratio_closure t _ h_mem_1737
  refine le_antisymm ?_ (le_inf (T.ackermann_iterate_bound t ht _ h_mem_1737) ((Closed_1.transform_le_transform_iff t h_mem_1737 h_loc_4813).2 huo))
  refine Closed_1.le_of_forall_le_sup hSC h_mem_2328 fun n => ?_
  show _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic t (u κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (κ × D)) with hS
  have twice_const_le : T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.iterate_mem_ratio_closure _ _ h_loc_4813
  have h_loc_9028 : scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_1 _ _ h_loc_4813
  have h_loc_4251 : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : scalar_subobject_transform T ω (1 - ε n) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D)) := by
    refine (int_102.Sub.map_monomial_1 _ (inf_le_left.trans (compatible_subobject_le_sup T ω hu n))).trans ?_
    refine (int_102.Sub.subspace_correspondence_map_sup _ _ _).le.trans (sup_le ?_ (relative_power_bound T ω _ _))
    show scalar_subobject_transform T ω (1 - ε n) (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [scalar_transform_comp, mul_comm]
    exact scalar_transform_le_of_mem_span_pow T ω P.prop hT n h_loc_4251
  have hA : scalar_subobject_transform T ω (ε n) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t (u κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : scalar_subobject_transform T ω (ε n) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D))) := by
      refine (int_102.Sub.map_monomial_1 _ inf_le_right).trans (le_of_eq ?_)
      exact (Closed_1.map_end_pow_apply t _ h_loc_4813).symm
    have h2 : T.exists_uniform_valuation_bound_of_is_algebraic t (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D))) ≤
        T.exists_uniform_valuation_bound_of_is_algebraic t (u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))) :=
      (Closed_1.transform_le_transform_iff t h_loc_9028 ((T.C (κ × D)).supClosed h_mem_1737 twice_const_le)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.exists_uniform_valuation_bound_of_is_algebraic t (u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))) ≤
        T.exists_uniform_valuation_bound_of_is_algebraic t (u κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D)) := by
      rw [Closed_1.transform_sup t h_mem_1737 twice_const_le, ← Closed_1.matrix_pow_prod_add_single t _ h_loc_4813]
      exact sup_le_sup_left (Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ scalar_subobject_transform T ω (ε n) S ⊔ scalar_subobject_transform T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = scalar_subobject_transform T ω (ε n + (1 - ε n)) S := by rw [h1, scalar_transform_one_2]
      _ ≤ _ := scalar_transform_add_le_sup_1 T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end com_125.Field
