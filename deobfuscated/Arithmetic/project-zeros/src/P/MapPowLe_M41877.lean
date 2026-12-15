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

theorem map_pow_le {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [binary_map_apply_eq_sum, Finset.sum_apply]

theorem scalar_transform_one (S : T.Sub (κ × D)) : scalar_subobject_transform T ω 1 S = S := by
  classical
  show int_102.Sub.map _ _ = _
  rw [one_smul, equivariant_domain_map_of_growth, int_102.Sub.map_one_1]

theorem matrix_map_add_le_sup {R : Type} [CommRing R] {M : int_102 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.val_sup_1]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [witt_action_add]
  exact Submodule.add_mem_sup (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩)

theorem scalar_subobject_add_le_sup (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω (a + b) S ≤ scalar_subobject_transform T ω a S ⊔ scalar_subobject_transform T ω b S := by
  classical
  show int_102.Sub.map _ _ ≤ int_102.Sub.map _ _ ⊔ int_102.Sub.map _ _
  rw [add_smul, equivariant_domain_closed_under_addition]
  exact matrix_map_add_le_sup _ _ S

theorem scalar_transform_comp_1 (a b : O) (S : T.Sub (κ × D)) :
    scalar_subobject_transform T ω a (scalar_subobject_transform T ω b S) = scalar_subobject_transform T ω (a * b) S := by
  classical
  show int_102.Sub.map _ (int_102.Sub.map _ _) = int_102.Sub.map _ _
  rw [int_102.Sub.ring_map_comp_compatible, ← domain_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem base_change_int_smul_one [DecidableEq D] (q : ℤ) :
    derivation_frame_base_change ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← equivariant_domain_map_of_growth ω]
  exact map_zsmul (AddMonoidHom.mk' (derivation_frame_base_change ω (ι := κ) (κ := κ)) (equivariant_domain_closed_under_addition ω)) q 1

theorem scalar_transform_preserves_level (a : O) (r : ℝ) :
    scalar_subobject_transform T ω a (T.exists_uniform_valuation_bound_of_is_algebraic r (T.o.pow (κ × D))) ≤ T.exists_uniform_valuation_bound_of_is_algebraic r (T.o.pow (κ × D)) := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  show int_102.Sub.map _ _ ≤ _
  rw [← Closed_1.map_end_pow_apply r _ h_loc_4813]
  exact (Closed_1.transform_le_transform_iff r (T.matrix_mem_1 _ _ h_loc_4813) h_loc_4813).2 (map_pow_le T _)

theorem scalar_transform_le_prime_level {p : ℕ} (hp : p.Prime) (hT : T.matrix_measure_condition p) (N : ℕ) {c : O}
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
    rw [base_change_int_smul_one, key, wed_100]
  rw [mul_comm, ← scalar_transform_comp_1, hP, e1]
  exact (Closed_1.transform_le_transform_iff _ h_loc_9808 h_loc_4813).2 (map_pow_le T _)

theorem scaled_power_le {P : Nat.Primes} (hT : T.matrix_measure_condition P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_subobject_transform T ω a (scalar_subobject_transform T ω b (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D))) ≤
      T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : scalar_subobject_transform T ω a (scalar_subobject_transform T ω b (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D))) =
      scalar_subobject_transform T ω a (scalar_subobject_transform T ω b (T.o.pow (κ × D))) ⊔ scalar_subobject_transform T ω a (T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D))) :=
    int_102.Sub.subspace_correspondence_map_sup _ _ _
  rw [hsup, scalar_transform_comp_1]
  exact sup_le (scalar_transform_le_prime_level T ω P.prop hT N hab) (scalar_transform_preserves_level T ω a _)

theorem compatible_families_complement {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u)
    (hu' : subobject_family_compatible T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  obtain ⟨h_mem_1737, huw⟩ := hu κ
  obtain ⟨h_arg_9864, h_arg_5624⟩ := hu' κ
  have h_loc_4251 : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have h_loc_7423 : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact h_loc_4251 N
  have hwu : ∀ N : ℕ, u κ ≤ scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have h_loc_497 : ∀ N : ℕ, u' κ ≤ scalar_subobject_transform T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (h_arg_5624 N).le
  have h_loc_4779 : T.exists_uniform_valuation_bound_of_is_algebraic ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact Closed_1.zero_stage_eq_self h_loc_4813
  have h_le_2858 : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (map_pow_le T _) h_loc_4779.le)
  have h_le_3662 : u' κ ≤ T.o.pow (κ × D) :=
    (h_loc_497 0).trans (sup_le (map_pow_le T _) h_loc_4779.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ scalar_subobject_transform T ω (ε N) S ⊔ scalar_subobject_transform T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = scalar_subobject_transform T ω (ε N + (1 - ε N)) S := by rw [h1, scalar_transform_one]
      _ ≤ _ := scalar_subobject_add_le_sup T ω _ _ S
  refine ⟨le_antisymm (sup_le h_le_2858 h_le_3662) ?_, ?_⟩
  · refine Closed_1.le_of_forall_le_sup h_loc_4813 ((T.C (κ × D)).supClosed h_mem_1737 h_arg_9864) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((h_arg_5624 n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_mem_1737 h_arg_9864
    refine le_antisymm (Closed_1.le_of_forall_le_sup hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (int_102.Sub.map_monomial_1 _ (inf_le_right.trans (h_loc_497 n))).trans
        (scaled_power_le T ω hT n (h_loc_4251 n))
    · exact (int_102.Sub.map_monomial_1 _ (inf_le_left.trans (hwu n))).trans
        (scaled_power_le T ω hT n (h_loc_7423 n))

end com_125.Field
