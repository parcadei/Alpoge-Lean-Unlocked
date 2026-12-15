module
public import P.ScalarSubobjectTransform_M21319

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem derivation_frame_base_change_add {ι μ : Type} (t s : Matrix μ ι O) : derivation_frame_base_change ω (t + s) = derivation_frame_base_change ω t + derivation_frame_base_change ω s := by
  ext p q
  simp [derivation_frame_base_change, add_mul]

omit [Fintype D] in
theorem derivation_frame_base_change_nat_smul {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    derivation_frame_base_change ω ((m : O) • t) = m • derivation_frame_base_change ω t := by
  ext p q
  simp only [derivation_frame_base_change, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem map_add_le_sup_3 {R : Type} [CommRing R] {M : int_102 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.val_sup_1, int_102.Sub.coe_map_eq_map_arithmetic_action, int_102.Sub.coe_map_eq_map_arithmetic_action, int_102.Sub.coe_map_eq_map_arithmetic_action]
  rintro y ⟨x, hx, rfl⟩
  rw [arithmetic_action_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem map_le_pow_of_le_pow_1 {R : Type} [CommRing R] {M : int_102 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [int_102.Sub.le_iff_pointwise] at h ⊢
  rw [int_102.Sub.coe_map_eq_map_arithmetic_action]
  rintro y ⟨x, hx, rfl⟩
  have hx' := int_102.Sub.aeval_mem_submodule_pow.1 (h hx)
  refine int_102.Sub.aeval_mem_submodule_pow.2 fun k => ?_
  have hsum : (fun _ : Unit => arithmeticAction_1 M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem scalar_transform_pow_le (a : O) : scalar_subobject_transform T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  map_le_pow_of_le_pow_1 _ le_rfl

theorem scalar_transform_mem (a : O) : scalar_subobject_transform T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.matrix_mem_1 _ _ Closed_1.origin_mem_unit_cone_1

theorem transform_sup_bound {P : Nat.Primes} (hT : T.matrix_measure_condition P) (N : ℕ) (a c : O) :
    scalar_subobject_transform T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      scalar_subobject_transform T ω a (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : scalar_subobject_transform T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      scalar_subobject_transform T ω a (T.o.pow (κ × D)) ⊔ scalar_subobject_transform T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold scalar_subobject_transform block_matrix_image
    rw [add_smul, derivation_frame_base_change_add]
    exact map_add_le_sup_3 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have h_loc_21243 : scalar_subobject_transform T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      int_102.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (scalar_subobject_transform T ω c (T.o.pow (κ × D))) := by
    unfold scalar_subobject_transform block_matrix_image
    rw [int_102.Sub.ring_map_comp_compatible, mul_smul, derivation_frame_base_change_nat_smul, Matrix.smul_mul, Matrix.one_mul]
  have com_102 : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [h_loc_21243, hT _ (scalar_transform_mem T ω c) _ hm, com_102]
  exact (Closed_1.transform_le_transform_iff _ (scalar_transform_mem T ω c) Closed_1.origin_mem_unit_cone_1).2 (scalar_transform_pow_le T ω c)

theorem transform_error_sup_bound {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) =
      scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have exists_square_parameter_configuration : ∀ N : ℕ, scalar_subobject_transform T ω (ε (N + 1)) o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) o = scalar_subobject_transform T ω (ε N) o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ transform_sup_bound T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact transform_sup_bound T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => scalar_subobject_transform T ω (ε N) o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) o)
    (fun N => T.matrix_mem _ _ (scalar_transform_mem T ω (ε N)))
    (fun N => by
      have hle : T.exists_uniform_valuation_bound_of_is_algebraic ((N + 1 : ℕ) : ℝ) o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) o :=
        Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) Closed_1.origin_mem_unit_cone_1
      show _ = scalar_subobject_transform T ω (ε (N + 1)) o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((N + 1 : ℕ) : ℝ) o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, exists_square_parameter_configuration])
  exact ⟨U, hU, hlim⟩

theorem exists_compatible_adic_subobject_family {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε) :
    ∃ u, subobject_family_compatible T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@transform_error_sup_bound O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have commuting_matrix_polynomial_relation := Classical.choose_spec (@transform_error_sup_bound O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨commuting_matrix_polynomial_relation.1, commuting_matrix_polynomial_relation.2⟩

end com_125.Field
