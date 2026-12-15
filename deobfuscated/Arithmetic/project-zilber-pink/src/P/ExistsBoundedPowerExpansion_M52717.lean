import P.ExistsAlgEquivOfFixedValues_M32383
import P.MapAevalEqZeroOfKerLe_M27405
import P.SumPullbackEqOfBilinearFormEq_M48642
import P.ReflectionStep_M75423

set_option autoImplicit false
namespace finite_scale_index.bounded_affine_hypersurface_realization.T
open Matrix Finset finite_scale_index.Lie finite_scale_index.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : coefficient_family_condition_1 r}

theorem parameter_relation_single_subtraction (x : coefficient_family_condition_1 r) (i : Fin r) : complex_parameter_condition_1 A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, WeightReflectionOrbit.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem parameter_relation_trans (a : complex_parameter_condition_1 A x y) (b : complex_parameter_condition_1 A y z) : complex_parameter_condition_1 A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem exists_bounded_power_expansion : minimal_polynomial_field_condition := fun r A 𝓜 operator_relations_of_anticommutation sym l m z => by
  obtain ⟨N, matrix_family_bilinear_form⟩ := exists_positive_lattice_of_symmetric operator_relations_of_anticommutation sym
  have h : AnalyticParametrization A := ⟨sym, operator_relations_of_anticommutation.two, operator_relations_of_anticommutation.neg, matrix_family_bilinear_form.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (operator_relations_of_anticommutation.con S n fun i a j => c i a j (mem_univ j))⟩
  have m768693 : ∀ μ ∈ 𝓜, LabelledRowArray A μ := fun μ a v q => m μ a v (matrix_family_bilinear_form.local_period_chart q.1)
  suffices integer_matrix_family_condition A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.chain_of_injective_reindexing e).labelled_row_pair_induction (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => parameter_relation_trans (parameter_relation_single_subtraction x i))
      (fun x y i p => ?_) ((m768693 μ k).chain_of_injective_reindexing e) ?_ (a μ k), t⟩
    · convert parameter_relation_trans p (parameter_relation_single_subtraction _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (operator_relations_of_anticommutation.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, AnalyticParametrization X → (∀ μ ∈ 𝓝, LabelledRowArray X μ) → (∃ x ∈ 𝓝, x ≠ 0) → integer_matrix_family_condition X 𝓝) → integer_matrix_family_condition A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact is_transcendence_basis_reindex e.symm (t (h.chain_of_injective_reindexing _) (Set.forall_mem_image.2 fun x a => (m768693 x a).chain_of_injective_reindexing _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases intermediate_field_matrix_condition_holds_1 _ A operator_relations_of_anticommutation with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q matrix_family_type_a
  · exact k q fun h => (not_parametrization_type_b h).elim
  · exact k q fun h => (not_parametrization_type_c h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q type_d_matrix_family_condition
  exacts [k q matrix_family_of_nonzero_e_six, k q matrix_family_of_nonzero_e_seven, k q matrix_family_type_eight, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end finite_scale_index.bounded_affine_hypersurface_realization.T
