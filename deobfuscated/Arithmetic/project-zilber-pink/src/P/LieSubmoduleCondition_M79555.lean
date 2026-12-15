import P.CompatibleLevelOperators_M70342
import P.ExistsBaseCoordinatesOfGaloisStableLin_M81385
import P.DotProductReflection_M48663
import P.ReflectionStep_M75423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.R
open Matrix finite_scale_index.Lie LieAlgebra Finset

theorem lie_submodule_condition_1 : derivation_mul_period_eq_sub := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ norm_bound_operator_action => by
  obtain ⟨κ, _, B, w, W⟩ := exists_orbit_chart_basis b
  obtain ⟨R, rfl, va⟩ := prime_weight_index_unique b B W.isolate_weight_component W.tor W.inj (fun i => W.ex (projector_single_of_mem i)) (exists_prescribed_base_coordinates b) fun _ => W.lift_unique_of_jacobian
  have operator_relations_of_anticommutation := paired_anticommutation_of_simple b
  have exi_136 := fun x => finite_evaluation_iff_lift_map_eq (x := x) W.definable_coordinate_bounds fun _ => W.ex
  have coordinate_not_mem : ∀ x ∈ filtration_data_of_injective_cast b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.specialize_integer_variables x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, PositiveDefiniteLatticeData b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun matrix_family_bilinear_form i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, LocalPeriodChart b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (local_period_chart_transform (projector_single_of_mem i) j)
      have := c _ (local_period_chart_transform (projector_single_of_mem i) j)
      have := c _ (projector_single_of_mem i); have := c _ (projector_single_of_mem j); have := abs_weight_le_one m.1 i; have := abs_weight_le_one m.1 j
      simp only [dot_product_reflection, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using matrix_family_bilinear_form.period_quadratic_form_eq_two v1, v2⟩
  have core := fun {N} (matrix_family_bilinear_form : PositiveDefiniteLatticeData b.A N) i j q => ArithmeticProjectorData.exists_quartic_duplication_matrix (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨coordinate_not_mem μ m, (exi_136 μ).2 m.1, m0⟩ (key matrix_family_bilinear_form i j q).choose_spec
  have nm : ∀ {N}, PositiveDefiniteLatticeData b.A N → NormalizedWeightCoordinates b.A (LocalPeriodChart b.A) := fun matrix_family_bilinear_form => ⟨operator_relations_of_anticommutation.two, matrix_family_bilinear_form.pos, ⟨matrix_family_bilinear_form.period_quadratic_form_eq_two, matrix_family_bilinear_form.local_period_chart⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, LocalPeriodChart b.A v → P v := fun P a c v => local_period_chart_induction a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, PositiveDefiniteLatticeData b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), exists_positive_lattice_of_symmetric operator_relations_of_anticommutation (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (intermediate_field_matrix_condition_holds_3 r b.A _ operator_relations_of_anticommutation (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left norm_bound_operator_action
  · obtain ⟨e, q, c, N, matrix_family_bilinear_form⟩ := is q (by decide)
    exact core matrix_family_bilinear_form (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      integer_lattice_induction e_six_root_enumeration.1 e (by rw [← q]; exact nm matrix_family_bilinear_form) (by rw [← q]; exact rc) W.definable_coordinate_bounds (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [e_six_root_enumeration.2]⟩)⟩)
  · obtain ⟨e, q, c, N, matrix_family_bilinear_form⟩ := is q (by decide)
    exact core matrix_family_bilinear_form (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      integer_lattice_induction e_seven_root_enumeration.1 e (by rw [← q]; exact nm matrix_family_bilinear_form) (by rw [← q]; exact rc) W.definable_coordinate_bounds (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [e_seven_root_enumeration.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, exists_kernel_vector_or_bounded_multiplier⟩ := row_mul_eq_single_sub (n + 1)
  generalize integral_matrix_polynomial_bound (n + 1) = M₀ at d exists_kernel_vector_or_bounded_multiplier
  obtain ⟨e, q, -, N, matrix_family_bilinear_form⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core matrix_family_bilinear_form (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have definable_eq : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, ⟨ϖ, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩, mul_vec_mem⟩ := exists_derivation_extension_of_separable (M := M₀.submatrix e id) (ρ := LocalPeriodChart b.A) (O := WeightReflectionOrbit b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm matrix_family_bilinear_form) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := exists_kernel_vector_or_bounded_multiplier i j
      ⟨⟨_, (definable_eq v).trans a⟩, _, (definable_eq w).trans c⟩
  have monodromy_sup : ∀ {ϖ}, ϖ ≠ 0 ∧ valuation_intertwining_error_le (LocalPeriodChart b.A) ϖ → is_admissible_weight b.A ϖ := fun a => ⟨a.1, matrix_family_bilinear_form.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ : ∃ x ∈ filtration_data_of_injective_cast b 𝔥, ¬ LieFactorIsomorphism b.A _ x := by_contra fun c => norm_bound_operator_action ⟨_, monodromy_sup projection_eq_of_bracket_eq_zero, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ : ∃ x ∈ filtration_data_of_injective_cast b 𝔥, ¬ LieFactorIsomorphism b.A _ x := by_contra fun c => norm_bound_operator_action ⟨_, monodromy_sup transpose_mul_form_eq_form_mul, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ FiniteEvaluationScheme R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨coordinate_not_mem x x1, (exi_136 x).2 x1.1, (mul_vec_mem x x1.1).1 deformed_anticommutator⟩,
    fun z => deformed_anticommutator fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.exists_bounded_germ_expression.1 _), c, ?_⟩,
    lie_subalgebra_le_of_span p1 (fun x a => ⟨a.1, (mul_vec_mem x ((exi_136 x).1 a.2.1)).2 a.2.2⟩) (coordinate_not_mem x' cubic_parameter_bound) (closed_pair_orbit_bound x' cubic_parameter_bound.1 delta_le_initial_mul_pow_two)⟩
  obtain ⟨s, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := M.uniform_valuative_bound 𝔤 H _ b _ (monodromy_sup projection_eq_of_bracket_eq_zero)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (representation_gram_matrix_identity p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (cartan_weight_linear_combination (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (mul_vec_eq_zero_of_det_ne_zero j).2, (mul_vec_eq_zero_of_det_ne_zero j).1]
  refine (congrArg (· *ᵥ _) (M.lie_bracket_transpose_eq_diagonal operator_relations_of_anticommutation.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.bounded_pow_mul_vec_of_unipotent (monodromy_sup projection_eq_of_bracket_eq_zero).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end finite_scale_index.LT.R
