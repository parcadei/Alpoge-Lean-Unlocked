import P.IsTranscendenceBasisSumElim_M87782
import P.TypeAProjectiveLatticeEmbeddings_M78579
import P.ExistsBaseCoordinatesOfGaloisStableLin_M81385
import P.ProjectiveGeneratorsTrdegBound_M13842
import P.IndependentMultiplesSmallSpanBound_M88115

set_option autoImplicit false
namespace finite_scale_index.LT.R
open Matrix finite_scale_index.Lie LieAlgebra Finset

theorem exceptional_rank_product_equations : universal_directional_condition fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : ArithmeticProjectorData H (Fin r) κ) (g d : ℤ), determinant_product_equations R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ filtration_data_of_injective_cast b 𝔲, μ ∈ R.T 𝔲 ∧ FiniteEvaluationScheme R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := exists_orbit_chart_basis b
  obtain ⟨R, rfl, va⟩ := prime_weight_index_unique b B W.isolate_weight_component W.tor W.inj (fun i => W.ex (projector_single_of_mem i)) (exists_prescribed_base_coordinates b) fun _ => W.lift_unique_of_jacobian
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → RootEnumerationCertificate M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → determinant_product_equations R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, matrix_family_bilinear_form⟩ := exists_positive_lattice_of_symmetric (paired_anticommutation_of_simple b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨integer_lattice_induction (ρ := LocalPeriodChart b.A) t e (by rw [← q']; exact ⟨matrix_family_bilinear_form.operator_relations_of_anticommutation.two, matrix_family_bilinear_form.pos, ⟨matrix_family_bilinear_form.period_quadratic_form_eq_two, matrix_family_bilinear_form.local_period_chart⟩⟩)
      (by rw [← q']; exact fun P a c v => local_period_chart_induction a c) W.definable_coordinate_bounds (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have coordinate_not_mem : ∀ 𝔲, ∀ μ ∈ filtration_data_of_injective_cast b 𝔲, μ ∈ R.T 𝔲 ∧ FiniteEvaluationScheme R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.specialize_integer_variables μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (finite_evaluation_iff_lift_map_eq W.definable_coordinate_bounds fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) e_six_root_enumeration.1 (.inl ⟨rfl, rfl, by rw [e_six_root_enumeration.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, coordinate_not_mem⟩
  have := is q (by decide) e_seven_root_enumeration.1 (.inr ⟨rfl, rfl, by rw [e_seven_root_enumeration.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, coordinate_not_mem⟩
theorem integer_field_bound_of_continuity : BinaryPolynomial_1.bounded_trace_matrix_reduction := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := exceptional_rank_product_equations 𝔤 H r b ty; mul_vec_eq_zero_iff_of_intertwining E a c
theorem equivariant_map_of_extension : BinaryPolynomial_1.independent_multiples_small_span_bound := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, coordinate_not_mem⟩ := exceptional_rank_product_equations 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := is_transcendence_basis_sum_elim (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (submodule_le_of_centralizer_condition red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → ProjectiveLatticeEmbedding X g d) → _ := fun ⟨e, q⟩ t =>
    trace_form_nondegenerate_consequence red.1 sc E nm (reindex_lie_basis_1 b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(coordinate_not_mem 𝔲 μ m).1, (coordinate_not_mem 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases intermediate_field_matrix_condition_holds_1 _ b'.A (paired_anticommutation_of_simple b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [projective_lattice_embedding_type_a_five, projective_lattice_embedding_type_d_five, type_a_projective_lattice_embeddings.1, type_d_projective_lattice_embeddings.1, type_e_projective_lattice_embeddings.1, type_a_projective_lattice_embeddings.2, type_d_projective_lattice_embeddings.2, type_e_projective_lattice_embeddings.2, projective_lattice_embedding_type_a_seven, projective_lattice_embedding_type_d_seven, projective_lattice_embedding_type_e_seven]

end finite_scale_index.LT.R
