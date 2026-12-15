import P.TrdegOfIndependentCoordinatePolynomial_M18050
import P.ExistsRescaledParameterBounds_M81420

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace.ValuedFieldMatrix
open IntermediateField ValuedFieldExtensions_6 UniformBounds_1 GT Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open Fintype (card)

theorem exists_bounded_rational_witness (h_arg_8622 : root_coordinate_subspace.intermediate_field_valuation_condition_9) (valuation_estimate_of_uniform_bounds : root_coordinate_subspace.valuation_units_for_representation_family) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : root_coordinate_subspace.valuative_matrix_condition_2 := by
  intro Ω R _ _ _ _ ι _ J x hx eta_100 _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, h_arg_8622 Ω R ι J x hx eta_100 n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (uniform_criterion_comap (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (uniform_criterion_comap (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : uniform_polynomial_criterion J O.valuation x := ⟨j, hj, fun i => (valuation_le_iff_inv_mul_mem_comap O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => valuation_estimate_of_uniform_bounds Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' exists_valuation_comparison_family O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := exists_valuation_eq_height (algebraMap Ω L ∘ b) O
  have H1 := one_le_height (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds_1.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact log_height_le_of_comparison (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds_1.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (exists_valuation_comparison_family.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have block_diagonal_adjoint := (UniformBounds_1.ValuedSubspace.bal_100 tb co.exists_valuation_comparison_family e exists_valuation_comparison_family.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at block_diagonal_adjoint
  obtain ⟨a, a'⟩ := exists_quartic_duplication_matrix exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd exists_valuation_comparison_family o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (eval_complexity_bound D (u i))) (fun i => e i (g (K i))) block_diagonal_adjoint
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := trdeg_of_independent_coordinate_polynomials (e i) O H1 (hT _) (hu i)
      rwa [euler_derivation_extension, map_div₀, map_prod] at r
  refine exists_rescaled_parameter_bounds p hβ H1 a fun h1 off => a' h1 fun i c => separates_of_inseparable_comparison (e i : R →+* L) O (hu' i (fun c m => ?_) ((uniform_criterion_comap _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end root_coordinate_subspace.ValuedFieldMatrix
