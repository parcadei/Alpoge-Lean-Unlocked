import P.CompatibleLevelOperators_M70342
import P.ExistsBaseCoordinatesOfGaloisStableLin_M81385
import P.MatrixSubmoduleCondition_M64283

set_option autoImplicit false
namespace finite_scale_index.LT.R
open Matrix finite_scale_index.Lie LieAlgebra Finset

theorem binary_polynomial_matrix_estimate : BinaryPolynomial_1.matrix_submodule_condition_28 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := exists_orbit_chart_basis b
  obtain ⟨R, rfl, va⟩ := prime_weight_index_unique b B W.isolate_weight_component W.tor W.inj (fun i => W.ex (projector_single_of_mem i)) (exists_prescribed_base_coordinates b) fun _ => W.lift_unique_of_jacobian
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → RootEnumerationCertificate M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, determinant_product_equations R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, matrix_family_bilinear_form⟩ := exists_positive_lattice_of_symmetric (paired_anticommutation_of_simple b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, integer_lattice_induction (ρ := LocalPeriodChart b.A) t e (by rw [← q']; exact ⟨matrix_family_bilinear_form.operator_relations_of_anticommutation.two, matrix_family_bilinear_form.pos, ⟨matrix_family_bilinear_form.period_quadratic_form_eq_two, matrix_family_bilinear_form.local_period_chart⟩⟩)
      (by rw [← q']; exact fun P a c v => local_period_chart_induction a c) W.definable_coordinate_bounds (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) e_six_root_enumeration.1 (.inl ⟨rfl, rfl, by rw [e_six_root_enumeration.2]⟩))
    (is · (by decide) e_seven_root_enumeration.1 (.inr ⟨rfl, rfl, by rw [e_seven_root_enumeration.2]⟩))
  exact ArithmeticProjectorData.exi_138 red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.specialize_integer_variables μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (finite_evaluation_iff_lift_map_eq W.definable_coordinate_bounds fun _ => W.ex).2 m, m0⟩ n

end finite_scale_index.LT.R
