import P.ExistsPrimeLeOfDerivativeDetNotMem_M14954
import P.ExistsMapOfAevalEqZeroIff_M42193
import P.ExistsMonicDivisionDegreeBound_M25418
import P.PadicComplexValuation_M14512

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix finite_scale_index.L finite_scale_index.LT.A Polynomial IntermediateField PolynomialMethods.W
variable {D : IsHypersurfacePresentation}
theorem _root_.PolynomialMethods.W.exists_adjoint_generating_triple (h : valuation_differential_condition_1 D) : ∃ Z, AdjointGeneratingTriple D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, auxiliary_polynomial_substitution_1, r2⟩ := h
  have t := exi_200 P
  have h_loc_2054 : ∀ i j, A i j = A j i := fun i j => congrFun₂ auxiliary_polynomial_substitution_1 j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, wei_121, p⟩ := P.operator_relations_of_anticommutation.1.pos
    refine absurd ((P.operator_relations_of_anticommutation.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_loc_2054 j i] at this
    have : A i j ≤ -2 := by have := P.operator_relations_of_anticommutation.1.neg i j d; have := n i j d; omega
    nlinarith [wei_121 i, wei_121 j]
  obtain ⟨θ, h_le_4518, -, h_loc_18791, pl, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : complex_coordinate_condition D.n ℂ →+ complex_coordinate_condition D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f, ∀ y ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.adjoint_commutator_estimate F (fun p => n (adjoint_translation_formula _ m _ m' (p θ h_le_4518 h_loc_18791)).symm) a b, action_map_binary_operation]
  have partial_derivative_relations := bounded_correspondence_of_pairing t d a (h_loc_2054 j i ▸ a)
  generalize int_109 : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at partial_derivative_relations
  have mZ : ∀ p q, Z p q ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f ∧ GeneratedFunctionAlgebra E (Z p q) := int_109 ▸ matrix_entries_of_cases (fun x => x ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f ∧ GeneratedFunctionAlgebra E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨basis_vector_mem i, t.mul_idempotent_both i⟩ ⟨bracket_mem (basis_vector_mem i) (basis_vector_mem j), (t.mul_idempotent_both i).exists_integral_commutator_expansion (t.mul_idempotent_both j)⟩ ⟨coordinate_mem_generated_set i, t.matrix_coordinate_polynomial_of_nondegenerate i⟩ ⟨basis_vector_mem j, t.mul_idempotent_both j⟩
    ⟨bracket_mem (coordinate_mem_generated_set j) (coordinate_mem_generated_set i), (t.matrix_coordinate_polynomial_of_nondegenerate j).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)⟩ ⟨coordinate_mem_generated_set j, t.matrix_coordinate_polynomial_of_nondegenerate j⟩
  suffices H : AdjointGeneratingTriple D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨partial_derivative_relations.map Φ (P := (· ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨bracket_mem a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst int_109; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [prod_linear_combinations_eq_det_smul]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine stable_subspace_basis_mem t P.operator_relations_of_anticommutation.1 h_loc_2054 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, action_map_binary_operation]; exact id' _ m _
    · rw [← t.adjoint_intertwining, Submodule.mem_comap, ← one σ m _ (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) _ (basis_vector_mem i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).exists_rescaled_parameter_bounds cm
  · rw [(t.mul_idempotent_both k).congr h]; exact (al σ m k).1
  · rw [(t.mul_idempotent_both k).conj h, (t.mul_idempotent_both k).ope_100 cm, t.matrix_transform_bound_mono_1]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.PolynomialMethods.W.adjoint_generating_triple_implication {Z} : AdjointGeneratingTriple D (K := ℂ) Z ↔ Bou_100 (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : transform_compatible D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := exists_matrix_with_kernel W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end finite_scale_index.polynomial_differentiation_condition_1.M
namespace PolynomialMethods.W
open finite_scale_index finite_scale_index.polynomial_differentiation_condition_1.M K Polynomial IntermediateField
variable {D : IsHypersurfacePresentation} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem adjoint_generating_triple_bound (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    bounded_automorphy_condition (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => AdjointGeneratingTriple D p.2 := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) D.n 0 := ⟨l⟩
  have : ∀ i, BoundedProjectionData ℂ (coordinate_row_pairing b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (BoundedProjectionData.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [adjoint_generating_triple_implication, polynomial_differentiation_condition_1.M.Bou_100, ad]
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 40
theorem antilinear_part_le_growth_bound (R : ℕ) : antilinear_part_eq ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [antilinear_part_eq, paired_compatibility_data]
  exact N.le_iterate_bounded_step _
theorem exists_bounded_large_prime (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (wi : power_series_valuation_extension_principle) (definable_coordinate_bounds : local_valuation_condition_9) (fl : power_series_valuation_hypothesis) (li : arithmetic_valuation_condition) (b : ContainsSpecialLinear_1 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : polynomial_differentiation_condition_1.valuation_differential_condition_1 D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, AdjointGeneratingTriple D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := exists_adjoint_generating_triple h
  have : ScaleDominates (coordinate_row_pairing b) D.n 0 := ⟨l⟩
  have c : smooth_transition_chain_rule ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := o097893 (coordinate_row_pairing b) _ 40
  have c0 : ∀ x, smooth_transition_chain_rule ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have evr_100 : ContainsSpecialLinear_1 (A 40 R) := b.trans (P.le_expanded_bound_of_level_le _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ evr_100 (c0 _) c _ (adjoint_generating_triple_bound finite_closure_of_mul_sub_mul b l hc) () () Z h).1
  replace u := definable_coordinate_bounds.1 _ _ _ (evr_100.trans (P.le_expanded_bound_of_level_le 2 _)) (c0 _) (c.trans (P.le_expanded_bound_of_level_le 2 _)) () Z nofun u
  have blm_100 : ContainsSpecialLinear_1 (A 1 (A 2 (A 40 R))) := (evr_100.trans (P.le_expanded_bound_of_level_le _ _)).trans (P.le_expanded_bound_of_level_le _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u blm_100
  obtain ⟨-, -, ζ, ⟨Q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩, i, e, -⟩ := fl R' (.range (WeightedAutomorphyFactor.e (K := ℂ) Z)) blm_100 (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i eva_104
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := exists_map_of_aeval_eq_zero_iff i ((natDegree_le_of_dvd d q0).trans bracket_quadratic_form_le) fun z m =>
    (li _ z ⟨Q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.le_expanded_bound_of_level_le 1 _).trans_lt r1
  refine ⟨r, r2.trans (antilinear_part_le_growth_bound _), ‹_›, (P.exists_rescaled_parameter_bounds blm_100).trans r1.le, _, (AdjointGeneratingTriple.exists_prime_le_of_derivative_det_not_mem (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => abs_le_one_of_is_integral ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end PolynomialMethods.W
