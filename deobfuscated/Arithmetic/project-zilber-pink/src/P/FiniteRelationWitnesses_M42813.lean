import P.IntegralExtensionConditionMap_M25941
import P.OrderedFamilyIsoMap_M11982
import P.ExistsComplementaryRankMinor_M08780
import P.ReducedOfFlatBaseChange_M09994
import P.AnalyticDifferentialConditionHolds_M84491
import P.DifferentialGeneratingSystem_M51343

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.C.EvenHeightInequalities
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P finite_scale_index.L
open integral_matrix_polynomial_bound (ValuativeRankOneBounds)
open Ideal.Quotient (mk mk_surjective)
variable {s : ValuativeRankOneBounds} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : BoundedMatrixComparison B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def scaled_measure_family (g : transform_compatible s.N U) : transform_compatible s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def matrix_scalar_invariant (g : transform_compatible s.N U) : U := m * (2 * (scaled_mul_mem_filtration s.L U).det) * (g.det * (scaled_measure_family J g).det)
abbrev upper_half_plane_quadruple (s : ValuativeRankOneBounds) := Option (Fin s.N × Fin s.N)
abbrev FiniteRelationWitnesses (s : ValuativeRankOneBounds) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def exists_congruent_lift_of_small_coordinates (y : upper_half_plane_quadruple s → U) : transform_compatible s.N U := of fun i j => y (some (i, j))
def exists_polynomial_relations_of_integral (φ : B →+* U) (n : Fin s.N → U) (y : upper_half_plane_quadruple s → U) : FiniteRelationWitnesses s → U
  | none => y none * matrix_scalar_invariant m J (exists_congruent_lift_of_small_coordinates y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (exists_congruent_lift_of_small_coordinates y * P.ad φ (φ ∘ P.h) - parabolic_conjugation_integrality s U * exists_congruent_lift_of_small_coordinates y) p.1 p.2
  | some (.inr (some i, p)) => (exists_congruent_lift_of_small_coordinates y * (P.c i).map φ - ad s.L U (fun a => exists_congruent_lift_of_small_coordinates y a i) * exists_congruent_lift_of_small_coordinates y) p.1 p.2
def Adj_101 (φ : B →+* U) (n : Fin s.N → U) (g : transform_compatible s.N U) : Prop :=
  rational_matrix_algebra_extension_condition P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (matrix_scalar_invariant m J g)
theorem ad_mul_apply_sum (g : transform_compatible s.N U) (a : complex_coordinate_condition s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem weighted_matrix_mul_vec_apply (g : transform_compatible s.N U) (a : complex_coordinate_condition s.N U) (b) :
    (scaled_measure_family J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [scaled_measure_family, h, mulVec, dotProduct, ad_mul_apply_sum]
theorem kernel_apply_1 (L : IntegralLieBracket s.N) (ψ : U →+* U') : ψ (scaled_mul_mem_filtration L U).det = (scaled_mul_mem_filtration L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [scaled_mul_mem_filtration]))
theorem map_matrix_expression_1 (ψ : U →+* U') (g : transform_compatible s.N U) : ψ (matrix_scalar_invariant m J g) = matrix_scalar_invariant m J (g.map ψ) := by
  have a : ψ.mapMatrix (scaled_mul_mem_filtration s.L U) = scaled_mul_mem_filtration s.L U' := by ext; simp [scaled_mul_mem_filtration]
  have b : ψ.mapMatrix (scaled_measure_family J g) = scaled_measure_family J (g.map ψ) := by ext; simp [scaled_measure_family, apply_ite ψ]
  simp only [matrix_scalar_invariant, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : upper_half_plane_quadruple s → U} {g g' : transform_compatible s.N U}
theorem sum_monomials_eq_zero_of_row_relations (ψ : U →+* U') (i) : ψ (exists_polynomial_relations_of_integral P m J φ n y i) = exists_polynomial_relations_of_integral P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [exists_polynomial_relations_of_integral, map_sub, map_mul, map_one, map_matrix_expression_1]; rfl
  · simp [exists_polynomial_relations_of_integral, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : transform_compatible s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, map_ad_comp_ring_hom, parabolic_matrix_map]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : transform_compatible s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, map_matrix_ad]; rfl) p.1 p.2
theorem map_polynomial_relation (h : exists_polynomial_relations_of_integral P m J φ n y = 0) (ψ : U →+* U') : exists_polynomial_relations_of_integral P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (sum_monomials_eq_zero_of_row_relations ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem period_isogeny_and_determinant_units (h : IsUnit (matrix_scalar_invariant m J g)) : IsUnit (m : U) ∧ PeriodIsogenyData s U ∧ IsUnit g.det ∧ IsUnit (scaled_measure_family J g).det := by
  simpa only [matrix_scalar_invariant, PeriodIsogenyData, IsUnit.mul_iff, and_assoc] using h
theorem exists_combined_theta_data (h : exists_polynomial_relations_of_integral P m J φ n y = 0) : Adj_101 P m J φ n (exists_congruent_lift_of_small_coordinates y) :=
  have u : IsUnit (matrix_scalar_invariant m J (exists_congruent_lift_of_small_coordinates y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨integral_extension_of_commutation ((isUnit_iff_isUnit_det _).2 (period_isogeny_and_determinant_units u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem Adj_101.ex (h : Adj_101 P m J φ n g) : ∃ y, exists_congruent_lift_of_small_coordinates y = g ∧ exists_polynomial_relations_of_integral P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (mul_structure_matrix_eq_ad_mul h.1 i)) p.1 p.2
theorem congruent_lift_injective (h : exists_polynomial_relations_of_integral P m J φ n y = 0) (h' : exists_polynomial_relations_of_integral P m J φ n y' = 0) (e : exists_congruent_lift_of_small_coordinates y = exists_congruent_lift_of_small_coordinates y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (exists_combined_theta_data h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem weight_sub_one_sq_eq_one {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem mul_vec_entry_mem_ideal {M : transform_compatible s.N U} {x : complex_coordinate_condition s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem adjoint_complexity_bound {a : complex_coordinate_condition s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (map_matrix_ad _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (matrix_to_derivation_polynomial _ _).map_zero)
include hI
theorem lift_unique_of_jacobian (h : Adj_101 P m J φ n g) (h' : Adj_101 P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := period_isogeny_and_determinant_units h'.2.2
  obtain ⟨-, a1, a2⟩ := quotient_preserves_ad_and_parabolic h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have le_one_sub_inv_mul : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 le_one_sub_inv_mul
  rw [map_add, map_one, add_eq_left] at le_one_sub_inv_mul
  obtain ⟨a, rfl⟩ := paired_bounds_of_parity_reduction k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, ad_add_3, add_mul, add_mul, mul_add, mul_add, eventually_bounded_family_relation_of_mem_adjoin hI (adjoint_complexity_bound (a := D *ᵥ x) fun i => mul_vec_entry_mem_ideal fun j =>
      I.mul_mem_right _ (ad_eigenvector_blocks.1 le_one_sub_inv_mul i j)) le_one_sub_inv_mul] at this
    linear_combination (norm := noncomm_ring) -this
  have iterate_two_pow_le_ack : parabolic_conjugation_integrality s U *ᵥ a = 0 := ad_injective k ((ad_parabolic_commutator s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (matrix_to_derivation_polynomial _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, weighted_matrix_mul_vec_apply]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← weight_sub_one_sq_eq_one o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun iterate_two_pow_le_ack b), mul_zero]
      rfl)
  rw [← a3, this, ad_eq_structure_matrix, map_zero, add_zero, one_mul]
theorem uniform_points_of_dehomogenization_2 (ok : P.AffineRelationSystem) {G : transform_compatible s.N (U ⧸ I)} (h : Adj_101 P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, Adj_101 P m J φ n g ∧ q g = G := by
  have un {g : transform_compatible s.N U} (e : q g = G) : IsUnit (matrix_scalar_invariant m J g) := is_unit_of_square_zero_quotient I ((sq I).trans hI) _ (by
    rw [map_matrix_expression_1]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := analytic_derivative_condition_holds_1 s B U P φ ok (period_isogeny_and_determinant_units (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (ad_eigenvector_blocks.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ scaled_measure_family J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(scaled_measure_family J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => mul_vec_entry_mem_ideal fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (period_isogeny_and_determinant_units (un c)).2.2.2, one_mulVec]⟩
  have hb b := (weighted_matrix_mul_vec_apply J g a b).symm.trans (congrFun hb b)
  have d := adjoint_complexity_bound ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨integral_extension_mul gi ⟨is_unit_mk_of_eval_ne_zero hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := eventually_bounded_family_relation_of_mem_adjoin hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, ad_add_3, ad_mul_vec_eq_commutator]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := ad_parabolic_commutator s a
    rw [show parabolic_conjugation_integrality s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), ad_eq_structure_matrix, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev base_point_free_affine_embedding_principle := MvPolynomial (upper_half_plane_quadruple s) B₁ ⧸ Ideal.span (Set.range (exists_polynomial_relations_of_integral P m J ((C : B₁ →+* MvPolynomial (upper_half_plane_quadruple s) B₁).comp φ) (C ∘ n) X))
def self_adjoint_lie_projection_sum (j : upper_half_plane_quadruple s) : base_point_free_affine_embedding_principle P m J φ n := mk _ (X j)
def coefficient_ring_hom_1 : B₁ →+* base_point_free_affine_embedding_principle P m J φ n := algebraMap _ _
theorem projection_eval_eq_zero : exists_polynomial_relations_of_integral P m J ((coefficient_ring_hom_1 P m J φ n).comp φ) (coefficient_ring_hom_1 P m J φ n ∘ n) (self_adjoint_lie_projection_sum P m J φ n) = 0 := funext fun i =>
  (sum_monomials_eq_zero_of_row_relations (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem exists_etale_algebra_of_polynomials (c : B₁ →+* U) (h : exists_polynomial_relations_of_integral P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : base_point_free_affine_embedding_principle P m J φ n →+* U, θ.comp (coefficient_ring_hom_1 P m J φ n) = c ∧ θ ∘ self_adjoint_lie_projection_sum P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (sum_monomials_eq_zero_of_row_relations _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem hom_ext_of_projection_sum {θ θ' : base_point_free_affine_embedding_principle P m J φ n →+* U} (a : θ.comp (coefficient_ring_hom_1 P m J φ n) = θ'.comp (coefficient_ring_hom_1 P m J φ n))
    (b : θ ∘ self_adjoint_lie_projection_sum P m J φ n = θ' ∘ self_adjoint_lie_projection_sum P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem theta_relation_vanishes_after_composition (θ : base_point_free_affine_embedding_principle P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (coefficient_ring_hom_1 P m J φ n) = c) :
    exists_polynomial_relations_of_integral P m J (c.comp φ) (c ∘ n) (θ ∘ self_adjoint_lie_projection_sum P m J φ n) = 0 := e ▸ map_polynomial_relation (projection_eval_eq_zero P m J φ n) θ
variable (m J φ n) in
theorem quotient_jacobian_relation (ok : P.AffineRelationSystem) : (coefficient_ring_hom_1 P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := theta_relation_vanishes_after_composition θ.toRingHom θ.comp_algebraMap
    have b := theta_relation_vanishes_after_composition θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (hom_ext_of_projection_sum (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (congruent_lift_injective a b (lift_unique_of_jacobian ((sq I).symm.trans hI) (exists_combined_theta_data a) (exists_combined_theta_data b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := theta_relation_vanishes_after_composition θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := uniform_points_of_dehomogenization_2 (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (exists_combined_theta_data a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := exists_etale_algebra_of_polynomials _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (hom_ext_of_projection_sum ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (congruent_lift_injective (map_polynomial_relation h (mk I)) a e))⟩
end
theorem exists_nonsingular_scaled_measure {K : Type} [Field K] {g : transform_compatible s.N K} (u : IsUnit g) (k : IsUnit (scaled_mul_mem_filtration s.L K).det) : ∃ J, (scaled_measure_family J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : complex_coordinate_condition s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [ad_mul_apply_sum, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := ad_injective k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), ad_eq_structure_matrix, map_zero, zero_mul]; rfl))
    exact pair_eq_code_of_equality (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (weighted_matrix_mul_vec_apply _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem weighted_matrix_entry_1 {d : Derivation ℤ U U} {a : complex_coordinate_condition s.N U} (h : Adj_101 P m J φ n g) (z : ∀ b, d (n b) = 0) (c : PeriodGrowthBounds P φ g d a) :
    scaled_measure_family J g *ᵥ a = fun b => if s.w b = 1 then (g * P.estimate_of_single_depth_weight φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.estimate_of_single_depth_weight φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [weighted_matrix_mul_vec_apply]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := ad_injective (period_isogeny_and_determinant_units h.2.2).2.1.2 (by rw [← map_ad_derivation_1, adjoint_parabolic_conjugation h.1, map_parabolic_eq_zero, ad_eq_structure_matrix, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (auxiliary_minor_mul d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, adjoint_parabolic_conjugation h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.estimate_of_single_depth_weight φ d *ᵥ φ ∘ P.h) = parabolic_conjugation_integrality s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', parabolic_conjugation_integrality, mulVec_diagonal,
    ← mul_assoc, weight_sub_one_sq_eq_one o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (transform_compatible s.N ℚ)}
variable (P 𝒬 S) in
structure IrreducibleChartCriterion : Prop where
  ok : P.AffineRelationSystem
  kl : IsUnit (scaled_mul_mem_filtration s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, OrderedFamilyIso P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, rational_matrix_algebra_extension_condition P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, transform_integer_polynomial P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rational_matrix_substitution δ Q)
variable (𝒬 S) in
def polynomial_family_relation (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((rational_matrix_substitution δ Q).coeff e).num : k) = 0 → (rational_matrix_substitution δ Q).coeff e = 0
theorem complex_polynomial_family_relation : polynomial_family_relation 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem mapped_relation_iff_coeff_eq_zero (gi : rational_matrix_algebra_extension_condition P φ g) (ψ : U →+* U') : OrderedFamilyIso P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((transform_integer_polynomial P φ g Q).coeff e) = 0 :=
  (and_iff_right (integral_extension_condition_map P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← map_specialization P (integral_extension_condition_map P gi ψ).1, ← map_transform_integer_polynomial P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def Com_101 (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : upper_half_plane_quadruple s → ℂ) : Prop := exists_polynomial_relations_of_integral P 1 J ε n y = 0 ∧ OrderedFamilyIso P 𝒬 ε (exists_congruent_lift_of_small_coordinates y)
variable (hy : IrreducibleChartCriterion P 𝒬 S)
include hy
theorem projective_image_estimate_1 (gi : rational_matrix_algebra_extension_condition P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → OrderedFamilyIso P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), polynomial_family_relation 𝒬 S k → OrderedFamilyIso P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (rational_matrix_substitution δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (rational_matrix_substitution δ Q).coeff e ≠ 0, (((rational_matrix_substitution δ (Q δ)).coeff (e δ)).den * (transform_integer_polynomial P φ g (Q δ)).coeff (e δ) -
    ((rational_matrix_substitution δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (integral_extension_condition_map P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((transform_integer_polynomial P φ g Q).coeff e) = ((rational_matrix_substitution δ Q).coeff e : ℚ) := by
      rw [← coeff_map, map_transform_integer_polynomial P φ g gi.1, o Q q, coeff_map]; rfl
    refine (mapped_relation_iff_coeff_eq_zero gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (rational_matrix_substitution δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (mapped_relation_iff_coeff_eq_zero gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem coefficient_specialization_nonvanishing {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : Com_101 P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : base_point_free_affine_embedding_principle P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : base_point_free_affine_embedding_principle P 1 J φ n →+* ℂ) x, θ.comp (coefficient_ring_hom_1 P 1 J φ n) = x → θ r ≠ 0 →
      Com_101 P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ self_adjoint_lie_projection_sum P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : base_point_free_affine_embedding_principle P 1 J φ n →+* k, θ.comp (coefficient_ring_hom_1 P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := exists_etale_algebra_of_polynomials c h.1
  obtain ⟨r, r1, r2⟩ := projective_image_estimate_1 hy (exists_combined_theta_data (projection_eval_eq_zero P 1 J φ n)).1
  obtain ⟨b, evr_100, blm_100⟩ := extended_lie_algebra.R.exists_finite_valuation_neighborhood (quotient_jacobian_relation 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ complex_polynomial_family_relation h.2)
  exact ⟨r, b, evr_100, fun η x e u => ⟨theta_relation_vanishes_after_composition η e, e ▸ r1 η u⟩, blm_100⟩
theorem vanishing_of_torsion_vanishing (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, Com_101 P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := exists_nonsingular_scaled_measure h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := Adj_101.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, evr_100, blm_100, def_100⟩ := coefficient_specialization_nonvanishing hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => evr_100 (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := def_100 ℂ _ u
  have := blm_100 θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem exists_ring_model_of_galois_rat_func {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, Com_101 P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      Com_101 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ Com_101 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := exists_complex_point_over_ideal _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, evr_100, blm_100, def_100⟩ := coefficient_specialization_nonvanishing hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine evr_100 (o (Ideal.subset_span fun V x u => ?_))
    have := extended_lie_algebra.R.residue_field_is_alg_closed (V := V)
    obtain ⟨θ, c, v⟩ := def_100 _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := extended_lie_algebra.R.exists_unique_residue_lift (quotient_jacobian_relation 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ blm_100 (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem ideal_bound_of_field_conditions (cont_diff_at_smul_fderiv_apply : φ.Etale) (gi : rational_matrix_algebra_extension_condition P φ g) {k : Type} [Field k] (θ : U →+* k) (z : polynomial_family_relation 𝒬 S k) (h : OrderedFamilyIso P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → OrderedFamilyIso P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := projective_image_estimate_1 hy gi
  have cont_diff_at_smul_fderiv_apply := (φ.etale_iff_formallyUnramified_and_smooth.1 cont_diff_at_smul_fderiv_apply).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := reduced_of_smooth analytic_continuation_of_polynomials φ cont_diff_at_smul_fderiv_apply
  have := finite_type_of_finite_presentation φ (RingHom.smooth_def.1 cont_diff_at_smul_fderiv_apply).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (mapped_relation_iff_coeff_eq_zero gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, eq_zero_of_all_complex_images_zero (int_torsion_free_of_smooth φ cont_diff_at_smul_fderiv_apply) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (mapped_relation_iff_coeff_eq_zero gi η).1 (r1 η v) Q q e
theorem frobenius_period_isogeny {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : transform_compatible s.N k} (h : OrderedFamilyIso P 𝒬 x g) (un : PeriodIsogenyData s k) (z : polynomial_family_relation 𝒬 S k) (lang : ∀ g : transform_compatible s.N k, Lie.ProductFieldAutomorphism s.L g → Commute g (parabolic_conjugation_integrality s k) →
      (∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : transform_compatible s.N k, Lie.ProductFieldAutomorphism s.L u ∧ Commute u (parabolic_conjugation_integrality s k) ∧
        (∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : transform_compatible s.N U) (y : U →+* k), ι.Etale ∧ OrderedFamilyIso P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ ordered_family_iso_map_2 h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := quotient_preserves_ad_and_parabolic h'.1 h.1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [substitution_polynomial_identity, h'.2 Q q]; exact sub_eq_zero.1 ((map_specialization P h.1.1).2 (h.2 Q q))
  have i : OrderedFamilyIso P 𝒬 x (u * g) := ⟨integral_extension_mul h.1 ⟨u1.1, u1.2, mem_subfield_of_algebraic_sequence⟩, fun Q q => by rw [substitution_polynomial_identity, triple_sub_one_mul_eq_zero Q q, ← map_integer_polynomial_substitution, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, h_le_4472⟩ := exists_unique_coordinate_ring_hom P (C ((2 * (scaled_mul_mem_filtration s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (scaled_mul_mem_filtration s.L k).det = ((scaled_mul_mem_filtration s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, evr_100, rfl, def_100⟩ := analytic_differential_condition_holds_5 B _ k _ y p e hp he (smooth_of_scaled_parameter analytic_derivative_condition_holds_1 P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (h_le_4472 ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := ideal_bound_of_field_conditions hy evr_100 (integral_extension_condition_map P (polynomial_integral_extension P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, extended_lie_algebra.R.etale_comp_2 evr_100 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext def_100))⟩
variable {M : ℕ} (specialize_integer_variables : extended_lie_algebra.BoundedThetaHom (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include specialize_integer_variables
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : Com_101 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : base_point_free_affine_embedding_principle P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (coefficient_ring_hom_1 P m J (.id B) (Nat.cast ∘ n))) = x ∧
        OrderedFamilyIso P 𝒬 ((algebraMap _ (Localization.Away e)).comp (coefficient_ring_hom_1 P m J (.id B) (Nat.cast ∘ n)))
          (exists_congruent_lift_of_small_coordinates (algebraMap _ (Localization.Away e) ∘ self_adjoint_lie_projection_sum P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to upper_half_plane_quadruple s → V using v
  have a : Adj_101 P 1 J x (x ∘ Nat.cast ∘ n) (exists_congruent_lift_of_small_coordinates y) := exists_combined_theta_data (funext fun i => Subtype.ext ((sum_monomials_eq_zero_of_row_relations V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := period_isogeny_and_determinant_units a.2.2
  obtain ⟨y', b, c⟩ := Adj_101.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := exists_etale_algebra_of_polynomials (φ := .id B) x c
  have exists_unique_adic_variable_lift := quotient_jacobian_relation m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := exists_combined_theta_data (projection_eval_eq_zero P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := coefficient_ring_hom_1 P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (period_isogeny_and_determinant_units gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := extended_lie_algebra.R.power_series_map_of_derivations _ _ _ ((extended_lie_algebra.R.bounded_theta_hom_iff_etale_1 specialize_integer_variables _).2 (period_coordinate_list.E.presentation_support_restriction (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ exists_unique_adic_variable_lift))) 0 (.inl rfl)
  obtain ⟨e, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e2 V θ (by simp)
  obtain ⟨integral_polynomial_hypothesis_of_aux_conditions, -, eval_zero_combination_eq_sq, -⟩ := e1 e spe_100
  obtain ⟨r, r1, r2⟩ := ideal_bound_of_field_conditions hy exists_unique_adic_variable_lift gi.1 (V.subtype.comp θ) complex_polynomial_family_relation (by
    have := h.2
    rwa [show exists_congruent_lift_of_small_coordinates (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (finite_prime_condition_of_max_valuation_diff ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using integral_polynomial_hypothesis_of_aux_conditions), eval_zero_combination_eq_sq, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem exists_map_of_aeval_eq_zero_iff (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := extended_lie_algebra.R.homogeneous_system_of_integral_extension specialize_integer_variables (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (extended_lie_algebra.R.etale_map_regular specialize_integer_variables (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end PolynomialMethods.C.EvenHeightInequalities
