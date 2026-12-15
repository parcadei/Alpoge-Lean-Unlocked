import P.DistLeOfRareResidueError_M86397

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p N M : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : transform_compatible n A} {Z : complex_coordinate_condition n A} {φ : A →+* A}

theorem symplectic_phase_eq {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : transform_compatible n A) {v v' : complex_coordinate_condition n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace PairedRepresentationBounds
variable (E : PairedRepresentationBounds H μ A)
include E
theorem padic_subfield_of_differential_bound_1 (a : differential_family_bound p H μ Λ G) : bounded_lattice_pairs_of_mem p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact valuation_eq_one_of_mul_eq_one (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.bilinear_transform_intertwines x, ⟨_, E.opposite_weight_product_eq_prime_sq_smul⟩, diagonal_germ_bound (H := H) (S := Λ) Λ.zero_mem _⟩ (padic_subfield_at_zero a)
theorem padic_subfield_of_differential_bound (a : differential_family_bound p H μ Λ G) (N : ℕ) : bounded_lattice_pairs_of_mem p H Λ N (twisted_matrix_product φ G N) := by
  induction N with
  | zero => exact padic_subfield_at_zero one_action_witt_lift
  | succ N ih => exact valuation_eq_one_of_mul_eq_one (padic_subfield_map ih φ) (E.padic_subfield_of_differential_bound_1 a)
theorem pair_double (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (coordinate_bounds_double_dim φ G Γ N) :=
  ⟨⟨a.wn.1, eventually_comap_eq a.wn.2 _⟩, two_mul N ▸ valuation_eq_one_of_mul_eq_one (padic_subfield_map a.up _) (E.padic_subfield_of_differential_bound a.wn.1 N),
    coeff_mul_sub_extremes_mem (G' := G.map (φ ^ N : A →+* A)) (twisted_matrix_product_succ N).symm (map_of_intertwining a.adjoint_commutator_estimate _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem scaled_matrix_defect_mem (r : IsRegular (p : A)) (a : bounded_lattice_pairs_of_mem p H Λ N Γ) (b : RingBifiltration H (-μ) Γ) : wit_100 H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : valuation_tuple_equivalent H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.valuation_tuple_equiv_zero i h]; exact Λ.zero_mem
  have := E.sum_mul_map_sub_sum (S := {s | s ⬝ᵥ μ < 0}) ((complex_eigenspace_factorization.1 b).presentation_support_restriction _ (is_regular_det_of_prime_regular r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.ad_sub_1, L.ad_smul_of_comm_ring, sub_mul, ← a.1, E.adjoint_eq_canonical_transform, smul_mul_assoc, ← smul_sub, canonical_transform, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (GermExpressionBound.aeval_preserves_congruence (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).exi_106 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem subspace_condition_mul_vec (a : valuation_transform_condition H Λ g) (b : RingBifiltration H (-μ) g) (z : wit_100 H μ Λ Z) : wit_100 H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (complex_eigenspace_factorization.1 b).aeval_preserves_congruence (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, GermExpressionBound.aeval_preserves_congruence (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem con_101 (r : IsRegular (p : A)) (a : valuation_transform_condition H Λ g) (b : RingBifiltration H (-μ) g) : ∃ Y, wit_100 H μ Λ Y ∧ ∀ (c : A) Z, wit_100 H μ Λ Z →
    (bounded_bilinear_relation_complexity p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.scaled_matrix_defect_mem r (padic_subfield_at_zero a) b
  have d : ∀ (s : ℤ) (x : complex_coordinate_condition n A), valuation_tuple_equivalent H {v | v ⬝ᵥ μ = s} x → bounded_bilinear_relation_complexity p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [bounded_bilinear_relation_complexity, mulVec_diagonal, z]
      · rw [bounded_bilinear_relation_complexity, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : bounded_bilinear_relation_complexity p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.valuation_tuple_equiv_zero i e)).trans (zero_dotProduct μ)
  have e2 : bounded_bilinear_relation_complexity p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have spe_100 : bounded_bilinear_relation_complexity p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.subspace_condition_mul_vec a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, spe_100, eq_add_of_sub_eq e2]
  module
theorem affine_relation_bifiltration_transfer (P : comm_ring_condition p A) (φ : A →+* A) (a : differential_family_bound p H μ Λ G) (u : IsUnit (exists_open_root_multiplicity_bound H μ G)) : ∃ k g, valuation_transform_condition H Λ k ∧ RingBifiltration H μ k ∧
    valuation_transform_condition H Λ g ∧ RingBifiltration H (-μ) g ∧ com_120 φ G (bounded_bilinear_relation_complexity p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ Q : transform_compatible n A, (∀ v, wit_100 H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, wit_100 H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, wit_100 H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => valuation_tuple_equivalent.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (bracket_quadratic_form_le v) φ
  have weighted_projectors_mul_inverse : ∀ v, valuation_transform_condition H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    siegel_arithmetic_action_mul (E.exi_106.extension_condition_of_polynomial_subspace (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (exists_computable_bound H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.exi_106.is_unit_of_quotient_tests (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.map_exp_sub_of_intertwines, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), ex_zero_2, one_mul, ← map_derivation_matrix_eq_sum_1]
      exact ((isUnit_iff_isUnit_det _).2 (det_transformed_eq_det_neg_weight (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.exi_106.exi_138 (weighted_projectors_mul_inverse v) (un v)).exists
  obtain ⟨v, e, -⟩ := exists_base_coordinates_of_galois_stable_line (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (valuation_tuple_equivalent.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (induced_homology_map (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.exi_106.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).exi_138 (map_aeval_matrix (weighted_projectors_mul_inverse v') _)
      (is_unit_map_matrix_invariant (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.map_exp_sub_of_intertwines] at m b
    have m1 := m v
    rw [symplectic_phase_eq (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : wit_100 H (-μ) Λ v := e ▸ valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have weighted_projectors_mul_inverse := weighted_projectors_mul_inverse v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [definable_formula_exists_arrays v z] at t weighted_projectors_mul_inverse lo
  have s : GermExpressionBound H (localized_indicator_weight_sub_eq μ) (ad H.L A v) := valuation_tuple_equivalent.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.exi_106.extension_condition_of_polynomial_subspace z, complex_eigenspace_factorization.2 (((diagonal_germ_bound (localized_indicator_weight_sub_eq μ).zero_mem _).add s).add (GermExpressionBound.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (localized_indicator_weight_sub_eq μ).add_mem s t) _)), siegel_arithmetic_action_mul weighted_projectors_mul_inverse (E.exi_106.extension_condition_of_polynomial_subspace t.1), t.2, ?_⟩
  rw [com_120, mul_assoc, mul_assoc, E.exi_106.ex_mul_ex_eq_one_of_add_eq_zero z, mul_one, E.map_exp_sub_of_intertwines, ← mul_assoc, ← mul_assoc, E.exponential_bilinear_identity lo]
theorem eventually_plane_integral_estimate (P : comm_ring_condition p A) (a : valuation_transform_condition H Λ g') (b : RingBifiltration H (-μ) g) (b' : RingBifiltration H (-μ) g')
    (c : com_120 φ (bounded_bilinear_relation_complexity p H μ A * g) (bounded_bilinear_relation_complexity p H μ A * g') Γ) (u : IsUnit g.det) : RingBifiltration H (-μ) Γ := by
  have := P.2
  have e : bounded_bilinear_relation_complexity p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * bounded_bilinear_relation_complexity p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : RingBifiltration H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := exists_leibniz_correction (exists_leibniz_correction (induced_homology_map (exists_nonzero_product_inv_mem b' (analytic_at_det_of_entries a)) (Ideal.Quotient.mk _)) this) (induced_homology_map b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : valuation_transform_condition H Λ k) (b : RingBifiltration H μ k) (z : wit_100 H μ Λ Z)
    (h : RingBifiltration H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, wit_100 H μ Λ Y ∧ RingBifiltration H μ (ex H (π • Y) * Γ) := by
  have x := siegel_arithmetic_action_mul (E.extension_condition_of_polynomial_subspace (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.exists_unique_bifiltration_parameter r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.map_exp_sub_of_intertwines, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), ex_zero_2, one_mul]
    exact induced_homology_map b _ : RingBifiltration H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := exists_leibniz_correction (exists_nonzero_product_inv_mem e (analytic_at_det_of_entries (siegel_arithmetic_action_mul x (E.extension_condition_of_polynomial_subspace y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries x),
    inv_eq_left_inv (E.ex_mul_ex_eq_one_of_add_eq_zero y'), ← smul_neg] at this
end PairedRepresentationBounds

theorem exists_primitive_element_over_basis (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : pair_lift_with_constant_coefficients := adic_complete_prime_lifting fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_double a, fun k _ h => ⟨ring_bifiltration_of_mul_right h (is_regular_det_of_prime_regular P.1 a.up), (exists_leibniz_correction · h)⟩, ?_⟩
  rintro m ψ _ group_eq _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, spe_100, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, def_101⟩, ⟨a2, ist_100⟩, ⟨a3, matrix_criterion_of_valuation_reduction⟩, le_one_sub_inv_mul, parameter_product_le_1⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := bilinear_left_cancel P.1 e
  have o : ∀ M : transform_compatible n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : BasePointFreeForms m A →+* A) = M := fun M => rfl
  have finite_prime_condition_of_max_valuation_diff := map_of_intertwining a.adjoint_commutator_estimate MvPowerSeries.C (RingHom.ext w.2.2.2)
  have integral_polynomial_hypothesis_of_aux_conditions := congrArg (·.map ψ) e2
  have eval_zero_combination_eq_sq := congrArg (·.map MvPowerSeries.constantCoeff) spe_100
  simp only [com_120, Matrix.map_mul, map_canonical_polynomial, o, ist_100, parameter_product_le_1, mul_one] at spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
  refine ⟨⟨⟨⟨_, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (eval_fixed_of_mem (map_aeval_matrix a3 ψ)) (map_aeval_matrix b _)) a1, rfl⟩, _, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (map_aeval_matrix b' MvPowerSeries.C) a2) (eval_fixed_of_mem le_one_sub_inv_mul), ?_⟩,
    by simpa using valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (p := p) le_one_sub_inv_mul) (padic_subfield_map a.up _), ?_⟩, ?_, eval_zero_combination_eq_sq, by rw [Matrix.map_mul, parameter_product_le_1, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← spe_100, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries le_one_sub_inv_mul)]
  · rw [com_120, ← mul_assoc, spe_100, mul_assoc, e1, ← mul_assoc, finite_prime_condition_of_max_valuation_diff, Matrix.map_mul, ← mul_assoc _ (bounded_bilinear_relation_complexity p H μ _) (_ * α), mul_assoc (β'.map ψ),
      integral_polynomial_hypothesis_of_aux_conditions, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← matrix_criterion_of_valuation_reduction]
      exact Matrix.ext fun i j => DFunLike.congr_fun (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix a3 ψ)), this, inv_one, one_mul, o, def_101, mul_one]
theorem valuation_pow_degree_le_of_total_degree_le : ring_bifiltration_of_corrected_pair := adic_complete_prime_lifting fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, shifted_commutator_sandwich_eq_zero, mul_106, g1, g2, c⟩ := E.affine_relation_bifiltration_transfer P φ a.wn.1 u
  obtain ⟨k', g', k1', ad_inclusion_eq, backward_orbit_level_compatibility, h_loc_24544, c'⟩ := E.affine_relation_bifiltration_transfer P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', backward_orbit_level_compatibility, rfl⟩, padic_subfield_mul_transform k1' a.up (eval_fixed_of_mem shifted_commutator_sandwich_eq_zero),
    coeff_mul_sub_extremes_mem (continuous_at_period_matrix c (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero)) (coeff_mul_sub_extremes_mem a.adjoint_commutator_estimate c')⟩
  have e0 : coordinate_bounds_double_dim φ (bounded_bilinear_relation_complexity p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * coordinate_bounds_double_dim φ G Γ N := by
    rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, mul_assoc, twisted_product_intertwines c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, wit_100 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.scaled_matrix_defect_mem P.1 b.up (E.eventually_plane_integral_estimate P backward_orbit_level_compatibility g2 h_loc_24544 b.adjoint_commutator_estimate (analytic_at_det_of_entries g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.con_101 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.con_101 P.1 backward_orbit_level_compatibility h_loc_24544
  have e := congrArg (· *ᵥ E.h) b.adjoint_commutator_estimate
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.map_paired_representation φ E, map_mul_vec_comp_eq_comp_mul_vec, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => dist_le_of_rare_residue_error l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, wit_100 H μ Λ X ∧ twisted_matrix_product φ (bounded_bilinear_relation_complexity p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [twisted_matrix_product, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y⟩ := E.con_101 P.1 (map_aeval_matrix backward_orbit_level_compatibility (φ ^ j)) (induced_homology_map h_loc_24544 _)
      refine ⟨_, valuation_tuple_equivalent.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) mixed_anticommutator_eq_scaled_delta ((p : B) ^ d)) (E.subspace_condition_mul_vec (map_aeval_matrix backward_orbit_level_compatibility (φ ^ j)) (induced_homology_map h_loc_24544 _) x), ?_⟩
      rw [twisted_matrix_product_succ, ← mulVec_mulVec, e, Matrix.map_mul, map_canonical_polynomial, y _ _ (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := valuation_tuple_equivalent.smul x' (p : B)
  rw [mulVec_mulVec, twisted_product_intertwines b.adjoint_commutator_estimate, ← coordinate_bounds_double_dim] at e
  have U := (valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (E.extension_condition_of_polynomial_subspace x'')) (E.pair_double b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.exp_mul_vec_eq_add x'', E.extension_apply_lower x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul_of_comm_ring, smul_mul_assoc, E.adjoint_eq_canonical_transform] at U
  refine E.left P.1 (exists_section_derivative_matrix P) (map_aeval_matrix k1' (φ ^ N)) (induced_homology_map ad_inclusion_eq _) x' ?_
  rw [← e0, ← mul_assoc]
  refine exists_leibniz_correction (fun i j h => ?_) mul_106
  have := congrFun₂ (smul_cancel_of_regular (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, le_one_sub_inv_mul⟩ := abs_le.1 (E.w j)
  rw [canonical_transform, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * coordinate_bounds_double_dim φ _ Δ N : transform_compatible n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.exists_rescaled_parameter_bounds
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
