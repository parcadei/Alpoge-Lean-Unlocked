import P.FormalPointLift_M42851
import P.TendstoOfFlatValuationTransfer_M91826
import P.LieWeightGenerator_M65558
import P.FiniteFamilyOfLowerBound_M59743
import P.DefinableCoordinateBounds_M15790
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace indexed_polynomial_row.EventuallyRingHom IntegralFieldPolynomials

theorem IntegralFieldPolynomials.lead : polynomial_variable_condition_1 := fun _ _ _ fixed_subfield z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 fixed_subfield, transform_submodule_eq fixed_subfield z h _ (.inl rfl), transform_submodule_eq fixed_subfield z h _ (.inr rfl)⟩

theorem exists_local_modular_solution : bounded_degree_field_witness := fun κ κ' _ _ 𝓡 => (polynomial_variable_extension IntegralFieldPolynomials.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (effective_bound_of_prime_power_window hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (exp_pow_le_exp_quartic hX _ c)⟩, f⟩⟩

namespace MatrixReindexing_1
variable {n l c : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def det_scaled_evaluations_eq_smul {A : Type} [CommRing A] (z : Fin c → A) : transform_compatible n A := (w.map fun p => growth_subalgebra.x H p.1 (z p.2)).prod
def CanonicalAnticommutationRelations : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = det_scaled_evaluations_eq_smul H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (det_scaled_evaluations_eq_smul H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : transform_compatible n (MvPolynomial _ ℚ)) i j}
theorem exists_annihilating_coefficient_matrix (M : transform_compatible n ℂ) (z : Fin c → ℂ) : (∀ f ∈ CanonicalAnticommutationRelations H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    RingBifiltration H μ (det_scaled_evaluations_eq_smul H w z) ∧ ∀ i ∈ J, ∀ j, (det_scaled_evaluations_eq_smul H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (det_scaled_evaluations_eq_smul H w fun r => MvPolynomial.X (.inr r)) = det_scaled_evaluations_eq_smul H w z := by
    rw [det_scaled_evaluations_eq_smul, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (growth_subalgebra.map_matrix_generator φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (det_scaled_evaluations_eq_smul H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = det_scaled_evaluations_eq_smul H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem linear_coeff_mem_growth_subalgebra (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : det_scaled_evaluations_eq_smul H w z ∈ growth_subalgebra.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.exists_uniform_valuation_bound_of_is_algebraic ν u * growth_subalgebra.x H i a = growth_subalgebra.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.exists_uniform_valuation_bound_of_is_algebraic ν u)
    {t : transform_compatible n ℂ} (m : t ∈ growth_subalgebra.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => growth_subalgebra.x H p.1 p.2).prod * t = t * (s'.map fun p => growth_subalgebra.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', growth_subalgebra.x H i a * t = t * growth_subalgebra.x H i a' := by
    unfold growth_subalgebra.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', h_loc_19278, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (h_loc_19278 i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end MatrixReindexing_1

open MatrixReindexing_1 in
theorem affine_relation_arithmetic_action : polynomial_arithmetic_valuation_condition := fun s => by
  classical
  obtain ⟨c₀, -, differential_subsystem_condition⟩ := growth_subalgebra.binary_lie_comparison_property.valuation_field_property_5 _ _ s.H s.hH.1
  obtain ⟨c₁, -, partial_derivative_relations⟩ := growth_subalgebra.number_field_valuation_condition_holds_1 _ _ s.H s.hH.1
  have ok : ∀ c, growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (partial_derivative_relations ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj IntegralFieldPolynomials.lead (fun L _ _ => exists_complex_automorphism_between_embeddings) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => polynomial_variable_extension IntegralFieldPolynomials.lead _ _ (CanonicalAnticommutationRelations s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := pj k _ L fd (effective_bound_of_prime_power_window hX) hL g
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, t, triple_sub_one_mul_eq_zero, u4⟩ := differential_subsystem_condition ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [growth_subalgebra.endomorphism_product_single, growth_subalgebra.endomorphism_product_single, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) triple_sub_one_mul_eq_zero
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (mem_subfield_of_algebraic_sequence p k).1
  obtain ⟨w, z, rfl⟩ := exists_common_coordinate_indexing u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have wei_121 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have admissible_polynomial_family_estimate : ∀ a, a ∈ growth_coordinate_locus s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((effective_bound_of_prime_power_window hX).trans (le_self_pow₀ (by linarith [effective_bound_of_prime_power_window hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (exists_annihilating_coefficient_matrix _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * det_scaled_evaluations_eq_smul s.H w z = q from u4.symm]
          exact (admissible_polynomial_family_estimate _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (dot_product_singleton_words l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [exists_annihilating_coefficient_matrix] at connected_invariant_open_comparison
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have bilinear_operation_bound : ∀ v, (∀ l, L l *ᵥ v = 0) → det_scaled_evaluations_eq_smul s.H w b *ᵥ v ∈ growth_coordinate_locus s Λ := fun v h => (admissible_polynomial_family_estimate _).2 fun i a => by
    rw [← ad_cube_apply_eq_ad_apply v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (connected_invariant_open_comparison.2 i a j) (v j))
  refine ⟨k', b, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(scaled_product_le_scaled_sq i).1, pairing_eq_zero_of_dot_eq_zero.mono (pairing_eq_zero_of_dot_eq_zero.up (effective_bound_of_prime_power_window hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (scaled_product_le_scaled_sq i).2)) (exp_pow_le_exp_quartic hX _ _)⟩,
    _, linear_coeff_mem_growth_subalgebra _ w wei_121 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, connected_invariant_open_comparison.1, fun v => ⟨fun h => (e v).1 ((admissible_polynomial_family_estimate _).2 (mul_vec_mem_of_reverse_inclusion (R.1 q m).1.1
      (R.1 _ (linear_coeff_mem_growth_subalgebra _ w wei_121 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (admissible_polynomial_family_estimate _).1 (bilinear_operation_bound v ((e v).1 ((admissible_polynomial_family_estimate _).2 a)))) v ((admissible_polynomial_family_estimate _).1 h))), bilinear_operation_bound v⟩⟩
end finite_scale_index.PadicLieComparison
