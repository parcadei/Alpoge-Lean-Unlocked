import P.EventuallyReduceMulSpanPow_M89954
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithmeticPolynomials_5.B
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality Z
open w_arith.V (FieldValuedPoint)
open Fintype (card)
namespace Z
theorem alg_of_size_generator {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : Alg_102 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), bounded_sub_of_same_bound (variable_degree_and_coeff_sum_le _) (variable_degree_and_coeff_sum_le _), by simp⟩
theorem map_aeval_matrix {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : Alg_102 g t a) :
    Alg_102 g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← comp_option_elim, ← polynomial_intertwine_of_linear, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : FieldValuedPoint K F), ChartedDeformationData z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have exists_subst_hom_preserving_constant : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := exponential_integrability_field_condition ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, exists_subst_hom_preserving_constant, aeval_aeval_rename]
          exact (congrArg (aeval · (ρ i)) (comp_option_elim (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, exists_subst_hom_preserving_constant] at this
          exact quotient_jacobian_relation S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (comp_option_elim (x ∘ .inl) i Subtype.val)).symm.trans this
theorem quotient_mem_of_not_exceptional {x : ι → K} {x₀ : ι → F} {z : FieldValuedPoint K F} (lc : ChartedDeformationData z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (IsQuasiperiodicLift : Inv_100 G (x ∘ ε) x) (e : ¬ Exceptional_1 (T 8 G) (x₀ ∘ ε)) {a} (h : Quo_100 G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, normalized_inverse_data_of_eval, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have image_mem_of_dual_frames : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => polynomial_intertwine_of_linear z.A.subtype x' P
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, combine_algebra_blocks, mul_idempotent_both⟩ := hypersurface_bound_of_jacobian K _ _ G _ x (aeval x q) IsQuasiperiodicLift ⟨q, 1, normalized_inverse_data_of_eval, evr_100, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← image_mem_of_dual_frames p]
  rw [← image_mem_of_dual_frames q] at n mul_idempotent_both ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, eventually_eq_of_equal_invariants, analytic_comparison_of_trace⟩ := relation_of_vanishing_specialization z.φ (t := x' ∘ ε) m0 n mul_idempotent_both ((eigenvalue_valuation_eq_of_integral_left_mul _).symm.trans h)
  exact ⟨_, eventually_eq_of_equal_invariants, bounded_option_coeff combine_algebra_blocks j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (eigenvalue_valuation_eq_of_integral_left_mul (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : FieldValuedPoint K F) : ∃ z' : FieldValuedPoint L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold FieldValuedPoint.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem pro_100 {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, Alg_102 g (fun t : S => x (.inl t)) (x (.inl i))) : Inv_100 g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact eventually_common_zero_condition (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact exceptional_mono_genus (alg_of_size_generator (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem homogeneous_orbit_approximation_bound (congruent_up_to_unit_transfer : number_field_valuation_condition_129) : uniform_valuative_condition := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have trace_ad_mul_ad_eq_dot_product := le_iterate 2 k
  have derivation_pairing : 65536 ≤ T 2 k := contains_special_linear_growth 2 k
  choose ρ b r d using fun i => congruent_up_to_unit_transfer F S _ (c i) k (fun h => e (eventually_common_zero_condition Sum.inl_injective h (exists_alg_hom_of_relations 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, Alg_102 (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    exceptional_mono_genus (alg_of_size_generator (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      bounded_mv_polynomial_mono (b i) (flat_local_transfer_1 1 1 (Le.mul (j := 0) (.measure_singleton_eq_zero h2) (.measure_singleton_eq_zero (le_iterate 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := vanishing_of_monomial_relations K
  obtain ⟨z', hz⟩ := push φ z
  have mem_zero_locus_iff := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => map_aeval_matrix φ (A i),
    ⟨fun i => mem_zero_locus_iff (.inl i), fun p => mem_zero_locus_iff (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact pro_100 (algebraic_independent_comp_ring_hom φ i) (by omega) (by omega) fun i => map_aeval_matrix φ (A i)
  · rintro a ⟨p, q, bp, normalized_inverse_data_of_eval, n, o⟩
    rw [← polynomial_intertwine_of_linear, ← polynomial_intertwine_of_linear] at o
    rw [← polynomial_intertwine_of_linear] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (quotient_mem_of_not_exceptional lc v (pro_100 i (by omega) (by omega) fun i => exceptional_mono_genus (A i) hG)
      (fun h => e (exceptional_mono_genus ((E (Sum.elim c y)).symm ▸ h :) (transform_mono (by omega) le_rfl))) ⟨p, q, bp, normalized_inverse_data_of_eval, n, mul_inv_cancel_left₀ n _⟩)).1

end ArithmeticPolynomials_5.B
