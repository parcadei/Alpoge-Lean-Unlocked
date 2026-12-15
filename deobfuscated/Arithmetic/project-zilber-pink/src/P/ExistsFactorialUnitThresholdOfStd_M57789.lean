import P.FermionicVacuumRelations_M45729
import P.TransferInvariantValuationPredicate_M21248
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.ValuedSubfields_1
open MvPolynomial finite_scale_index.Z PolynomialMethods.AckermannBounds_1
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)

variable {σ τ κ : Type} {η y : κ → ℂ} {S : Subring (ℂ × ℂ)} {D D' : ℕ} {B B' : ℝ} {f : MvPolynomial σ ℤ}
theorem integer_constraint_entry (g : linear_independent_and_pow_smul_mem_span Alg_100 S) (h : ∀ j, (η j, y j) ∈ S) : y ∈ upper_half_plane_quadruple η := fun _ u =>
  Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) y)).2 (fun P v => g.1 _ (v.2.subst (motive := fun a => (a, _) ∈ S)
    (transfer_invariant_valuation_predicate (RingHom.id ℂ) h P fun m => g.2 _ (v.1 m)))) u
theorem exists_factorial_unit_threshold_of_std {η y : σ → ℂ} (h : ∀ j, (η j, y j) ∈ S) (P : MvPolynomial σ ℤ) : (aeval η P, aeval y P) ∈ S :=
  transfer_invariant_valuation_predicate (algebraMap ℤ ℂ) h P fun m => intCast_mem S (P.coeff m)
theorem closed_projective_embedding_mono_1 (h : ClosedProjectiveEmbedding f D B) (d : D ≤ D') (b : B ≤ B') (p : 0 ≤ B') : ClosedProjectiveEmbedding f D' B' := fun t ρ r u =>
  (h t ρ r u).trans (mul_le_mul b (pow_le_pow_right₀ r d) (by positivity) p)
theorem zero_free_polydisc_rename_2 (h : ClosedProjectiveEmbedding f D B) (e : σ → τ) : ClosedProjectiveEmbedding (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem refinement_le_initial_bound (n : ℕ) : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 3 n ≤ A 1 n := by
  have p : ∀ a b, a ≤ b → 2 ^ a ≤ exists_uniform_valuation_bound_of_is_algebraic b := fun a b h => pow_le_span_bounded_monomials (by omega) (by omega)
  have := add_add_one_le_ack (4 + 1) n
  exact (p _ _ (p _ _ (p n n le_rfl))).trans ((iterate_le_ackermann 3 n).trans (((ack_mono_right 4 (by omega)).trans (ack_succ_succ 4 n).ge).trans
    (ack_succ_right_le_ack_succ_left 5 n)))

theorem exists_generators_and_derivations (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (dep : differentiable_function_integral_estimate.H.polynomial_condition_over_number_field) : exists_compatible_level_operators := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := dep κ ℂ x ∅ ∅ f R g subset_rfl fun n => (refinement_le_initial_bound n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (weighted_projectors_mul_inverse Alg_100 ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have definable_of_reindexed_polynomials : ∀ j, x j ∈ Alg_100 := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen Alg_100 (ht.comp e e.injective) fun i => ⟨x i, definable_of_reindexed_polynomials i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => exists_factorial_unit_threshold_of_std (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (definable_of_reindexed_polynomials j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (definable_of_reindexed_polynomials j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (definable_of_reindexed_polynomials j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (refinement_le_initial_bound _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ Alg_100).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), closed_projective_embedding_mono_1 (zero_free_polydisc_rename_2 (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, integer_constraint_entry G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (zero_free_polydisc_rename_2 u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

theorem frobenius_semilinear_generation (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (p2 : SiegelGeometry.scalar_extension_condition_1.BinaryPolynomial_1) : boolean_condition := by
  rintro s κ _ η _ R g n ⟨definable_formula_forall_of_reindex, eq⟩ ι _ π I rfl x hx ind
  obtain ⟨S, G, h, H⟩ := spec Alg_100 (ξ := η ∘ π) (x := x) fun P u => (aeval_map_algebraMap ℂ x P).symm.trans (hx _ (Ideal.subset_span
    ⟨fun m => coeff_map (algebraMap Alg_100 ℂ) P m ▸ (P.coeff m).2, (aeval_map_algebraMap ℂ _ P).trans u⟩))
  have c : Fintype.card (Fin s) ≤ R := (Fintype.card_le_of_injective _ definable_formula_forall_of_reindex.injective.of_comp).trans n
  let ψ : MvPolynomial (Fin s) ℤ →+* MvPolynomial ι Alg_100 := eval₂Hom (Int.castRingHom _) (X ∘ I)
  suffices k : ∀ j, ∃ y, (η j, y) ∈ S by
    choose y hy using k
    exact ⟨y, integer_constraint_entry G hy, funext fun i => sub_eq_zero.1 (G.1 _ (by simpa using sub_mem (hy (π i)) (h i)))⟩
  · intro j
    obtain ⟨Q, a, b, d⟩ := eq j
    obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
    refine H (η j) (ψ (optionEquivLeft ℤ _ Q).leadingCoeff) (fun z => d ?_) ?_
    · rw [(map_eq_zero_iff _ (optionEquivLeft ℤ _).injective).1 (Polynomial.leadingCoeff_eq_zero.1 (ind _ (closed_projective_embedding_mono_1 (p2 _ _ R (2 ^ R)
        ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => (optionEquivLeft_coeff_coeff ℤ Q _ μ).symm.subst (motive := fun a : ℤ => |(a : ℝ)| ≤ _) (a2 _))
        (special_linear_small_rank (k := 0) g) ?_ (by positivity)) ((RingHom.congr_fun (ringHom_ext (f := (aeval (R := ℤ) (x ∘ I)).toRingHom)
          (g := (aeval (R := Alg_100) x).toRingHom.comp ψ) (by simp) (by simp [ψ])) _).trans z))), map_zero, map_zero]
      exact_mod_cast ((mat_101 (pow_le_span_bounded_monomials (a := R + 1) (b := Fintype.card (Fin s)) (x := R) (by omega) (by omega))
        (pow_le_span_bounded_monomials (a := 2) (b := R) (by omega) (by omega))).trans (special_linear_small_rank (k := 2) g)).trans Nat.lt_two_pow_self.le
    obtain ⟨P, m, e⟩ := ((aeval (R := Alg_100) (η ∘ π)).toRingHom.comp ψ).isIntegralElem_leadingCoeff_mul (optionEquivLeft ℤ _ Q) (η j)
      ((opt _ _ Q).1.trans (by simpa [ψ, Function.comp_def] using b))
    exact ⟨P.map ψ, m.map ψ, (Polynomial.eval₂_map _ _ _).trans e⟩

end PolynomialMethods.Z.ValuedSubfields_1
