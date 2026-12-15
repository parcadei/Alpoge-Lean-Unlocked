import P.ExistsRingMapsWithNilpotentImages_M75305
import P.LiftUnique_M13043
import P.AbsoluteValueValuationConditionHolds_M36025
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.ValuedFieldIntegration
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 SiegelGeometry.weighted_degree_sequence_condition.Int_100
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100 rational_polynomial_eval rational_eval_eq_aeval rational_eval_mem
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem exists_zero_free_polydisc_1 (f : MvPolynomial τ ℤ) : ∃ Y, ZeroFreePolydisc f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (ClosedProjectiveEmbedding.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((closed_projective_embedding_mono a (Nat.le_add_right x y)).add (closed_projective_embedding_mono b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, zero_free_polydisc_mul_1 a (zero_free_polydisc_variable i)⟩
theorem polynomial_valuation_bound_mono {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : polynomial_valuation_bound_3 p Y) (l : Y ≤ Y') : polynomial_valuation_bound_3 p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => closed_projective_embedding_mono (h.2.2 k) l⟩
theorem exists_common_annihilating_polynomial {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ mem_valuation_subring_of_over T) : ∃ p Y, polynomial_valuation_bound_3 p Y ∧ ∀ i, p.eval₂ (eval_int_mv_polynomial T) (a i) = 0 := by
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun i => mem_iff_is_integral.1 (h i)
  choose Y hY using fun k => exists_zero_free_polydisc_1 ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => bracket_quadratic_form_le i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact closed_projective_embedding_mono (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using zero_free_polydisc_nat_cast (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (definable_formula_exists_arrays i)
theorem exists_integer_multiple_polynomial (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, frame_residual, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 frame_residual, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem rational_eval_map_int (g : MvPolynomial σ ℤ) : rational_polynomial_eval T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (rational_polynomial_eval T).comp (map (Int.castRingHom ℚ))) (g := eval_int_mv_polynomial T) (RingHom.ext_int _ _)
    fun i => by simp [eval_int_mv_polynomial]) g
theorem exists_common_integral_multiplier_1 {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem exists_nat_mul_eval_mem_range (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * rational_polynomial_eval T f ∈ (eval_int_mv_polynomial T).range :=
  (exists_integer_multiple_polynomial f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((rational_eval_map_int g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem exists_nat_mul_mem_generated_ring {a : L} (h : a ∈ divisor_section_space_1 T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ mem_valuation_subring_of_over T := by
  obtain ⟨p, hp, e⟩ := mem_section_space_iff_integral.1 h
  obtain ⟨M, M0, hM⟩ := exists_common_integral_multiplier_1 (Finset.range p.natDegree) _ fun k => exists_nat_mul_eval_mem_range (T := T) (p.coeff k)
  refine ⟨M, M0, mem_integral_closure_of_monic_root (p := (p.map (rational_polynomial_eval T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (aeval_mem_of_integral_coeffs _ (generator_mem_1 T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem exists_map_of_aeval_eq_zero_iff [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (ApproximateDerivation_1.lie_residual_commutes σ L T hT F).1 t
  obtain ⟨j, e⟩ := exists_extrema_of_bounded_zpow hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (coordinate_mem_generated T i)).trans (h i)⟩
theorem exists_automorphism_of_minpoly_root_1 {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure ConvexEquivariantParametrization (κ : Type) where
  n : ℕ
  K : Type
  [group_action_of_lie_data : Field K]
  [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ mem_valuation_subring_of_over x
  cont_diff_and_polynomial_of_linear_generators : ∀ i, M * x i ∈ (eval_int_mv_polynomial ξ).range
attribute [instance] ConvexEquivariantParametrization.group_action_of_lie_data ConvexEquivariantParametrization.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ConvexEquivariantParametrization.ac

theorem exists_parametrization_ker_eq_prime {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : ConvexEquivariantParametrization κ, RingHom.ker (rational_polynomial_eval G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := derivation_submodule_transfer ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := ApproximateDerivation_1.exists_extension_of_integral_injective _ _ K g.toRingHom (rational_polynomial_eval x) g2 g1 hx.1
  have inj := injective_of_integral_comp g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := exists_map_of_aeval_eq_zero_iff hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : rational_polynomial_eval (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := lift_unique_1 fun i => rational_polynomial_eval_var i
  obtain ⟨M, M0, hM⟩ := exists_common_integral_multiplier_1 Finset.univ _ fun i => exists_nat_mul_mem_generated_ring (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (mem_section_space_iff_integral.2 (hψ ▸ integral_elem_map ψ (g2 _)))
  obtain ⟨M', FreeGradedGenerators, hM'⟩ := exists_common_integral_multiplier_1 (a := x) Finset.univ (eval_int_mv_polynomial fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : rational_polynomial_eval (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← rational_polynomial_eval_var (T := x) i, ← hψ]; rfl
    exact this ▸ exists_nat_mul_eval_mem_range f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 FreeGradedGenerators, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (rational_polynomial_eval fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem ConvexEquivariantParametrization.matrix_relation_of_mem {κ : Type} (G : ConvexEquivariantParametrization κ) (i : κ) : G.ξ i ∈ divisor_section_space_1 G.x := mem_section_of_nat_mul_mem G.pos (mem_field_of_mem_valuation_set (G.int i))
theorem ConvexEquivariantParametrization.field_range_le_of_ratios_generate {κ : Type} (G : ConvexEquivariantParametrization κ) {s : κ → ℂ} (h : RingHom.ker (rational_polynomial_eval G.ξ) ≤ RingHom.ker (rational_polynomial_eval s)) :
    ∃ p : divisor_section_space_1 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := ApproximateDerivation_1.ext _ (divisor_section_space_1 G.x) ℂ ((rational_polynomial_eval G.ξ).codRestrict _ (rational_eval_mem _ G.matrix_relation_of_mem (rat_cast_mem _))) (rational_polynomial_eval s) (fun a =>
    is_integral_of_comp_injective (i := (divisor_section_space_1 G.x).subtype) Subtype.val_injective ((is_integral_adjoin_iff_monic_eval_eq_zero (rational_polynomial_eval G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => rational_polynomial_eval_const (T := G.ξ) q ▸ hO _
      refine mem_iff_forall_valuation_subrings.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.cont_diff_and_polynomial_of_linear_generators i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ aeval_mem_of_integral_coeffs O (fun i => rational_polynomial_eval_var (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [val_of_cross_mul p (G.matrix_relation_of_mem i), ← rational_polynomial_eval_var (T := s) i, ← hp]; exact congrArg p (Subtype.ext (rational_polynomial_eval_var i).symm)⟩

theorem smooth_exterior_expression (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (h_arg_627 : ∀ s ∈ 𝒮, s o = ζ)
    (h : ConvexEquivariantParametrization κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (ConvexEquivariantParametrization κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : divisor_section_space_1 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : ConvexEquivariantParametrization κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (rational_polynomial_eval G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (exists_parametrization_ker_eq_prime ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := exists_parametrization_ker_eq_prime P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := exists_automorphism_of_minpoly_root_1 hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, h_arg_627 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : ConvexEquivariantParametrization κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((rational_eval_map_int _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((rational_eval_map_int _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := exists_injective_aeval_in_adjoin _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (rational_polynomial_eval s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((rational_eval_map_int _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).field_range_le_of_ratios_generate (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem adjoin_finrank_le_card (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[matrix_submodule T] L) i, g (x i) ∈ R) :
    Module.finrank (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := finite_dimensional_adjoin_finite (K := matrix_submodule T) x
  rw [← AlgHom.card (matrix_submodule T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (exists_automorphism_extending_embedding _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem finrank_le_card_of_conjugates (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[matrix_submodule T] L, g a ∈ R) : finrank_adjoin_le_card_of_galois_labels T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := adjoin_finrank_le_card hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem mem_of_iterate_smul_relation [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[matrix_submodule T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : polynomial_valuation_bound_3 p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[matrix_submodule T] L) a, p.eval₂ (eval_int_mv_polynomial w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (eval_int_mv_polynomial w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : eval_int_mv_polynomial (fun i => g (w i)) = (g : L →+* L).comp (eval_int_mv_polynomial w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_int_mv_polynomial]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem bounded_algebraic_integer_of_scaled_root (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : polynomial_valuation_bound_3 p Y) (h_loc_2383 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, BoundedAlgebraicInteger T (ν * w i) Y) {a : L} (e : p.eval₂ (eval_int_mv_polynomial w) a = 0) : BoundedAlgebraicInteger T (ν ^ Y * a) (definable_coordinate_bounds Y) := by
  simpa using scaled_correction_lift level_subgroup.analytic_composition_bound box_parametrization_principle.valuation_absolute_value_estimate hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 h_loc_2383 hν hw bounded_algebraic_integer_zero (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem le_coordinate_estimate (Y : ℕ) : Y ≤ definable_coordinate_bounds Y := Nat.le_add_left _ _
theorem bounded_integer_family_estimate (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : polynomial_valuation_bound_3 p Y)
    (hq : polynomial_valuation_bound_3 q Y) (h_loc_2383 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, BoundedAlgebraicInteger T (t i) Y ∧ t i ∈ matrix_submodule T) (hu : ∀ i, q.eval₂ (eval_int_mv_polynomial t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (eval_int_mv_polynomial u) a = 0 → ν ^ definable_coordinate_bounds Y * a ∈ mem_valuation_subring_of_over T ∧
      ∀ b, p.eval₂ (eval_int_mv_polynomial u) b = 0 → BoundedAlgebraicInteger T (ν ^ definable_coordinate_bounds Y * (a - b)) (definable_coordinate_bounds (definable_coordinate_bounds Y) + 1) ∧ ∀ g : L ≃ₐ[matrix_submodule T] L, g (ν ^ definable_coordinate_bounds Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, tez_100, twm_100⟩ := mem_of_iterate_smul_relation (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := mem_of_iterate_smul_relation (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, twm_100 g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_loc_2383.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (eval_int_mv_polynomial u) a = 0 → BoundedAlgebraicInteger T (ν ^ definable_coordinate_bounds Y * a) (definable_coordinate_bounds (definable_coordinate_bounds Y)) := fun a => bounded_algebraic_integer_of_scaled_root hT (polynomial_valuation_bound_mono hp (le_coordinate_estimate Y)) h_loc_2383
    (padic_conjugate_estimate hν (le_coordinate_estimate Y)) fun i => by
      simpa using bounded_algebraic_integer_of_scaled_root hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ definable_coordinate_bounds Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ definable_coordinate_bounds Y : L) a b ▸ ((z a e).fg_adjoin_and_is_transcendence_basis (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (tez_100.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end finite_scale_index.H.ValuedFieldIntegration
