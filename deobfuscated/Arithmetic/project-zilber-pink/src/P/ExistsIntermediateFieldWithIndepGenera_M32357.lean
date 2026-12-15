import P.PadicComplexRealization_M34963
import P.SkewPairingOfTendsto_M48371
import P.ExistsResidueMatrixWitness_M17061
import P.ExistsAdjoinCoeffsOfValuationCover_M70542
import P.IntermediateFieldOfPolynomialHypothese_M50717
import P.IntegerMatrixCertificateSpec_M43568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration MatrixModules
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open growth_subalgebra.binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
open LT.A (InvariantTensorStabilizer)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem prime_mem_maximal_of_adic_complete (w : automorphic_norm_condition_1) (e : Loc p) : differential_lie_comparison_reindex p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem exi_107 (w : automorphic_norm_condition_1) (e : Loc p) : AdicLocalMap p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (prime_mem_maximal_of_adic_complete w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuation_le_pow_of_mem_pow _).1 y.2)).ne this
theorem algebraic_of_automorphic_norm (w : automorphic_norm_condition_1) : local_lifts_and_unit_condition := ⟨fun _ h => (exists_adic_preimage_of_algebraic h).imp fun _ h p e o => h p _ _ _ (exi_107 w e) o, fun p e o =>
  ⟨fun x k f => exists_int_congruent_of_fixed e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (prime_mem_maximal_of_adic_complete w e ▸ inferInstance : (differential_lie_comparison_reindex p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (exi_107 w e).exists_sqrt_congr_or_neg o, (exi_107 w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem exists_intermediate_field_with_indep_generators (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {g : transform_compatible n ℂ} (h : ∀ σ : InvariantTensorStabilizer, g.map σ = g) : ∃ θ, intermediate_field_of_polynomial_hypotheses θ = g := by
  choose θ t using fun i j => LT.A.fixed_of_rational_approximation a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem parabolic_lie_automorphism_of_map_injective {L : IntegralLieBracket n} {g : transform_compatible n A} (τ : A →+* B) (i : Function.Injective τ) (h : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g.map τ)) : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, map_mul_vec_comp_eq_comp_mul_vec])
theorem prime_condition_of_height_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : prime_matrix_bound_condition := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : transform_compatible D.n ℚ, L.SurjectiveParabolicLieEndomorphism D.L (intermediate_field_of_polynomial_hypotheses θ) → θ * θ' = 1 → intermediate_field_of_polynomial_hypotheses θ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y → D.Hom D θ ∧ trdeg_of_independent_coordinate_polynomials θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = intermediate_field_of_polynomial_hypotheses θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : trdeg_of_independent_coordinate_polynomials θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.complexify_mul_vec_1 _ y).trans ((congrArg (· *ᵥ block_mem_lie_algebra_iff y) q).trans c)) i)
    exact ⟨⟨parabolic_lie_automorphism_of_map_injective (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.mul_vec_mem_of_preserves_relations (g' := θ'.map (Rat.castHom ℝ))
      (parabolic_lie_automorphism_of_map_injective Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := exists_intermediate_field_with_indep_generators a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := exists_intermediate_field_with_indep_generators a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (den_coprime_of_mem_valuation_ring hp v.lt (hV _ _).1).mul_left (den_coprime_of_mem_valuation_ring hp v.lt (hV _ _).2)
  have exi_145 : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have exists_monic_division_degree_bound := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.exi_104 e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨exi_145 _ _ (dvd_of_mul_right_dvd (exists_monic_division_degree_bound i j)), exi_145 _ _ (dvd_of_mul_left_dvd (exists_monic_division_degree_bound i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem conjugate_fixed_of_intertwining {P d : transform_compatible n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, map_weighted_eval_sum_iff u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem theta_level_mem_of_action {τ : A →+* A} {P : transform_compatible n A} {x : complex_coordinate_condition n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (map_mul_vec_comp_eq_comp_mul_vec τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def augmented_inverse_family (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem augmented_inverse_injective (e : Loc p) : Function.Injective (augmented_inverse_family e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem level_presentation_criterion (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (exists_nonarchimedean_approximation : local_lifts_and_unit_condition) : polynomial_coefficient_condition_5 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.exists_generators_and_derivations
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => exists_nonarchimedean_approximation.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := exists_nonarchimedean_approximation.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : transform_compatible D.n e.W, P.map (augmented_inverse_family e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (augmented_inverse_injective _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (map_weighted_eval_sum_iff v (augmented_inverse_family e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.valuation_ring_endomorphism = P := Matrix.ext fun i j => augmented_inverse_injective _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k blo_104 hx => ?_⟩
  choose z hz using fun i => (exists_nonarchimedean_approximation.2 p e.toLoc (by omega)).1 _ k (theta_level_mem_of_action f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := exists_intermediate_field_with_indep_generators a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conjugate_fixed_of_intertwining u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact kernel_bracket_entry.2 fun i j h => by simp [blo_104 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (θ *ᵥ fun i => z i)) = intermediate_field_of_polynomial_hypotheses θ *ᵥ fun i => z i from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = augmented_inverse_family e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, map_mul_vec_comp_eq_comp_mul_vec]
    by_cases h : i ∈ J <;> simp [h, augmented_inverse_family]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨theta_level_mem_of_action ((map_weighted_eval_sum_iff v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
