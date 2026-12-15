import P.MatrixBoundsOfEntrywiseApprox_M93594
import P.IntegralMatrixHypotheses_M67818
import P.ExistsRightInverseMinorBound_M98117
import P.FormalPointLift_M42851
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K Filter
open finite_scale_index.RankedValueSpace.A hiding finsupp_weight_bound
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {n p d : ℕ} {α : transform_compatible D.n ℚ}

theorem factorial_mem_prime_of_log_norm_bound {A B : transform_compatible n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem valuation_matrix_approximation {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : transform_compatible n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : transform_compatible n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (transform_compatible n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem exists_weighted_pullback_of_prime_power (h : WeightedPullbackData D D d α) (m : ℕ) : WeightedPullbackData D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using orbit_approximation_even_scale
  | succ m ih => rw [pow_succ, pow_succ]; exact weighted_pullback_comp ih h
theorem zero_free_polydisc_zero_iff {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {y} : ZeroFreePolydisc s E 0 y ↔ y ∈ D.X ∧ integral_matrix_polynomial_bound.Frame s.s y E := by
  rw [ZeroFreePolydisc, neg_zero, show ex s.H (0 : complex_coordinate_condition s.s.N ℂ) = 1 by simp [ex, L.ad_zero_2], Matrix.one_mul]
section
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e} {b : transform_compatible e.s.N e.K} {γ : transform_compatible D.n (EventuallyRingHom p)}
theorem etale_solution_mul_left {c x k} (u : EtaleSolution P c x k) (g : transform_compatible e.s.N ℂ) : EtaleSolution (⟨P.y, P.a, g * P.E⟩ : WittCoordinateLift e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := exists_data_of_etale_solution u
  etale_solution_of_power_series u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem lie_representation_of_analytic_parametrization (E : AdicFiberLiftingHypotheses e) (h : AnalyticParametrization P b γ) : AffineLieMorphism P 1 ∧ LieRepresentationData 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, derivation_coordinate_eq_sum, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (map_aeval_matrix (E.algebraic_adjoin_of_dimension_gap (.id _) derivation_coordinate_eq_sum).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, one_mem_matrix_set, 1, one_mem_matrix_set, by rw [one_mul, ← a]; exact polynomial_eq_self⟩
end
variable (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.valuation_reduction_principle)

include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red in
theorem number_field_condition_of_modular_bounds (exists_theta_wronskian_bound : exists_ad_polynomial_with_fixed_space_eq_ker) (split_frame_polynomial_bound : differential_integrality_property) (rat : theta_valuation_condition) (pos : signed_level_modular_matrix_condition) : ad_kernel_equiv_under_matrix_action := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c, cp, h2⟩ := split_frame_polynomial_bound D C g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := rat D C g s
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (lie_representation_of_analytic_parametrization E bs).1).1 _ _ _ _ (lie_representation_of_analytic_parametrization E bs).2
  rw [inv_one, Matrix.one_mul, zero_free_polydisc_zero_iff] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := exists_theta_wronskian_bound D p prod_vars_is_homogeneous P.y f.1 t hd
  have gi := padic_map_pow (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (skew_adjoint_mem_fiber hk)).2
  replace hk := exists_weighted_pullback_of_prime_power hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := factorial_mem_prime_of_log_norm_bound (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := factorial_mem_prime_of_log_norm_bound (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : trdeg_of_independent_coordinate_polynomials θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = _ from
      (L.ad_rat_cast_2 _).symm, L.ad_mul_vec_eq_neg_swap, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.map_matrix_ad _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) e.hH.1.scaled_mul_mem_filtration f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have mul_vec_eq_zero_of_det_ne_zero : S * P.E * intermediate_field_of_polynomial_hypotheses θ = intermediate_field_of_polynomial_hypotheses θ * (S * P.E) := valuation_matrix_approximation (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (intermediate_field_of_polynomial_hypotheses θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * intermediate_field_of_polynomial_hypotheses θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show intermediate_field_of_polynomial_hypotheses θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : intermediate_field_of_polynomial_hypotheses θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_vec_eq_zero_of_det_ne_zero, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : RankedValueSpace.Eq (⟨P.y, P.a, P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E⟩ : WittCoordinateLift e) (P.exists_congruent_factor (skew_adjoint_of_hermitian_contraction p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_vec_eq_zero_of_det_ne_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := exists_data_of_etale_solution u
    residue_map_eq_of_prime (matrix_reduction_of_height_bounds (Q := ⟨P.y, P.a, P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E⟩) (matrix_relation_of_eq w) (matrix_relation_of_eq w :) k (local_pair_relation.exists_root_reflection_matrix (integral_condition_of_series_eval o))) q)
  have z := E.etale_multiplicity_eq_mul st.2.2 (etale_solution_reindex_iff (etale_solution_mul_left u _) q) (MonotoneOrbitBounds.etale_solution_mul u j') (.exists_root_reflection_matrix E.v (E.K ⊤) (projective_chart_valuation_estimate u.1) _)
  rw [map_one, mul_one] at z
  have cm : arithmetic_analytic_parametrization_base_change e j * arithmetic_analytic_parametrization_base_change e j' = arithmetic_analytic_parametrization_base_change e j' * arithmetic_analytic_parametrization_base_change e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (valuation_matrix_approximation (exists_ring_realization_of_stabilizer p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (eventual_transform_mem_fiber pp.1.1)).1.2 (isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))
      rwa [fx, show ad D.L (EventuallyRingHom p) (isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = _ from (B.map_matrix_ad (exists_ring_realization_of_stabilizer p) _).symm] at this))]
  rw [key, key, (hu.map (arithmetic_analytic_parametrization_base_change e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.algebraic_adjoin_of_dimension_gap e.W.subtype pp.1.2.1).1.1.1.map (arithmetic_analytic_parametrization_base_change e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.analytic_continuation_hypothesis_1) {s K N} (g : integral_matrix_polynomial_bound.IntegerRingDomain C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.power_series_evaluation_condition x y E → C.GeneratedFunctionAlgebra k y →
      C.arithmetic_point_condition k y η → ∃ k' : H.Equ_100, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ tangent_size (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.exists_unique_adic_variable_lift.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have adjoin_image_eq_top_of_base_change : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, adjoin_image_eq_top_of_base_change⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, adjoin_image_eq_top_of_base_change⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have exists_local_modular_solution : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := PolynomialSpecialization_13.factorial_mem_prime_of_log_norm_bound (eval₂Hom g.o (Sum.elim g.f r)) (adjoin_image_eq_top_of_base_change (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) exists_local_modular_solution).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := g.eta
    refine (fin _ mem_subfield_of_algebraic_sequence x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, adjoin_image_eq_top_of_base_change, fun x y E k η o i ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) eta_pos
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := iterate_two_pow_le_ack none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ le_one_sub_inv_mul (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (iterate_two_pow_le_ack (some j)).1, s', le_one_sub_inv_mul, b.2,
    (iterate_two_pow_le_ack (some j)).2⟩⟩

end finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
