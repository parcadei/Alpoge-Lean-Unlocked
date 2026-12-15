import P.IndependentResidueFamily_M16444
import P.LeExpandedBoundOfLevelLe_M09462
import P.AlgebraicRelationOfCofiniteSpecializat_M87200
import P.FactorialMemPrimeOfLogNormBound_M92172
import P.DefinableCoordinateBounds_M15790
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
open MvPolynomial finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison AckermannBounds_1 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem coordinate_dimension_le (h : Fintype.card σ ≤ R) : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem contains_special_linear_extension (b : ContainsSpecialLinear_1 R) (k : ℕ) : ContainsSpecialLinear_1 (A k R) := b.trans (le_expanded_bound_of_level_le k R)
theorem arithmetic_projector_mono_1 {x : σ → ℂ} {z : τ → ℂ} (h : ArithmeticProjectorData ℂ R x z) (l : R ≤ R') : ArithmeticProjectorData ℂ R' x z := fun j => (h j).imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩
theorem zero_free_polydisc_of_coeff_dependent {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, is_dependent_over_set R (algebraMap K ℂ (P.coeff m))) : ZeroFreePolydisc R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem eval_eq_of_coordinate_change {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv period_point_functional R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → WeightedAutomorphyFactor.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (zero_free_polydisc_rename i p) (zero_free_polydisc_rename i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem exists_finite_place_sum (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, finite_place_sum k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem coordinate_mem_and_tangent_size {k η} {z : τ → ℂ} (h : finite_place_sum k η z) (j : τ) : z j ∈ k ∧ tangent_size η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem exists_local_modular_solution (exists_bounded_analytic_order : K.power_series_valuation_extension_principle) (hg : K.theta_field_condition) (aeval_eq_zero_iff_of_prime_relation : valuation_bound_apply_pair) : bounded_degree_field_witness := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_bounded_analytic_order (κ → ℂ) (κ' → ℂ) R b (coordinate_dimension_le n) (coordinate_dimension_le n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using eval_eq_of_coordinate_change e (zero_free_polydisc_of_coeff_dependent (p f m).1 fun μ => K.P.dependent_map _ ((p f m).2 μ))
        (zero_free_polydisc_const (zero_is_dependent (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := exists_finite_place_sum k f fun i => (h i).1
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hg _ _ _ x z k η (contains_special_linear_extension b 2) (n.trans (le_expanded_bound_of_level_le _ _)) (n'.trans (le_expanded_bound_of_level_le _ _)) hη determinant_product_equations_of_fintype
  have := aeval_eq_zero_iff_of_prime_relation _ _ _ x z X (contains_special_linear_extension b 2) (n.trans (le_expanded_bound_of_level_le _ _)) hX (fun i => (h i).2) determinant_product_equations_of_fintype
  rw [iterate_bound_add] at mul_106 this
  exact ⟨z, k', shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1, mul_106, fun i => ⟨(coordinate_mem_and_tangent_size ad_mul_vec_eq_inclusion_mul_ad_mul_projection i).1, this i⟩, map_zeta_ratio_inv_action⟩

theorem exi_113 {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s K N} (g : integral_matrix_polynomial_bound.IntegerRingDomain C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := g.eta
  refine (auxiliary_matrix_minor.fin _ mem_subfield_of_algebraic_sequence x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def BoundedCentralizerWitness (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem special_linear_family_bound (b : ContainsSpecialLinear_1 R) {S : (τ → ℂ) → Prop} (d : bounded_automorphy_condition R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, PolynomialExpressionBound R (P l)) :
    bounded_automorphy_condition R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ BoundedCentralizerWitness P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (equiv_snd_1 e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := eval_eq_of_coordinate_change e (zero_free_polydisc_variable (K.P.exists_rescaled_parameter_bounds b) (.inl l)) (zero_free_polydisc_rename Sum.inr_injective (zero_free_polydisc_of_coeff_dependent (p l).1 fun μ => exists_int_eq_coordinate ((p l).2 μ) (K.P.exists_rescaled_parameter_bounds b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem projector_data_of_scale_dominance (x : σ → ℂ) {ζ : ℂ} (h : is_dependent_over_set R ζ) : ∃ P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ ((σ → ℂ) × ℂ)) ℂ, ZeroFreePolydisc R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := projective_scaling_pos h
  obtain ⟨p, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  let y : WeightedAutomorphyFactor.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => WeightedAutomorphyFactor.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans projection_eq_of_bracket_eq_zero, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [exists_int_eq_coordinate (p2 _) o, zero_is_dependent o, zero_is_dependent o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.theta_field_condition) (pt : etale_solution_specialization_lift) : product_locus_dimension_bound_1 := fun D C s K N g R fd b r cont_diff_at_smul_fderiv_apply ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨eta_pos, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (contains_special_linear_extension b 4) (by simpa using r.trans (le_expanded_bound_of_level_le 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (valuation_bound_mono_3 (by omega : 1 ≤ 4) R)) ⟨i.2.1, eta_pos, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [projector_data_of_scale_dominance _ (is_dependent_over_set_mono_1 a (le_expanded_bound_of_level_le 4 R)), pt D C s K N g R fd b r cont_diff_at_smul_fderiv_apply n υ z e x (j, ())])
  rw [iterate_bound_add] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  exact ⟨k', shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1, mul_106, coordinate_mem_and_tangent_size ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
end PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
