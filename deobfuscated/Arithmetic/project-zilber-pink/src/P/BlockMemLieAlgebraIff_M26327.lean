import P.TendstoOfFlatValuationTransfer_M00576
import P.DifferentialGeneratingSystem_M30939
import P.CubicSplittingBound_M23170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix BoundedLieFiltration MonotoneOrbitBounds MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' p N : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : ScaledLaurentMonomialData n m R} {a' : ScaledLaurentMonomialData n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : transform_compatible n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem kernel_quotient_map (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ growth_subalgebra.G H Λ S) :
    g.map τ ∈ growth_subalgebra.G H Λ' S' :=
  (sup_le (growth_subalgebra.cubic_splitting_bound fun ν u a b => Submonoid.mem_comap.2 ((growth_subalgebra.map_end_pow_apply τ ν u).symm ▸ growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν (hA _ a) (hA _ b))))
    (growth_subalgebra.root_submonoid_le fun i a b x c => Submonoid.mem_comap.2 ((growth_subalgebra.map_matrix_generator τ h2 i x).symm ▸ growth_subalgebra.root_element_mem_1 a (le b) (hA _ c))) :
    growth_subalgebra.T H S ⊔ growth_subalgebra.U H S Λ ≤ (growth_subalgebra.G H Λ' S').comap (τ.mapMatrix : transform_compatible n A →+* transform_compatible n B)) h
theorem germ_bound_of_growth_group (h : g ∈ growth_subalgebra.G H Λ S) : GermExpressionBound H Λ g := by
  have one : GermExpressionBound H Λ (1 : transform_compatible n A) := diagonal_germ_bound Λ.zero_mem _
  let M : Submonoid (transform_compatible n A) := ⟨⟨{g | GermExpressionBound H Λ g}, fun a b => GermExpressionBound.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (growth_subalgebra.cubic_splitting_bound fun ν u _ _ => diagonal_germ_bound Λ.zero_mem _) (growth_subalgebra.root_submonoid_le fun i _ b x _ => ?_) : _ ≤ M) h
  have s : GermExpressionBound H Λ (ad H.L A (Pi.single i 1)) := valuation_tuple_equivalent.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (GermExpressionBound.smul (M.pow_mem s 2) _)
theorem adjoin_eq_top_of_cover (h : valuation_transform_condition H Λ g) : valuation_transform_condition H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem continuity_implies_filtration (h : differential_family_bound p H μ Λ G) : differential_family_bound p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, adjoin_eq_top_of_cover a, b⟩
theorem padic_subfield_top (h : bounded_lattice_pairs_of_mem p H Λ N Γ) : bounded_lattice_pairs_of_mem p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem auxiliary_quartic_bounds (h : valuation_transform_condition H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (analytic_at_det_of_entries h)
theorem exists_bounded_projective_scaling (h : valuation_transform_condition H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (analytic_at_det_of_entries h)
theorem local_number_field_estimate (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : transform_compatible n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem map_of_intertwining (h : com_120 φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : com_120 ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [com_120, local_number_field_estimate τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem eventually_comap_eq (h : differential_family_bound p H μ Λ G) (τ : A →+* B) : differential_family_bound p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, map_aeval_matrix a τ, by rw [b, Matrix.map_mul, map_canonical_polynomial]⟩
theorem matrix_map_smul (τ : A →+* B) (c : A) (g : transform_compatible n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem supported_monomial_degree_bound (τ : A →+* B) : (1 : transform_compatible n A).map τ = 1 := map_one τ.mapMatrix
theorem padic_subfield_map (h : bounded_lattice_pairs_of_mem p H Λ N Γ) (τ : A →+* B) : bounded_lattice_pairs_of_mem p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using matrix_relation_change_basis τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, matrix_map_smul, supported_monomial_degree_bound, map_pow, map_natCast]⟩,
    GermExpressionBound.map (H := H) (S := Λ) h.2.2 τ⟩
theorem is_regular_det_of_prime_regular (r : IsRegular (p : A)) (h : bounded_lattice_pairs_of_mem p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem controlled_fiber_map_base_change (h : ControlledFiberMap p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : ControlledFiberMap p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact self_adjoint_lie_projection_map τ t (map_span_nat_cast_le τ), Matrix.map_mul⟩
theorem invariant_siegel_family_map (h : Inv_100 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : Inv_100 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨map_aeval_matrix a τ, induced_homology_map b τ, _, controlled_fiber_map_base_change c τ e, map_of_intertwining d τ e⟩
theorem pow_comp_eq_comp_pow {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem coordinate_bounds_map {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (coordinate_bounds_double_dim φ G Γ N).map τ = coordinate_bounds_double_dim ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (twisted_matrix_product φ G N).map τ = twisted_matrix_product ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact supported_monomial_degree_bound τ
    | succ N ih => rw [twisted_matrix_product, twisted_matrix_product, Matrix.map_mul, ← ih, local_number_field_estimate τ e]
  rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, Matrix.map_mul, this, local_number_field_estimate τ (pow_comp_eq_comp_pow e N)]
theorem map_derivation_det {J : Ideal B} (τ : A →+* B) (h : dist_le_of_observable_family_close (Ideal.span {π}) x x') (e : τ π ∈ J) : dist_le_of_observable_family_close J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem block_mem_lie_algebra_iff (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (hp : p.Prime) {ψ : BasePointFreeForms m A →+* BasePointFreeForms m A} (w : is_frobenius_lift p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((zero_free_polydisc_iff_ring_bifiltration p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem exists_uniform_bound_of_small_sq_integral (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (hp : p.Prime) {ψ : BasePointFreeForms m A →+* BasePointFreeForms m A} (w : is_frobenius_lift p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (zero_free_polydisc_iff_ring_bifiltration p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem mab_100 (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (hp : p.Prime) (P : comm_ring_condition p A) (l : Lift p φ) {J : Ideal B} {u v : BasePointFreeForms m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (wed_100 : ∀ i, v (X i) ∈ J) : dist_le_of_observable_family_close J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((zero_free_polydisc_iff_ring_bifiltration p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (wed_100 i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (affine_lie_morphism_of_torsion_fixed : Lift p σ) (s : Function.Surjective σ)
include affine_lie_morphism_of_torsion_fixed s
theorem eq_zero_of_orthogonal_brackets (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (affine_lie_morphism_of_torsion_fixed u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem exists_binomial_sum_coefficients (P : comm_ring_condition p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := eq_zero_of_forall_pow_dvd P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := eq_zero_of_orthogonal_brackets affine_lie_morphism_of_torsion_fixed s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem neg_iterated_integral_identity (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : dist_le_of_observable_family_close (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := eq_zero_of_orthogonal_brackets affine_lie_morphism_of_torsion_fixed s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : PrimeAdicLiftingHypotheses p H μ Λ) (o : a.AffineRelationSystem p H μ Λ)
include K o
theorem lift_unique_of_jacobian (d : BoundedMatrixComparison p I π) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x') (m' : dist_le_of_observable_family_close (Ideal.span {π}) x x'') (t : SelfAdjointLieProjection H a I x x' Y)
    (t' : SelfAdjointLieProjection H a I x x'' Y') (f : RingBifiltration H μ (Y * Γ)) (f' : RingBifiltration H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := weighted_partial_coeff_matrix (analytic_matrix_bounds_symm m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.eq_of_coefficient_map_eq o d m₃ z (ring_bifiltration_of_mul_right f (det_mul Y Γ ▸ (analytic_at_det_of_entries (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem exists_filtered_projection (d : BoundedMatrixComparison p I π) (x : R →+* A) {Z} (u : valuation_transform_condition H Λ k) (f : RingBifiltration H μ k) (z : wit_100 H μ Λ Z) (h : RingBifiltration H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * k⁻¹ * Γ) := by
  have E := K.g_of_lefschetz_and_symmetric_operators A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, wit_100 H μ Λ Z → valuation_transform_condition H Λ (ex H (π • Z)) := fun z => E.extension_condition_of_polynomial_subspace fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.exists_congruent_lift_of_small_coordinates _ _ a o A I π x d
  obtain ⟨Z₁, ⟨map_zeta_ratio_inv_action, f1⟩, -⟩ := g2 _ (siegel_arithmetic_action_mul (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.map_exp_sub_of_intertwines, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : complex_coordinate_condition n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.ad_zero_2], Matrix.one_mul]
    exact induced_homology_map f _ : RingBifiltration H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ map_zeta_ratio_inv_action
  refine ⟨x', Y, m, t, ?_⟩
  have := exists_leibniz_correction (exists_leibniz_correction f2 (exists_nonzero_product_inv_mem f1 (analytic_at_det_of_entries (siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (lo z) u) (lo map_zeta_ratio_inv_action))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, auxiliary_quartic_bounds (lo map_zeta_ratio_inv_action), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), exists_bounded_projective_scaling (lo z), Matrix.mul_one] at this
variable (K' : PrimeAdicLiftingHypotheses p H μ Λ') (o' : a'.AffineRelationSystem p H μ Λ') {η : R' →+* R} {k₀ : transform_compatible n R} (u : valuation_transform_condition H Λ' k₀)
  (fl : ∀ i, differential_transform_compatible H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : BoundedMatrixComparison p I π) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x') (t : SelfAdjointLieProjection H a I x x' Y) :
    SelfAdjointLieProjection H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← map_weighted_eval_sum_iff (analytic_at_det_of_entries u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, exists_bounded_projective_scaling u,
    supported_monomial_degree_bound, Matrix.mul_one]
theorem invariant_siegel_family_comp {G₀} (f : RingBifiltration H μ k₀) (b : ControlledFiberMap p H a' a.φ η G₀) (c : com_120 a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : comm_ring_condition p A) (l : Lift p φ)
    (h : Inv_100 p H μ Λ a φ G x k) : Inv_100 p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := exists_adic_divided_powers K.hp.1 K.hp.2 P
  have s₀ := self_adjoint_lie_projection_map x t₀ (map_span_nat_cast_le x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨siegel_arithmetic_action_mul ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (map_aeval_matrix u x), exists_leibniz_correction h2 (induced_homology_map f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [com_120, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix u _)), e]

end finite_scale_index.RankedValueSpace.Y
