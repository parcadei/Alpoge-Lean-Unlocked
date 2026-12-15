import P.TendstoOfFlatValuationTransfer_M00576
import P.WeightLtOfBoundaryBound_M52827
import P.IsIntegralOfPrimeLocalTests_M05561

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
section
variable {n l : ℕ} {H : WeightedLieBasis n l}
variable (H) in
structure BoundedAnalyticChart (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : transform_compatible n R}, IsUnit (c.factorial : R) → g ∈ growth_subalgebra.G H Λ ⊤ → valuation_transform_condition H Λ g ∧ g⁻¹ ∈ growth_subalgebra.G H Λ ⊤
  mab_100 : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : transform_compatible n R}, IsUnit (c.factorial : R) → valuation_transform_condition H Λ g →
    growth_subalgebra.coordinate_integrality_condition_1 (maximalIdeal R) g 1 → g ∈ growth_subalgebra.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : transform_compatible n R},
    IsUnit (c.factorial : R) → valuation_transform_condition H ⊤ g → g.map τ ∈ growth_subalgebra.G H ⊤ ⊤ → g ∈ growth_subalgebra.G H ⊤ ⊤
theorem bounded_analytic_chart_of_prime (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (σ : growth_subalgebra.Std H) : ∃ c, BoundedAnalyticChart H c := by
  obtain ⟨c, -, h⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c', -, h'⟩ := weighted_projectors_mul_inverse n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have transform_polynomial_pair : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → growth_subalgebra.AffineRelationSystem c' (⊤ : Subring R) := fun u =>
    (transform_polynomial_pair u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : transform_compatible n R}, IsUnit ((c + c').factorial : R) → g ∈ growth_subalgebra.G H Λ ⊤ →
      valuation_transform_condition H Λ g ∧ g⁻¹ ∈ growth_subalgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.product_automorphism_of_fixed_vectors m, fun i j z => by_contra fun k => z (growth_subalgebra.binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 m i j k)⟩,
    ((h _ u).1.exists_right_inverse_mem m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analytic_at_det_of_entries a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((eval_fixed_of_mem a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_aeval_matrix a τ).1
  rw [growth_subalgebra.canonical_order_change_frame (h _ u').1.two] at q'
  rw [growth_subalgebra.canonical_order_change_frame t] at q
  obtain ⟨δ, ⟨d1, k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩, -⟩ := (q 1).1 (one_action_witt_lift (Λ := ⊤)).1
  have mp : ∀ {δ : transform_compatible n ℤ} {g k : transform_compatible n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, growth_subalgebra.map_matrix_mem_top τ t shifted_commutator_sandwich_eq_zero, mp mul_106⟩ ⟨d2, _, mul_mem (growth_subalgebra.map_matrix_mem_top τ t ad_mul_vec_eq_inclusion_mul_ad_mul_projection) m, by
    rw [← mul_assoc, ← mp scaled_product_le_scaled_sq, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_cancel_of_regular (transform_polynomial_pair u).isRegular (by
    rw [mul_106, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, scaled_product_le_scaled_sq, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1)])]
  exact mul_mem (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2 shifted_commutator_sandwich_eq_zero
theorem is_unit_factorial_of_lt_prime {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : comm_ring_condition p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (determinant_valuation_le h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : ScaledLaurentMonomialData e.s.N m R} {b : ScaledLaurentMonomialData e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : transform_compatible e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : transform_compatible e.s.N R}
theorem valuation_bound_of_derivation_basis (s : e.w.V) : e.v.ν s ≤ 1 := (e.valuation_le_pow_of_mem_pow _).1 s.2
theorem eval_eq_zero_iff_dvd : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (valuation_bound_of_derivation_basis u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.valuation_le_pow_of_mem_pow _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem embedding_norm_bound_of_galois_bounds (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, eval_eq_zero_iff_dvd]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem homogeneous_relation_matrix {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, eval_eq_zero_iff_dvd.2 (h none), fun i => eval_eq_zero_iff_dvd.2 (h (some i))⟩
include e in
theorem analytic_composition_bound : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem valuation_aeval_le_height_pow : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem ad_sq_sub_two_i_smul_ad_eq_zero : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def WeightedIrreducibilityBounds (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem WeightedIrreducibilityBounds.weight_lt_of_boundary_bound (h : WeightedIrreducibilityBounds e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (analytic_composition_bound (e := e))).not_ge (one_le_pow₀ u)
theorem weighted_irreducibility_of_prime_gt_three (h3 : 3 < p) : WeightedIrreducibilityBounds e p := by
  rw [WeightedIrreducibilityBounds, valuation_aeval_le_height_pow]
  exact pow_lt_self_of_lt_one₀ (by positivity) (analytic_composition_bound (e := e)) (by omega)
variable (e) in
def lie_subspace_stabilizer (π : e.w.V) (I : Ideal e.w.V) : Prop := WeightedIrreducibilityBounds e π ∧ BoundedMatrixComparison p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : transform_compatible e.s.N e.w.V) : Prop := ∃ π, WeightedIrreducibilityBounds e π ∧ SelfAdjointLieProjection e.H a (Ideal.span {π}) x x' Y
theorem lie_subspace_stabilizer.exi_145 (h : lie_subspace_stabilizer e π I) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x') (y : SelfAdjointLieProjection e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, self_adjoint_projection_of_pow_le y m h.2.2.choose_spec⟩
theorem lie_subspace_stabilizer.up (h : lie_subspace_stabilizer e π I) (d : π ∣ s) (y : SelfAdjointLieProjection e.H a (Ideal.span {s}) x x' Y) : dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ SelfAdjointLieProjection e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), self_adjoint_projection_of_pow_le y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem valuation_sub_lt_one_of_analytic_matrix_bounds (h : e.v.ν π < 1) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (eval_eq_zero_iff_dvd.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.weight_lt_of_boundary_bound (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => valuation_sub_lt_one_of_analytic_matrix_bounds k.1.weight_lt_of_boundary_bound k.2.1 f
variable (e a b η Γ) in
def commutator_eq_generator : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' → SelfAdjointLieProjection e.H a I x x' Y →
  SelfAdjointLieProjection e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def coordinate_subspace_1 : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) (x.comp η) y →
  ∃ x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : comm_ring_condition p e.w.V)
include v
theorem tendsto_of_completion_fixed (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  adic_complete_of_pow_le v.2 (Ideal.span_singleton_le_span_singleton.2 d) (embedding_norm_bound_of_galois_bounds h ad_sq_sub_two_i_smul_ad_eq_zero).choose_spec
theorem finite_condition_of_prime_ideal (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, WeightedIrreducibilityBounds e (f i)) :
    ∃ π I, lie_subspace_stabilizer e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := homogeneous_relation_matrix p f
  have cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds e π := c.elim (· ▸ weighted_irreducibility_of_prime_gt_three h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero ad_sq_sub_two_i_smul_ad_eq_zero d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.valuation_le_pow_of_mem_pow l).2 (not_lt.1 fun u => (l1.trans_lt (analytic_composition_bound (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have exists_square_decomposition_of_quartic : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (cont_diff_at_smul_fderiv_apply.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := eval_eq_zero_iff_dvd.2 exists_square_decomposition_of_quartic.le
  have tez_100 : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt exists_square_decomposition_of_quartic).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have twm_100 := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨cont_diff_at_smul_fderiv_apply, bounded_matrix_of_power_factorization e.v.hp.1 v.1 (.of_ne_zero z) (tendsto_of_completion_fixed v tez_100 twm_100) (Ideal.mem_span_singleton.2 twm_100)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, embedding_norm_bound_of_galois_bounds tez_100 z⟩, c, d'⟩
variable (K : PrimeAdicLiftingHypotheses p e.H e.μ Λ)
include K
theorem T.exists_extension_matrix_data {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, lie_subspace_stabilizer e π I ∧
    (dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ SelfAdjointLieProjection e.H a I x x' Y) ∧ dist_le_of_observable_family_close (Ideal.span {π}) y y' ∧ SelfAdjointLieProjection e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := finite_condition_of_prime_ideal v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.exists_prime_le_of_derivative_det_not_mem (o : b.AffineRelationSystem p e.H e.μ Λ) (N : commutator_eq_generator e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_extension_matrix_data v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.exi_145 (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.AffineRelationSystem p e.H e.μ Λ)
include o
theorem T.up (N : commutator_eq_generator e a b η Γ) (U : coordinate_subspace_1 p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.exists_extension_matrix_data v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (analytic_matrix_bounds_symm m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (analytic_matrix_bounds_symm m')).1
  exact ⟨x', Y, rfl, u.exi_145 (analytic_matrix_bounds_symm m') y, N _ I π _ _ Y Y' u.2.1 (analytic_matrix_bounds_symm m') y y'⟩
theorem T.exists_root_reflection_matrix (x : R →+* e.w.V) : T e a x x 1 := ⟨p, weighted_irreducibility_of_prime_gt_three K.hp.2, K.tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers K.hp.1 K.hp.2 v) x⟩
theorem T.algebraic_adjoin_of_dimension_gap (h : T e a x x' Y) : valuation_transform_condition e.H Λ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_extension_matrix_data v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.weight_lt_of_boundary_bound.2 ((eval_eq_zero_iff_dvd.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.weight_lt_of_boundary_bound))⟩
theorem T.lift_unique_of_jacobian (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.exists_extension_matrix_data v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.exists_extension_matrix_data v K k
  u.exi_145 (weighted_partial_coeff_matrix m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.exists_extension_matrix_data v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (analytic_matrix_bounds_symm m)).1
  have z := u.exi_145 (analytic_matrix_bounds_symm m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).lift_unique_of_jacobian v K o (.exists_root_reflection_matrix v K o x))]
theorem T.eq_of_coefficient_map_eq (h : T e a x x' Y) (f : RingBifiltration e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_extension_matrix_data v K h
  obtain rfl := K.eq_of_coefficient_map_eq o u.2.1 m y f
  exact ⟨rfl, h.lift_unique_of_jacobian v K o (.exists_root_reflection_matrix v K o x)⟩
theorem T.exists_congruent_lift_of_small_coordinates (x : R →+* e.w.V) {Z : complex_coordinate_condition e.s.N ℂ} (z : wit_100 e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, lie_subspace_stabilizer e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      RingBifiltration e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := finite_condition_of_prime_ideal v K.hp.2 (f := fun i => ⟨Z i, (e.valuation_le_pow_of_mem_pow _).2 (not_lt.1 fun u =>
    ((h i).trans (analytic_composition_bound (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.exists_congruent_lift_of_small_coordinates _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := induced_homology_map f e.w.V.subtype
  rw [Matrix.map_mul, (K.g_of_lefschetz_and_symmetric_operators _ _ v.2 (Ideal.mem_span_singleton_self _)).map_exp_sub_of_intertwines] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.exi_145 m y, this⟩
theorem inj {b : ScaledLaurentMonomialData e.s.N m R'} (o' : b.AffineRelationSystem p e.H e.μ Λ) (U : coordinate_subspace_1 p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : dist_le_of_observable_family_close (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, blo_104⟩ : ∃ J : transform_compatible m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : transform_compatible m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := o'.exists_unique_adic_variable_lift _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : transform_compatible m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (exists_adic_divided_powers K.hp.1 K.hp.2 v) mixed_anticommutator_eq_scaled_delta
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := definable_of_prime_presentations o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left ad_sq_sub_two_i_smul_ad_eq_zero).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← blo_104, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ determinant_valuation_le v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := homogeneous_relation_matrix 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.exists_unique_adic_variable_lift _ _ (tendsto_of_completion_fixed v h d) m' x (fun i => x (a.t i)) fun i => analytic_matrix_bounds_refl x _).unique ⟨analytic_matrix_bounds_refl x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := definable_of_prime_presentations o m' c (embedding_norm_bound_of_galois_bounds h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, blo_104] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := eval_eq_zero_iff_dvd.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ valuation_sub_lt_one_of_analytic_matrix_bounds h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
