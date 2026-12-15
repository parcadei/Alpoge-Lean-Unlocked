import P.BoundedWeightedFamilyEstimate_M06019
import P.NormKroneckerEqMul_M86032
import P.ExistsAlgClosedValuationExtension_M54638

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A IsHypersurfacePresentation MvPolynomial
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N d k : ℕ} {a a' : OrthogonalParitySystem e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (transform_compatible D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : transform_compatible e.s.N B}
  {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e} {κ : transform_compatible D.n (EventuallyRingHom p)}
theorem ad_sq_sub_two_i_smul_ad_eq_zero {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)
theorem height_constant_parameter_rank_nonneg (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using h))
theorem abs_val_eq_one_of_valuation_eq_one {ξ} {Γ : transform_compatible e.s.N ℂ} (o : a'.power_series_evaluation_condition ξ y E') (h : WeightedPullbackData D D d α) (u : (p : ℂ) ^ k • (E' * intermediate_field_of_polynomial_hypotheses α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : complex_coordinate_condition e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : transform_compatible e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * intermediate_field_of_polynomial_hypotheses α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : transform_compatible e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : transform_compatible e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, pullback_factor_mul_inv h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (ad_sq_sub_two_i_smul_ad_eq_zero (K := ℂ) (p := p) k) (congrFun (mul_right_cancel_of_evaluation o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def AffineLieMorphism (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : transform_compatible e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.power_series_evaluation_condition x y E ∧ a'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' ∧ (p : ℂ) ^ k • (E' * intermediate_field_of_polynomial_hypotheses α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : transform_compatible e.s.N P} (T : FiniteComparisonData a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem exists_simultaneous_specialization [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, AffineLieMorphism k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, cartier_operator_of_perfect_field, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, cartier_operator_of_perfect_field, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // AffineLieMorphism k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.homogeneous_system_of_integral_extension x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, int_109⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using int_109 Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => int_109 _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem affine_lie_morphism_of_vanishing (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, AffineLieMorphism k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    AffineLieMorphism k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := exists_simultaneous_specialization T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => exists_monic_of_mem_valuation_subrings _ (integral_of_prime_tests T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.homogeneous_system_of_integral_extension _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def eval_correspondence (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : transform_compatible e.s.N P) : RankedValueSpace.Bou_100 e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def correspondence_matrix : transform_compatible e.s.N (RankedValueSpace.Bou_100 e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : transform_compatible e.s.N P)
theorem eval_correspondence_comp_const : (eval_correspondence j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem eval_correspondence_left_variable (r) : eval_correspondence j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem eval_correspondence_right (r) : eval_correspondence j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem map_correspondence_matrix : (correspondence_matrix a a').map (eval_correspondence j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem exists_map_of_cone_preserving {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem supported_monomial_degree_bound {n : ℕ} (f : P →+* B) : (1 : transform_compatible n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem exists_scaled_common_factor {Γ : transform_compatible e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (ad_sq_sub_two_i_smul_ad_eq_zero N)], by
    rw [smul_smul, mul_div_cancel₀ _ (ad_sq_sub_two_i_smul_ad_eq_zero N)]⟩
theorem exists_multiple_of_eigenvalue_mem {α₀ o} (l : 0 < L) (h : matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α₀) κ) : α ∈ PolynomialListBounds e.w D L N o α₀ ↔ WeightedPullbackData D D (p ^ N) α ∧ matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) κ ∧ (o → permutation_support_condition e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => conjugate_period_lattice_trans (matrix_congruent_of_equiv prod_vars_is_homogeneous u) h, fun u => eqv_of_affine_relation l (conjugate_period_lattice_trans u (is_symm_congr h))⟩)
variable {a a' : OrthogonalParitySystem e (3 * M)} (scaled_observable_family : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include scaled_observable_family m m'
theorem exists_quartic_duplication_matrix (o : Prop) [CommRing K] [Nontrivial K] (χ : RankedValueSpace.Bou_100 e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → permutation_support_condition e.w D α) →
    IndicatorDecomposition e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, FiniteComparisonData a a' (PolynomialListBounds e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, AffineLieMorphism k (PolynomialListBounds e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : RankedValueSpace.Bou_100 e a a') ^ (2 * N) • 1) ((p : RankedValueSpace.Bou_100 e a a') ^ k • correspondence_matrix a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.integral_matrix_bound_data.tg M scaled_observable_family a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_scaled_common_factor (k := k) t
  refine u (eval_correspondence e.ι x x' Γ) ⟨eval_correspondence_comp_const .., α, (exists_multiple_of_eigenvalue_mem (height_constant_parameter_rank_nonneg scaled_observable_family) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (eval_correspondence_left_variable ..).symm,
    funext fun r => (eval_correspondence_right ..).symm, o, o', c1, ?_⟩
  rw [exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, supported_monomial_degree_bound, supported_monomial_degree_bound, map_correspondence_matrix, Matrix.mul_smul, Matrix.mul_one, c2]
theorem vanishing_of_monomial_relations (o : Prop) {ξ coordinate_values Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → permutation_support_condition e.w D α) → IndicatorDecomposition e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ coordinate_values Γ f = 0) : ∃ α y, (o → permutation_support_condition e.w D α) ∧ IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := exists_quartic_duplication_matrix scaled_observable_family m m' o (eval_correspondence e.ι ξ coordinate_values Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := affine_lie_morphism_of_vanishing T _ (eval_correspondence_comp_const ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (eval_correspondence_left_variable ..)
  obtain rfl : x' = coordinate_values := RingHom.ext fun r => (congrFun h2 r).trans (eval_correspondence_right ..)
  obtain ⟨t1, t2, v⟩ := (exists_multiple_of_eigenvalue_mem (height_constant_parameter_rank_nonneg scaled_observable_family) g).1 u
  rw [exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, supported_monomial_degree_bound, supported_monomial_degree_bound, map_correspondence_matrix, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (ad_sq_sub_two_i_smul_ad_eq_zero (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem hypersurface_bound_of_jacobian (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : matrix_point_compatibility e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), integral_matrix_polynomial_bound.SmoothCoordinateFrame a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := exists_quartic_duplication_matrix scaled_observable_family m m' False (eval_correspondence j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := exists_simultaneous_specialization T (i.comp (eval_correspondence j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (eval_correspondence_left_variable ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (eval_correspondence_right ..))
  rw [exists_map_of_cone_preserving, exists_map_of_cone_preserving, supported_monomial_degree_bound, RingHom.coe_comp, ← Matrix.map_map, map_correspondence_matrix, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => descend_subring_membership i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    descend_subring_membership i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (prod_vars_is_homogeneous.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := exists_alg_closed_valuation_extension i O
  obtain ⟨S, s, t⟩ := T.norm_sq_mul_pow_le_sum_of_squares l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit scaled_observable_family m m' in
theorem nonvanishing_on_closed_ball_of_frequently : valuation_polynomial_hypothesis_1 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ scaled_observable_family _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := vanishing_of_monomial_relations scaled_observable_family m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := vanishing_of_monomial_relations scaled_observable_family m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    hypersurface_bound_of_jacobian scaled_observable_family m m'⟩⟩

end finite_scale_index.period_coordinate_list.block_matrix_data
