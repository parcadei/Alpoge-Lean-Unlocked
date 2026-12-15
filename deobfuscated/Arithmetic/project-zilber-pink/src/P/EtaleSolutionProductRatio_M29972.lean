import P.AffineRelationSystem_M60277
import P.EvalProductCoeffRelation_M79513
import P.ExistsConjugatePreservingSubspace_M58029
import P.HomogeneousMemSpanOfDegreeGt_M47058

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.polynomial_ideal_degree_condition
open Matrix MvPolynomial Function Filter Topology
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open is_admissible_matrix.galois_equivariant_correspondence_growth (NumberFieldUltrafilterData complex_vector_height polynomial_intertwine_of_linear)

lemma exists_bounded_conjugate_fields {κ G : Type} [Field G] (η : κ → ℂ) (y : κ → G) (h : ∀ P : MvPolynomial κ ℤ, aeval η P = 0 ↔ aeval y P = 0) :
    ∃ (K : Type) (_ : Field K) (e : κ → K) (j : K →+* ℂ) (ι : K →+* G), (∀ c, j (e c) = η c) ∧ (∀ c, ι (e c) = y c) ∧
      ∀ T : Subfield K, (∀ c, e c ∈ T) → ∀ a, a ∈ T := by
  let f : MvPolynomial κ ℤ →+* ℂ := (aeval η).toRingHom
  have := RingHom.ker_isPrime f
  have ist_101 := RingHom.kerLift_injective f
  have ite_101 := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker f) (f := (aeval y).toRingHom) (fun P => (h P).1) fun P => (h P).2
  refine ⟨FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker f), inferInstance, fun c => algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X c)),
    IsFractionRing.lift ist_101, IsFractionRing.lift ite_101, fun c => (IsFractionRing.lift_algebraMap ist_101 _).trans (aeval_X η c),
    fun c => (IsFractionRing.lift_algebraMap ite_101 _).trans (aeval_X y c), fun T hT a => ?_⟩
  have m : ∀ b, algebraMap (MvPolynomial κ ℤ ⧸ RingHom.ker f) _ b ∈ T := fun b => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction P using MvPolynomial.induction_on with
    | C a => rw [eq_intCast, map_intCast, map_intCast]; exact intCast_mem T a
    | add p q a b => rw [map_add, map_add]; exact add_mem a b
    | mul_X p i a => rw [map_mul, map_mul]; exact mul_mem a (hT i)
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial κ ℤ ⧸ RingHom.ker f) a
  exact T.div_mem (m b) (m c)
def PadicComplexValuation {k : Type} [Field k] (v : AbsoluteValue k ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)
lemma valuation_factorial_aeval_bound {σ : Type} (P : MvPolynomial σ ℚ) : ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (k : Type) [Field k] [CharZero k]
    (v : AbsoluteValue k ℝ) s (y : σ → k), PadicComplexValuation v s → (∀ i, v (y i) ≤ 1) → v (N.factorial * aeval y P) ≤ Real.exp s ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.den] with N hN
    obtain ⟨b, hb⟩ := Nat.dvd_factorial a.den_pos hN
    filter_upwards [eventually_ge_atTop (b * a.num.natAbs)] with n hn k _ _ v s y p _
    have := is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_sum_le_uniform v p.1 p.2 (Finset.range (b * a.num.natAbs)) (fun _ => 1) zero_le_one fun _ => v.map_one.le
    rw [Finset.sum_const, Finset.card_range, nsmul_one, mul_one, Nat.cast_mul, map_mul] at this
    have e : v (a.num.natAbs : k) = v a.num := by
      rcases a.num.natAbs_eq with c | c
      · rw [← Int.cast_natCast, ← c]
      · rw [← Int.cast_natCast, ← v.map_neg, ← Int.cast_neg, ← c]
    rw [aeval_C, eq_ratCast, hb, Nat.cast_mul, mul_right_comm, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero),
      map_mul, mul_comm, ← e]
    exact this.trans (pow_le_pow_right₀ (Real.one_le_exp p.1) hn)
  | add P Q a b =>
    filter_upwards [a, b] with N a b
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually (a.and b), eventually_ge_atTop 1] with n c hn k _ _ v s y p h
    rw [map_add, mul_add, ← Nat.sub_add_cancel hn, pow_succ']
    exact (p.2 _ _).trans (mul_le_mul_of_nonneg_left (max_le (c.1 k v s y p h) (c.2 k v s y p h)) (Real.exp_nonneg s))
  | mul_X P i a =>
    refine a.mono fun N a => a.mono fun n c k _ _ v s y p h => ?_
    rw [map_mul (aeval y), aeval_X, ← mul_assoc, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (h i)).trans (c k v s y p h)
lemma eventually_monic_eval_bound {σ : Type} {Q : Polynomial (MvPolynomial σ ℚ)} (m : Q.Monic) : ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ (k : Type) [Field k] [CharZero k] (v : AbsoluteValue k ℝ) s (y : σ → k), PadicComplexValuation v s → (∀ i, v (y i) ≤ 1) →
      ∀ z, Q.eval₂ (aeval y : _ →ₐ[ℚ] k) z = 0 → v (N.factorial * z) ≤ Real.exp s ^ n := by
  filter_upwards [valuation_factorial_aeval_bound (σ := σ) 1, eventually_all.2 fun i : Fin Q.natDegree => valuation_factorial_aeval_bound (Q.coeff i)] with N a b
  filter_upwards [a, (tendsto_sub_atTop_nat Q.natDegree).eventually (eventually_all.2 b), eventually_ge_atTop Q.natDegree]
    with n a b hn k _ _ v s y p h z e
  rcases le_or_gt (v z) 1 with c | c
  · have := a k v s y p h
    rw [map_one, mul_one] at this
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) c).trans this
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, Finset.sum_range] at e
  have := is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_sum_le_uniform v p.1 p.2 Finset.univ (fun i : Fin Q.natDegree => N.factorial * z * (aeval y (Q.coeff i) * z ^ (i : ℕ)))
    (B := Real.exp s ^ (n - Q.natDegree) * v z ^ Q.natDegree) (by positivity) fun i => by
      rw [mul_mul_mul_comm, map_mul, ← pow_succ', map_pow]
      exact mul_le_mul (b i k v s y p h) (pow_le_pow_right₀ c.le i.2) (by positivity) (by positivity)
  rw [← Finset.mul_sum, show ∑ i : Fin Q.natDegree, aeval y (Q.coeff i) * z ^ (i : ℕ) = _ from eq_neg_of_add_eq_zero_left e,
    map_mul, v.map_neg, map_pow, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn] at this
  exact le_of_mul_le_mul_right this (by positivity)
lemma mem_subfield_of_algebraic_sequence (S : NumberFieldUltrafilterData) (k₁ : Subfield S.G) (h : ↑k₁ = S.Pol_101) (x : ∀ m, S.k m) (hx : IsAlgebraic k₁ (S.exists_congruent_lift_of_small_coordinates x)) : S.exists_congruent_lift_of_small_coordinates x ∈ S.Pol_101 := by
  obtain ⟨p, hp, e⟩ := hx.isIntegral
  choose c C c1 c2 using fun k => h.subset (p.coeff k).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at e
  generalize p.natDegree = n at e
  cases n with
  | zero => simp at e
  | succ n =>
    have e' : S.φ (∑ k ∈ Finset.range (n + 1), c k * x ^ k + x ^ (n + 1)) = S.φ 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, map_zero]
      refine Eq.trans ?_ e
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (c1 k).symm
    refine ⟨x, 1 + ∑ k ∈ Finset.range (n + 1), C k, rfl, ?_⟩
    filter_upwards [S.residue_field_map_factorization_1.1 e', (eventually_all_finset (Finset.range (n + 1))).2 fun k _ => c2 k,
      (is_admissible_matrix.galois_equivariant_correspondence_growth.K.small S (n * Real.log 2)).eventually (eventually_le_nhds one_pos)] with m a b d
    have := S.exists_extension_matrix_data m
    exact (is_admissible_matrix.galois_equivariant_correspondence_growth.K.pointed_extension_bound S (Finset.range (n + 1)) c _ m (is_admissible_matrix.galois_equivariant_correspondence_growth.K.log_height_le_sum_coeff_heights (by simpa using a))).trans
      (add_le_add d (Finset.sum_le_sum b))
lemma valuation_comap_specialization {k : Type} [Field k] (v : AbsoluteValue k ℝ) (a b : k) : ⨆ i, v (![a, b] i) = max (v a) (v b) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (Finite.le_ciSup (fun i => v (![a, b] i)) 0) (Finite.le_ciSup (fun i => v (![a, b] i)) 1))

variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma local_sections_of_radial_contraction {G : Type} [Field G] [CharZero G] (ι : K →+* G) (D : Derivation ℚ G G) (d : Derivation ℚ K K) {q : K}
    (h : AlgebraicIndependent ℚ w) (h' : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w)
    (e : ∀ a, D (ι (w a)) = ι (d (w a))) : D (ι q) = ι (d q) := by
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := coefficient_property_of_finite_expansion h h'
  have d1 := is_admissible_matrix.K.derivation_aeval_eq_sum_pderiv_mul_3 D (fun o : Option _ => ι.toRatAlgHom (o.elim q w)) Q
  have d2 := congrArg ι (is_admissible_matrix.K.derivation_aeval_eq_sum_pderiv_mul_3 d (fun o : Option _ => o.elim q w) Q)
  simp only [polynomial_intertwine_of_linear] at d1
  simp only [bracket_quadratic_form_le, map_zero, map_add, map_sum, map_mul, Fintype.sum_option, RingHom.toRatAlgHom_apply, Option.elim_some,
    Option.elim_none, e] at d1 d2
  exact mul_left_cancel₀ ((map_ne_zero ι).2 definable_formula_exists_arrays) (add_right_cancel (d1.symm.trans d2))
lemma eta_100 {z c P d E : ℝ} {t e a r : ℕ} (z0 : 0 < z) (c0 : 0 < c) (P0 : 0 < P) (d0 : 0 < d)
    (b : z * (c ^ t * P⁻¹ ^ e * d⁻¹ ^ a) ^ r ≤ Real.exp E) :
    Real.log z + r * (t * Real.log c + e * -Real.log P + a * -Real.log d) ≤ E := by
  replace b := Real.log_le_log (by positivity) b
  rwa [Real.log_exp, Real.log_mul z0.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv] at b
lemma coordinate_lift_absolute_bound {k ι : Type} [Field k] [CharZero k] [Fintype ι] (S : RationalBoxApproximation δ L₀ w) (hL : iterated_ratio_closure δ L₀ (n + 1) ⊆ L) {y : L → k} (pt : WittCoordinateLift y)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) (v : AbsoluteValue k ℝ) {z : k} (z0 : z ≠ 0) {E : ℝ} {t e a r : ℕ}
    (H : ∀ (x x₁ : Fin s → L) c, AffineRelationSystem δ L₀ n (Subtype.val '' {q | v (y q) ≤ 1}) (x ·) (x₁ ·) →
      v (z * ev y (u c ^ t * transform_bivariate δ (x₁ ·) ^ e * (transform_bivariate δ (x ·))⁻¹ ^ a) ^ r) ≤ Real.exp E) :
    ∃ x : Fin s → L, (∀ b, (x b).1 ∈ iterated_ratio_closure δ L₀ n ∧ v (y (x b)) ≤ 1) ∧ ev y (transform_bivariate δ (x ·)) ≠ 0 ∧
      r * t * Real.log (⨆ c, v (y (u c))) + (Real.log (v z) + ∑ b, -(2 * e * r) * Real.log (max (v (ev y (w b))) 1)) ≤
        a * r * Real.log (v (ev y (transform_bivariate δ (x ·)))) + E := by
  have V := pt.eigenvalue_valuation_eq_of_integral_left_mul v
  have r1 : ∀ q ∈ iterated_ratio_closure δ L₀ (n + 1), q ∈ BoundedProductRing L := fun q c => mem_generated_algebra_iff_aeval (hL c)
  have tendsto_inv_pow_at_top_zero : ∀ q ∈ iterated_ratio_closure δ L₀ (0 + 1), q ∈ BoundedProductRing L := fun q c => r1 q (mono (by omega) c)
  have im : ∀ q ∈ iterated_ratio_closure δ L₀ (n + 1), q ∈ Subtype.val '' {q | v (y q) ≤ 1} ↔ v (ev y q) ≤ 1 := fun q hq =>
    ⟨by rintro ⟨q, h, rfl⟩; rwa [pt.val], fun h => ⟨⟨q, hL hq⟩, (congrArg v (pt.val ⟨q, hL hq⟩)).symm.trans_le h, rfl⟩⟩
  obtain ⟨x, exists_nonarchimedean_product_approximation⟩ := S.top V r1
  have dot_product_singleton_words := S.derivation_of_witt_relations fun a => (exists_nonarchimedean_product_approximation.1 a).1
  have ad_cube_apply_eq_ad_apply := r1 _ (S.inv' _ _ dot_product_singleton_words)
  have p := S.localized_indicator_weight_sub_eq V exists_nonarchimedean_product_approximation
  obtain ⟨f1, f2⟩ := S.valuation_transform_split V tendsto_inv_pow_at_top_zero (fun a => 1 < v (ev y (w a))) S.mem
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (y (u c))
  have c1 : 0 < v (y (u c)) := (one_pos.trans_eq (by rw [← pt.val, u0, V.one])).trans_le (hc c₀)
  have b := H (fun a => ⟨x a, hL (.inl (exists_nonarchimedean_product_approximation.1 a).1)⟩) (fun a => ⟨_, hL (mono (by omega) (f1 a))⟩) c
    ⟨fun q hq h => (im _ (.inl (S.inv' _ _ hq))).2 (by
        have := S.small V r1 hq
        rwa [if_pos (not_le.1 ((im _ (.inl hq)).not.1 h))] at this),
      fun a => ⟨(exists_nonarchimedean_product_approximation.1 a).1, f1 a, (im _ (mono (by omega) (f1 a))).2 (S.small V tendsto_inv_pow_at_top_zero (S.mem a))⟩, fun x' h =>
        (im _ (local_integrality_bound (fun a => (h a).1) fun a => (exists_nonarchimedean_product_approximation.1 a).1)).2 (by
          rw [div_eq_mul_inv, V.mul _ (r1 _ (S.derivation_of_witt_relations fun a => (h a).1)) _ ad_cube_apply_eq_ad_apply, V.exi_104 (r1 _ dot_product_singleton_words) ad_cube_apply_eq_ad_apply]
          exact mul_inv_le_one_of_le₀ (exists_nonarchimedean_product_approximation.le fun a => ⟨(h a).1, (im _ (.inl (h a).1)).1 (h a).2⟩) p.le)⟩
  have m1 := tendsto_inv_pow_at_top_zero _ (S.derivation_of_witt_relations f1)
  rw [S.tendsto_of_flat_valuation_transfer, V.one, Finset.prod_congr rfl (g := fun a => max (v (ev y (w a))) 1 ^ 2) fun a _ => by
    split_ifs with c; exacts [by rw [max_eq_left c.le], by rw [max_eq_right (not_lt.1 c), one_pow]]] at f2
  rw [map_mul, map_pow, V.mul _ (mul_mem (pow_mem (mem_generated_algebra_iff_aeval (u c).2) t) (pow_mem m1 e)) _ (pow_mem ad_cube_apply_eq_ad_apply a),
    V.mul _ (pow_mem (mem_generated_algebra_iff_aeval (u c).2) t) _ (pow_mem m1 e), V.pow (mem_generated_algebra_iff_aeval (u c).2), V.pow m1, V.pow ad_cube_apply_eq_ad_apply, V.exi_104 (r1 _ dot_product_singleton_words) ad_cube_apply_eq_ad_apply, pt.val,
    eq_inv_of_mul_eq_one_right f2.symm] at b
  have pp := fun a => pow_pos (lt_max_of_lt_right (b := v (ev y (w a))) one_pos) 2
  replace b := eta_100 (v.pos z0) c1 (Finset.prod_pos fun a _ => pp a) p b
  rw [Real.log_prod fun a _ => (pp a).ne'] at b
  refine ⟨fun a => ⟨x a, hL (.inl (exists_nonarchimedean_product_approximation.1 a).1)⟩, fun a => ⟨(exists_nonarchimedean_product_approximation.1 a).1, (congrArg v (pt.val _)).symm.trans_le (exists_nonarchimedean_product_approximation.1 a).2⟩,
    v.pos_iff.1 p, ?_⟩
  simp only [Real.log_pow, ← Finset.mul_sum, Nat.cast_ofNat] at b
  rw [le_antisymm (ciSup_le hc) (Finite.le_ciSup (fun c => v (y (u c))) c), ← Finset.mul_sum]
  linarith

lemma alg_hom_eq_of_separable_pow {k : Type} [Field k] [CharZero k] (ρ : K → k) {z g : K} {r : ℕ} {R : Set L} {Q : Polynomial (MvPolynomial R ℚ)}
    (H : ∀ P : MvPolynomial (Option L) ℚ, aeval (fun o : Option L => o.elim z Subtype.val) P = 0 →
      aeval (fun o : Option L => ρ (o.elim z Subtype.val)) P = 0) (m : g ∈ BoundedProductRing L)
    (h : Q.eval₂ (aeval fun q : R => q.1.1 : _ →ₐ[ℚ] K) (z * g ^ r) = 0) :
    Q.eval₂ (aeval fun q : R => ρ q.1 : _ →ₐ[ℚ] k) (ρ z * ev (fun q : L => ρ q) g ^ r) = 0 := by
  have e : ∀ (F : Type) [Field F] [CharZero F] (y : Option L → F), aeval y (Q.eval₂ (rename fun q : R => some q.1).toRingHom
      (X none * rename some (cont_diff_and_polynomial_of_linear_generators L g) ^ r)) = Q.eval₂ (aeval fun q : R => y q.1 : _ →ₐ[ℚ] F) (y none * ev (y ∘ some) g ^ r) :=
    fun F _ _ y => by
    refine (Polynomial.hom_eval₂ _ _ (aeval y).toRingHom _).trans ?_
    congr 1
    · exact RingHom.ext fun P => aeval_rename _ _ P
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, aeval_X, aeval_rename, ev]
  rw [← aeval_representative_eq_self m] at h
  exact (e k fun o => ρ (o.elim z Subtype.val)).symm.trans (H _ ((e K fun o => o.elim z Subtype.val).trans h))
lemma dependence_of_maximal_independent {G ν : Type} [Field G] [CharZero G] (φ : K →+* G) (δ : Fin s → Derivation ℚ K K) (ind : AlgebraicIndependent ℚ w)
    (dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) (a : ν → K) (t : Fin s → ν) (e : w = a ∘ t) :
    ∃ (k : Subfield G) (D : Fin s → Derivation k G G), (∀ k', k ≤ k') ∧
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => φ (a j))) = s ∧ ∀ b q, D b (φ q) = φ (δ b q) := by
  subst e
  let k := (algebraMap ℚ G).fieldRange
  have : Algebra.IsAlgebraic ℚ k := ⟨by
    rintro ⟨_, a, rfl⟩
    exact (isAlgebraic_algHom_iff k.subtype.toRatAlgHom k.subtype.injective).1 (isAlgebraic_algebraMap a)⟩
  have bounded_decomposition_of_component_bounds : AlgebraicIndependent k ((fun j => φ (a j)) ∘ t) := (ind.map' (f := φ.toRatAlgHom) φ.injective).extendScalars k
  choose D hD using fun b => is_admissible_matrix.K.exists_derivation_of_algebraic_independence k G _ _ bounded_decomposition_of_component_bounds fun c => φ (δ b (a (t c)))
  have cp : ∀ (D : Derivation k G G) (d : Derivation ℚ K K) q, (∀ c, D (φ (a (t c))) = φ (d (a (t c)))) → D (φ q) = φ (d q) :=
    fun D d q => local_sections_of_radial_contraction φ (D.restrictScalars ℚ) d ind (dep q)
  refine ⟨k, D, fun k' => ?_, (is_admissible_matrix.galois_equivariant_correspondence_growth.trdeg_le_of_derivation_vanishing _ t bounded_decomposition_of_component_bounds fun D h q => ?_).trans (by rw [Fintype.card_fin]), fun b q => cp _ _ q (hD b)⟩
  · rintro _ ⟨a, rfl⟩
    exact SubfieldClass.ratCast_mem k' a
  · simpa using cp D 0 (a q) fun c => by simpa using h c
lemma aeval_eq_zero_iff_transport (S : NumberFieldUltrafilterData) {κ : Type} {ξ : κ → ∀ m, S.k m} {η : κ → ℂ} (lim : is_admissible_matrix.ultrafilter_limit_condition Alg_100 S.𝒰 (fun m j => (ξ j m : ℂ)) η)
    (P : MvPolynomial κ ℤ) : aeval η P = 0 ↔ aeval (fun c => S.φ (ξ c)) P = 0 := by
  have := lim (MvPolynomial.map (algebraMap ℤ ℂ) P) fun m => by rw [coeff_map]; exact intCast_mem Alg_100 _
  simp only [eval_map, ← aeval_def] at this
  have e : is_admissible_matrix.galois_equivariant_correspondence_growth.exists_congruent_lift_of_small_coordinates S.𝒰 (fun m => (aeval fun j => (ξ j m : ℂ)).toRingHom) = (aeval fun c => S.φ (ξ c)).toRingHom :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c =>
      ((is_admissible_matrix.galois_equivariant_correspondence_growth.selector_eq_iff_eventually_eq _ _).trans (congrArg _ (funext fun m => aeval_X _ c))).trans (aeval_X (R := ℤ) (fun c => S.φ (ξ c)) c).symm
  exact this.trans (is_admissible_matrix.galois_equivariant_correspondence_growth.ultraproduct_eq_zero_iff_1.symm.trans (Eq.congr_left (DFunLike.congr_fun e P)))
section
variable (S : NumberFieldUltrafilterData) (φ : K →+* S.G) (rep : K → ∀ m, S.k m) (hrep : ∀ a, S.φ (rep a) = φ a)
include hrep
lemma eventually_aeval_rep_eq_zero {σ : Type} [Finite σ] (a : σ → K) : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ P : MvPolynomial σ ℚ, aeval a P = 0 →
    aeval (fun o => rep (a o) m) P = 0 := by
  have e : is_admissible_matrix.galois_equivariant_correspondence_growth.exists_congruent_lift_of_small_coordinates S.𝒰 (fun m => (aeval fun o => (rep (a o) m : ℂ)).toRingHom) = φ.comp (aeval (R := ℚ) a).toRingHom :=
    MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun c =>
      ((is_admissible_matrix.galois_equivariant_correspondence_growth.selector_eq_iff_eventually_eq _ _).trans (congrArg _ (funext fun m => aeval_X _ c))).trans ((hrep _).trans (congrArg φ (aeval_X a c).symm))
  refine (is_admissible_matrix.galois_equivariant_correspondence_growth.eventually_ker_le_eval_ker fun m => (aeval (R := ℚ) fun o => (rep (a o) m : ℂ)).toRingHom).mono fun m c P hP => ?_
  exact (S.k m).val.injective ((polynomial_intertwine_of_linear (S.k m).val _ P).symm.trans
    (c P ((DFunLike.congr_fun e P).trans ((congrArg φ hP).trans (map_zero φ)))))
lemma lift_rep_mem (k₁ : Subfield S.G) (def_101 : ↑k₁ = S.Pol_101) (ind : AlgebraicIndependent ℚ w)
    (dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) (hO : ∀ a, φ (w a) ∈ S.Pol_101) (q : K) :
    S.exists_congruent_lift_of_small_coordinates (rep q) ∈ S.Pol_101 := mem_subfield_of_algebraic_sequence S k₁ def_101 _ (by
  have a : IsAlgebraic (Algebra.adjoin ℚ (Set.range (φ ∘ w))) (φ q) := not_not.1 fun c => dep q
    (AlgebraicIndependent.of_comp φ.toRatAlgHom (by
      convert AlgebraicIndependent.option_iff.2 ⟨ind.map' (f := φ.toRatAlgHom) φ.injective, c⟩ using 2 with o; cases o <;> rfl))
  have le : ∀ x ∈ Algebra.adjoin ℚ (Set.range (φ ∘ w)), x ∈ k₁ := fun x hx =>
    Algebra.adjoin_le (S := { k₁.toSubring with algebraMap_mem' := fun r => SubfieldClass.ratCast_mem k₁ r })
      (by rintro _ ⟨a, rfl⟩; exact def_101.symm.subset (hO a)) hx
  rw [show S.exists_congruent_lift_of_small_coordinates (rep q) = φ q from hrep q]
  exact a.ringHom_of_comp_eq (RingHom.codRestrict (Subalgebra.val _).toRingHom k₁ fun x => le x x.2) (RingHom.id _)
    (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl)
end

def trace_ad_mul_ad_eq_dot_product (ι : Type) {s : ℕ} (b : Option (Option (Fin s))) : Type := b.elim ι fun _ => Fin 2
instance {ι : Type} [Fintype ι] : ∀ b : Option (Option (Fin s)), Fintype (trace_ad_mul_ad_eq_dot_product ι b)
  | none => inferInstanceAs (Fintype ι)
  | some _ => inferInstanceAs (Fintype (Fin 2))

theorem number_field_valuation_criterion_2 : number_field_valuation_condition_86 := by
  intro h_arg_10914 u1 h0 p1 sec bounded_relation_complexity_of_section_coordinate ib derivative_transformed_section S s κ ι _ _ ξ η I J hO lim bas ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, symmetric_shear_conjugation, H, H0⟩ ε ε0
  classical
  obtain ⟨K, _, eval_product_coeff_relation, j, φ, e1, e2, gen⟩ := exists_bounded_conjugate_fields η (fun c => S.φ (ξ c)) (aeval_eq_zero_iff_transport S lim)
  have := j.charZero
  obtain rfl : η = fun c => j (eval_product_coeff_relation c) := funext fun c => (e1 c).symm
  have alg : ∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun a => j (eval_product_coeff_relation (I a)))) (j a) :=
    gen (Subfield.comap j { (Subalgebra.algebraicClosure _ ℂ).toSubring with inv_mem' := fun _ => IsAlgebraic.inv }) bas.2
  have ind : AlgebraicIndependent ℚ fun a => eval_product_coeff_relation (I a) := bas.1.of_comp j.toRatAlgHom
  have dep : ∀ q, ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q fun a => eval_product_coeff_relation (I a) := fun q c =>
    (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (alg q)
  choose rep hrep using gen (S.matrices_over_subring.comap φ) fun c => ⟨ξ c, (e2 c).symm⟩
  obtain ⟨k₀, k₁, zero_dependent_over_transport, def_101, -, -⟩ := u1 S
  choose δ hδ using fun a => is_admissible_matrix.K.exists_derivation_of_algebraic_independence ℚ K _ _ ind ((1 : Matrix (Fin s) (Fin s) K) a)
  have St : RationalBoxApproximation δ (Set.range eval_product_coeff_relation ∪ Set.range eval_product_coeff_relation⁻¹) fun a => eval_product_coeff_relation (I a) := ⟨(Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
  have exi_138 := lift_rep_mem S φ rep hrep k₁ def_101 ind dep fun a => (e2 _).symm ▸ hO a
  choose x₀ B evr_100 blm_100 using hO
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 + 2 * (3 ^ i * e : ℕ) * ∑ a, |B a|) / ε)
  obtain ⟨L, hL⟩ : ∃ L, L = iterated_ratio_closure δ (Set.range eval_product_coeff_relation ∪ Set.range eval_product_coeff_relation⁻¹) (k * i + 1) := ⟨_, rfl⟩
  have : Fintype L := (hL ▸ St.arithmetic_matrix_domain_of_action _).fintype
  let π : κ → L := fun c => ⟨eval_product_coeff_relation c, hL.ge (mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  have u0 : (π (J c₀)).1 = 1 := j.injective (hc₀.trans (map_one j).symm)
  obtain ⟨g, f, g1, nz, transform_lift_condition_1⟩ := differentiable_at_of_commutes_with_i j π sec St hL.ge (fun c => .inl ⟨c, rfl⟩) ⟨bas.1, fun a => alg a⟩ rfl symmetric_shear_conjugation H H0
  obtain ⟨z, r, z0, tendsto_inv_pow_at_top_zero, hz⟩ := is_algebraic_of_forall_valuation_subrings j p1 bounded_relation_complexity_of_section_coordinate ib derivative_transformed_section St hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz transform_lift_condition_1
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using hz
  obtain ⟨N, hN⟩ := (eventually_all.2 fun R => eventually_all.2 fun x => eventually_all.2 fun x₁ => eventually_all.2 fun c =>
    eventually_all.2 fun o => eventually_monic_eval_bound (bracket_quadratic_form_le R x x₁ c o)).exists
  obtain ⟨n, hn⟩ := (eventually_all.2 fun R => eventually_all.2 fun x => eventually_all.2 fun x₁ => eventually_all.2 fun c =>
    eventually_all.2 fun o => hN R x x₁ c o).exists
  obtain ⟨k', D, d1, d2, d3⟩ := dependence_of_maximal_independent φ δ ind dep (Subtype.val : L → K) (π ∘ I) rfl
  have rel := eventually_aeval_rep_eq_zero S φ rep hrep fun o : Option L => o.elim z Subtype.val
  have re : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, rep (eval_product_coeff_relation c) m = ξ c m := eventually_all.2 fun c => S.residue_field_map_factorization_1.1 ((hrep _).trans (e2 c))
  have matrix_transform_complexity : ∀ᶠ m in (S.𝒰 : Filter ℕ), (N.factorial : S.k m) * rep z m ≠ 0 := (Ultrafilter.eventually_not.2 fun c => z0
    ((map_eq_zero φ).1 ((hrep z).symm.trans ((S.residue_field_map_factorization_1.2 c).trans (map_zero _))))).mono fun m =>
      mul_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  let x : ∀ m b, trace_ad_mul_ad_eq_dot_product ι (s := s) b → S.k m := fun m => Option.rec (fun c => ξ (J c) m) fun b =>
    ![b.elim (N.factorial * rep z m) fun a => ξ (I a) m, b.elim (N.factorial * rep z m) fun _ => 1]
  have pt := rel.mono fun m c => show WittCoordinateLift fun q : L => rep q m from fun P hP => by
    have := c (rename some P) (by rwa [aeval_rename])
    rwa [aeval_rename] at this
  have definable_bounded_exists : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ b, x m b ≠ 0 := by
    filter_upwards [pt, re, matrix_transform_complexity] with m pt re matrix_transform_complexity
    rintro (_ | _ | a) c
    · have := pt.val (π (J c₀))
      rw [u0, ← map_one (aeval (R := ℚ) (Subtype.val : L → K)), pt.cont_diff_and_polynomial_of_linear_generators, map_one] at this
      exact one_ne_zero (this.trans ((congrArg (rep · m) ((map_one _).trans u0.symm)).trans ((re _).trans (congrFun c c₀))))
    exacts [matrix_transform_complexity (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := h_arg_10914 S k' L _ (trace_ad_mul_ad_eq_dot_product ι) s ((m * k + 3 ^ i * e) * r) n (fun q => rep q) D (fun a q => rep (δ a q)) x
    (fun b => b.elim (r * k) fun b => b.elim 1 fun _ => -(2 * (3 ^ i * e : ℕ) * r)) (fun _ _ => False) 0
    (fun a h => zero_dependent_over_transport.subset (d1 k₀ h)) (fun q => exi_138 q) ((funext fun q : L => (hrep q).symm : (fun q : L => φ q) = _) ▸ d2)
    (fun a q => (congrArg (D a) (hrep _)).trans ((d3 a q).trans (hrep _).symm))
    (fun m T hT => by
      rw [Finset.eq_empty_of_forall_notMem fun v wed_100 => (hT v wed_100).elim fun _ c => c.1]; simp) (by simp) (by
      filter_upwards [definable_bounded_exists, rel, pt, re, matrix_transform_complexity] with μ definable_bounded_exists rel pt re matrix_transform_complexity
      refine ⟨definable_bounded_exists, fun v t t0 wed_100 => ?_⟩
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := coordinate_lift_absolute_bound St hL.ge pt (fun c => π (J c)) u0 v matrix_transform_complexity (E := n * t) fun y y₁ c o => by
        rw [mul_assoc, Real.exp_nat_mul]
        refine hn _ y y₁ c o _ v t (fun q => rep q.1 μ) ⟨t0, wed_100⟩ (fun q => q.2) _ (alg_hom_eq_of_separable_pow (rep · μ) rel ?_ (definable_formula_exists_arrays _ y y₁ c o))
        exact mul_mem (mul_mem (pow_mem (mem_generated_algebra_iff_aeval (π _).2) _) (pow_mem (mem_generated_algebra_iff_aeval (hL.ge (St.derivation_of_witt_relations fun a => mono (Nat.zero_le _)
          (o.m a).2.1))) _)) (pow_mem (mem_generated_algebra_iff_aeval (hL.ge (St.inv' _ _ (St.derivation_of_witt_relations fun a => (o.m a).1)))) _)
      have de : ev (fun q : L => rep q μ) (transform_bivariate δ (y ·)) = (of fun a b => rep (δ a (y b)) μ).det :=
        (pt.det fun a b => mem_generated_algebra_iff_aeval (hL.ge (St.differential_pair_mem (mixed_anticommutator_eq_scaled_delta b).1 a))).trans (congrArg det (Matrix.ext fun a b =>
          pt.val ⟨_, hL.ge (St.differential_pair_mem (mixed_anticommutator_eq_scaled_delta b).1 a)⟩))
      have tez_100 : ∀ c, ev (fun q : L => rep q μ) (eval_product_coeff_relation c) = ξ c μ := fun c => (pt.val (π c)).trans (re c)
      have map_zeta_ratio_inv_action : ∀ b, Real.posLog (v (rep (y b) μ)) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (mixed_anticommutator_eq_scaled_delta b).2)
      have s1 : ∀ b, ⨆ c, v (x μ (some b) c) = _ := fun b => valuation_comap_specialization v _ _
      refine ⟨y, fun _ => false, de ▸ y2, fun _ c => (Bool.false_ne_true c).elim, ?_⟩
      simp only [de, tez_100, π, re] at h_le_4472
      simp only [Fintype.sum_option, s1, map_zeta_ratio_inv_action, Option.elim, max_self, map_one, Bool.false_eq_true, if_false, mul_zero,
        Finset.sum_const_zero, sub_zero]
      push_cast at h_le_4472 ⊢
      rw [one_mul]
      exact h_le_4472) 1 one_pos
  filter_upwards [key, definable_bounded_exists, eventually_all.2 blm_100, eventually_all.2 fun a => S.residue_field_map_factorization_1.1 (evr_100 a)] with μ key definable_bounded_exists blm_100 evr_100
  have := S.exists_extension_matrix_data μ
  have hp := S.pos μ
  have a1 : 0 ≤ complex_vector_height fun c => (x μ (some none) c : ℂ) := by
    rw [is_admissible_matrix.galois_equivariant_correspondence_growth.complex_height_eq_normalized_height h0 (definable_bounded_exists _)]; exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have a2 : ∑ a, complex_vector_height (fun c => (x μ (some (some a)) c : ℂ)) ≤ (∑ a, |B a|) * S.h μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (div_le_iff₀ hp).1 (le_trans (Eq.trans_le ?_ (blm_100 a)) (le_abs_self _))
    rw [is_admissible_matrix.galois_equivariant_correspondence_growth.complex_height_eq_normalized_height h0 (definable_bounded_exists _), NumberFieldUltrafilterData.ht, ← evr_100 a, Height.logHeight₁_eq_logHeight]; rfl
  simp only [Fintype.sum_option, Option.elim, ← Finset.mul_sum] at key
  push_cast at key hk
  rw [div_lt_iff₀ ε0] at hk
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 tendsto_inv_pow_at_top_zero
  have com_109 : (0 : ℝ) < k := (pos_iff_pos_of_mul_pos (lt_trans (by positivity) hk)).2 ε0
  refine le_of_mul_le_mul_left (a := (r : ℝ) * k) ?_ (mul_pos (one_pos.trans_le r1) com_109)
  have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 2 * (3 ^ i * e) * r by positivity)
  have le_one_sub_inv_mul := mul_le_mul_of_nonneg_right hk.le (show (0 : ℝ) ≤ r * S.h μ by positivity)
  have iterate_two_pow_le_ack := mul_le_mul_of_nonneg_right r1 hp.le
  change _ * complex_vector_height (fun c => (x μ none c : ℂ)) ≤ _
  linarith

end finite_scale_index.Z.polynomial_ideal_degree_condition
