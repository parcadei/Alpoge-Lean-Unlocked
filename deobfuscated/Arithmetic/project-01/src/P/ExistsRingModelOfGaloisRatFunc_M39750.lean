import P.InertiaActionOfFiniteOrder_M82492
import P.ThetaRelationLift_M13908
import P.ExistsSpanningFieldGenerators_M03006

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.lie_subspace_compatible
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k L σ ι : Type} [Field k] [Field L] [Algebra k L]

theorem mem_vanishing_ideal_iff_aeval_eq_zero {y : ι → L} {P : MvPolynomial ι k} : P ∈ eval_eq_zero_of_mapped_theta_vanishing k y ↔ aeval y P = 0 := Iff.rfl

theorem is_integral_of_mem_subalgebra_1 {R : Subalgebra k L} {b : L} (h : b ∈ R) : IsIntegral R b :=
  isIntegral_algebraMap (R := R) (x := ⟨b, h⟩)

theorem aeval_homogeneous_component_eq_zero_2 [Infinite k] {w : ι → L} {P : MvPolynomial ι k}
    (h : ∀ c : k, c ≠ 0 → aeval (fun i => algebraMap k L c * w i) P = 0) (m : ℕ) :
    aeval w (homogeneousComponent m P) = 0 := by
  by_cases hm : P.totalDegree < m
  · rw [homogeneousComponent_eq_zero _ _ hm, map_zero]
  let p : Polynomial L := ∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial j (aeval w (homogeneousComponent j P))
  have h1 : p = 0 := p.eq_zero_of_infinite_isRoot (((Set.finite_singleton (0 : k)).infinite_compl.image
    (algebraMap k L).injective.injOn).mono (by
      rintro _ ⟨c, hc, rfl⟩
      have := h c hc
      rw [← sum_homogeneousComponent P, map_sum] at this
      show p.eval _ = 0
      rw [Polynomial.eval_finset_sum, ← this]
      exact Finset.sum_congr rfl fun j _ => by
        rw [aeval_smul_of_homogeneous (homogeneousComponent_isHomogeneous j P), Polynomial.eval_monomial, mul_comm]))
  have h2 := congrArg (·.coeff m) h1
  simpa [p, Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hm] using h2

theorem eval_homogeneous_mul_2 {w : ι → L} {I : Ideal (MvPolynomial ι k)} (hI : Hom I)
    (h : ∀ (m : ℕ), ∀ P ∈ I, P.IsHomogeneous m → aeval w P = 0) (c : L) : I ≤ eval_eq_zero_of_mapped_theta_vanishing k fun i => c * w i := fun P hP => by
  rw [← sum_homogeneousComponent P]
  refine sum_mem fun j _ => ?_
  show aeval _ _ = 0
  rw [aeval_smul_of_homogeneous (homogeneousComponent_isHomogeneous j P), h j _ (hI P hP j) (homogeneousComponent_isHomogeneous j P),
    mul_zero]

theorem exists_extension_preserving_relations [IsAlgClosed k] (u : ι → L) (e : σ → ι)
    (h : ∀ j, IsIntegral (Algebra.adjoin k (Set.range (u ∘ e))) (u j)) (v : σ → k) (wed_100 : eval_eq_zero_of_mapped_theta_vanishing k (u ∘ e) ≤ eval_eq_zero_of_mapped_theta_vanishing k v) :
    ∃ z : ι → k, eval_eq_zero_of_mapped_theta_vanishing k u ≤ eval_eq_zero_of_mapped_theta_vanishing k z ∧ z ∘ e = v := by
  let π := (aeval (u ∘ e) : MvPolynomial σ k →ₐ[k] L).toRingHom
  let π' := (aeval v : MvPolynomial σ k →ₐ[k] k).toRingHom
  have hk : RingHom.ker π.rangeRestrict ≤ RingHom.ker π' := fun Q hQ => wed_100 (congrArg Subtype.val hQ)
  obtain ⟨O, h4, ξ, h5, -⟩ := exists_residue_map π.range
    (π.rangeRestrict.liftOfSurjective π.rangeRestrict_surjective ⟨π', hk⟩)
  have abv_100 : ∀ (Q) (b : O), (b : L) = π Q → ξ b = π' Q := fun Q b hb => by
    rw [show b = ⟨π.rangeRestrict Q, h4 (π.rangeRestrict Q).2⟩ from Subtype.ext hb, h5]
    exact π.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨π', hk⟩ Q
  have hO : Over k O := fun c => h4 ⟨C c, by simp [π]⟩
  have hu : ∀ j, u j ∈ O := fun j => by
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((h j).map_of_comp_eq
      ((Algebra.adjoin k (Set.range (u ∘ e))).val.toRingHom.codRestrict O fun c =>
        h4 ((Algebra.adjoin_range_eq_range_aeval k _).le c.2)) (RingHom.id L) rfl)
    exact (show (b : L) = u j from hb) ▸ b.2
  let ψ : MvPolynomial ι k →+* O := (aeval u : MvPolynomial ι k →ₐ[k] L).toRingHom.codRestrict O (aeval_mem_of_integral_coeffs hO hu)
  have h7 : (aeval fun j => ξ (ψ (X j)) : MvPolynomial ι k →ₐ[k] k).toRingHom = ξ.comp ψ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => aeval_X _ j
    rw [RingHom.comp_apply, abv_100 (C c) _ (by simp [π, ψ])]
    simp [π']
  refine ⟨fun j => ξ (ψ (X j)), fun P hP => (DFunLike.congr_fun h7 P).trans ?_, funext fun i => ?_⟩
  · rw [RingHom.comp_apply, show ψ P = 0 from Subtype.ext hP, map_zero]
  · exact (abv_100 (X i) _ (by simp [π, ψ])).trans (by simp [π'])

theorem annihilator_le_of_evaluation {u : ι → L} {z : ι → k} (h : eval_eq_zero_of_mapped_theta_vanishing k u ≤ eval_eq_zero_of_mapped_theta_vanishing k z) (φ : L →ₐ[k] L) (H : ι → MvPolynomial ι k)
    (hH : ∀ j, φ (u j) = aeval u (H j)) : eval_eq_zero_of_mapped_theta_vanishing k u ≤ eval_eq_zero_of_mapped_theta_vanishing k fun j => aeval z (H j) := fun P hP => by
  have h1 : aeval u (bind₁ H P) = 0 := by
    rw [aeval_bind₁, ← funext hH, ← comp_aeval_apply, show aeval u P = 0 from hP, map_zero]
  have h2 : aeval z (bind₁ H P) = 0 := h h1
  rwa [aeval_bind₁] at h2

theorem sup_coordinate_valuation_prod [Fintype ι] (O : ValuationSubring L) (c : L) (y : ι → L) :
    sup_coordinate_valuation O (fun i => c * y i) = O.valuation c * sup_coordinate_valuation O y := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · rw [map_mul]; exact mul_le_mul' le_rfl (valuation_le_sup_1 O y i)
  · by_cases hy : y = 0
    · have : sup_coordinate_valuation O y ≤ 0 := Finset.sup_le fun i _ => by simp [hy]
      rw [le_zero_iff.1 this, mul_zero]; simp
    · obtain ⟨l, -, hl⟩ := exists_nonzero_sup_valuation O hy
      rw [hl, ← map_mul]; exact valuation_le_sup_1 O (fun i => c * y i) l

theorem homogeneous_valuation_bound [IsAlgClosed k] [Fintype ι] {D : ℕ} {G : ι → MvPolynomial ι k} (hG : ∀ i, (G i).IsHomogeneous D)
    (hne_106 : ∀ v : ι → k, (∀ i, eval v (G i) = 0) → v = 0) {O : ValuationSubring L} (hO : Over k O) {a : ι → L}
    (ha : a ≠ 0) : sup_coordinate_valuation O (fun i => aeval a (G i)) = sup_coordinate_valuation O a ^ D := by
  obtain ⟨l, h1, h2⟩ := exists_nonzero_sup_valuation O ha
  have hu : ∀ i, (a l)⁻¹ * a i ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ ((Valuation.pos_iff _).2 h1), ← h2]
    exact valuation_le_sup_1 O a i
  have h3 : (fun i => aeval a (G i)) = fun i => a l ^ D * aeval (fun i => (a l)⁻¹ * a i) (G i) := funext fun i => by
    rw [aeval_smul_of_homogeneous (hG i), inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ h1)]
  rw [h3, sup_coordinate_valuation_prod, h2, map_pow]
  refine (mul_eq_left₀ (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h1))).2 (le_antisymm
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hO hu _)) (not_lt.1 fun h => ?_))
  have h4 : (X l : MvPolynomial ι k) ∈ (Ideal.span (Set.range G)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro v wed_100
    rw [hne_106 v fun i => wed_100 _ (Ideal.subset_span ⟨i, rfl⟩)]; simp
  obtain ⟨s, hs⟩ := h4
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
  have h5 : O.valuation (aeval (fun i => (a l)⁻¹ * a i) (∑ i, c i * G i)) < 1 := by
    rw [map_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le ((valuation_le_sup_1 O _ i).trans_lt h) ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hO hu _))
  rw [hc, map_pow, aeval_X, inv_mul_cancel₀ h1, one_pow, map_one] at h5
  exact lt_irrefl _ h5

theorem exists_generic_evaluation (p : Ideal (MvPolynomial ι k)) (hp : p.IsPrime) : ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
    (x : ι → L), eval_eq_zero_of_mapped_theta_vanishing k x = p ∧ ∀ x' : ι → L, eval_eq_zero_of_mapped_theta_vanishing k x' = p → ∃ φ : L →ₐ[k] L, ∀ i, φ (x i) = x' i := by
  let L := FractionRing (MvPolynomial ι k ⧸ p)
  refine ⟨L, inferInstance, inferInstance, fun i => algebraMap _ L (Ideal.Quotient.mk p (X i)), ?_, fun x' hx' => ?_⟩
  · have : (aeval fun i => algebraMap _ L (Ideal.Quotient.mk p (X i)) : MvPolynomial ι k →ₐ[k] L) =
        (IsScalarTower.toAlgHom k _ L).comp (Ideal.Quotient.mkₐ k p) := algHom_ext fun i => aeval_X _ i
    ext P
    rw [eval_eq_zero_of_mapped_theta_vanishing, this, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι k ⧸ p) L)
  · let g := Ideal.Quotient.liftₐ p (aeval x') fun P hP => hx'.ge hP
    have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun P hP => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective P
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hx'.le hP)
    exact ⟨IsFractionRing.liftAlgHom hg, fun i => (IsFractionRing.lift_algebraMap hg _).trans (aeval_X x' i)⟩

theorem projective_map_coordinate_bound [IsAlgClosed k] [CharZero k] [Fintype ι] {D : ℕ} (hD : 2 ≤ D) {G : ι → MvPolynomial ι k}
    (hG : ∀ i, (G i).IsHomogeneous D) (hne_106 : ∀ v : ι → k, (∀ i, eval v (G i) = 0) → v = 0) {x : ι → L} {l : ι}
    (hl : x l ≠ 0) (φ : L →ₐ[k] L) (hφ : ∀ i, φ (x i) = aeval x (G i)) : ∃ (T : DerivationEmbeddingInvariance k) (w : T.ι → L) (r : ℕ),
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval w P = 0)) ∧ (∀ j, φ (w j) = T.cont_diff_at_complex_linear_apply w j) ∧
      (∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (w j)) ∧
      (∀ i j, x j ^ r * x i ∈ Submodule.span k (Set.range w)) ∧
      ∀ (c : L) (s : L →ₐ[k] L), c ≠ 0 → (∀ i, s (x i) = c * x i) → ∀ j, s (w j) = c ^ (r + 1) * w j := by
  let Ω := adjoin k (exists_intermediate_field_with_indep_generators x)
  let a : ι → Ω := fun i => ⟨x i / x l, subset_adjoin _ _ ⟨i, l, rfl⟩⟩
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨l, fun h => div_ne_zero hl hl (congrArg Subtype.val h)⟩
  have hx : (fun i => Ω.val (a i) * x l) = x := funext fun i => div_mul_cancel₀ _ hl
  have h1 : ∀ i, φ (x i) = x l ^ D * Ω.val (aeval a (G i)) := fun i => by
    rw [hφ, comp_aeval_apply, ← aeval_smul_of_homogeneous (hG i)]
    exact congrArg (fun y => aeval y (G i)) (funext fun j => (mul_div_cancel₀ _ hl).symm)
  have h2 : Ω ≤ Ω.comap φ := adjoin_le_iff.2 (by
    rintro _ ⟨i, j, rfl⟩
    show φ _ ∈ Ω
    rw [map_div₀, h1, h1, mul_div_mul_left _ _ (pow_ne_zero _ hl)]
    exact div_mem (Subtype.property _) (Subtype.property _))
  let ψ : Ω →ₐ[k] Ω := (φ.comp Ω.val).codRestrict Ω.toSubalgebra fun b => h2 b.2
  have h3 : aeval a (G l) ≠ 0 := fun h => (map_ne_zero φ).2 hl (by rw [h1, h, map_zero, mul_zero])
  have h4 : adjoin k (exists_intermediate_field_with_indep_generators a) = ⊤ := by
    refine lift_injective Ω (le_antisymm ((lift_le _).trans (lift_top k Ω).ge) ?_)
    rw [lift_top, lift_adjoin]
    refine adjoin.mono _ _ _ ?_
    rintro _ ⟨i, j, rfl⟩
    exact ⟨a i / a j, ⟨i, j, rfl⟩, div_div_div_cancel_right₀ hl _ _⟩
  haveI : FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators a)) Ω := Module.Finite.of_surjective (Algebra.linearMap _ Ω)
    fun b => ⟨⟨b, h4.ge trivial⟩, rfl⟩
  obtain ⟨T, q, r, a1, a2, -, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := bound_of_linear_weight ψ a ha (aeval a (G l))⁻¹ (inv_ne_zero h3) D hD fun O hO => by
    rw [← homogeneous_valuation_bound hG hne_106 hO ha, mul_comm, ← sup_coordinate_valuation_prod]
    refine congrArg (sup_coordinate_valuation O) (funext fun i => Subtype.ext ?_)
    show φ (x i / x l) = (Ω.val (aeval a (G l)))⁻¹ * Ω.val (aeval a (G i))
    rw [map_div₀, h1, h1, mul_div_mul_left _ _ (pow_ne_zero _ hl), div_eq_inv_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a2.ne'
  refine ⟨T, fun j => x l ^ (r + 1) * Ω.val (q j), r, fun m P hP => ?_, fun j => ?_, fun j => ?_, fun i j => ?_,
    fun c s hc hs j => ?_⟩
  · rw [le_one_sub_inv_mul m P hP, aeval_smul_of_homogeneous hP, ← comp_aeval_apply, mul_eq_zero, map_eq_zero Ω.val,
      or_iff_right (pow_ne_zero _ (pow_ne_zero _ hl))]
  · have h5 : φ (Ω.val (q j)) = Ω.val ((aeval a (G l))⁻¹ ^ (r + 1) * aeval q (T.F j)) :=
      congrArg Subtype.val (congrFun iterate_two_pow_le_ack j)
    have abv_100 := (map_ne_zero Ω.val).2 h3
    rw [BigradedVariableIdeal.cont_diff_at_complex_linear_apply, aeval_smul_of_homogeneous (T.induced_element_map j), ← comp_aeval_apply, map_mul, map_pow, h5, h1, map_mul, map_pow, map_inv₀, a1,
      ← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ abv_100, pow_right_comm]
  · have := polynomial_relations_of_system_labels Ω.val (x l) ha (j := r + 1) ((iterate_ack_le_higher_ack (q j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    rwa [hx, mul_comm] at this
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((iterate_ack_le_higher_ack _).2
      (mul_mem_filtered_piece (pow_mem_graded_space (k := k) j r) (pow_mem_graded_space (a := a) i 1)))
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (fun b => x l ^ (r + 1) * Ω.val b) hc
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, map_mul, map_pow, pow_one] at this
    rw [this, ← congrFun hx i, ← congrFun hx j]; ring
  · have : s.comp Ω.val = Ω.val := adjoin_algHom_ext k (by
      rintro _ ⟨i, j, rfl⟩
      show s (x i / x j) = x i / x j
      rw [map_div₀, hs, hs, mul_div_mul_left _ _ hc])
    rw [map_mul, map_pow, hs, show s (Ω.val (q j)) = _ from DFunLike.congr_fun this (q j), mul_pow, mul_assoc]

theorem exists_ring_model_of_galois_rat_func {N : ℕ} (D : ℕ) (hD : 2 ≤ D) (G : Fin (N + 1) → MvPolynomial (Fin (N + 1)) base_field)
    (hG : ∀ i, (G i).IsHomogeneous D) (hne_106 : ∀ v : Fin (N + 1) → base_field, (∀ i, eval v (G i) = 0) → v = 0)
    (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) base_field)) (hp : 𝔭.IsPrime) (hh : Hom 𝔭)
    (hinv : Ideal.comap (bind₁ G) 𝔭 = 𝔭)
    (eva_108 : ∃ v : Fin (N + 1) → base_field, v ≠ 0 ∧ ∀ A ∈ 𝔭, eval v A = 0) :
    Nonempty (ThetaRelationLift 𝔭 (fun v i => eval v (G i))) := by
  classical
  obtain ⟨L, _, _, x, rfl, hx⟩ := exists_generic_evaluation 𝔭 hp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := eva_108
    obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
    exact ⟨i, fun h => hi (by simpa using height_cons_one_le_sum (X i) ((aeval_X x i).trans h))⟩
  obtain ⟨φ, hφ⟩ := hx (fun i => aeval x (G i)) (by
    rw [← hinv]; ext P
    show aeval _ P = 0 ↔ aeval x (bind₁ G P) = 0
    rw [aeval_bind₁])
  obtain ⟨T, w, r, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := projective_map_coordinate_bound hD hG hne_106 hl φ hφ
  have hs : ∀ c : base_field, c ≠ 0 → ∃ s : L →ₐ[base_field] L, (∀ i, s (x i) = algebraMap _ L c * x i) ∧
      ∀ j, s (w j) = algebraMap _ L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := hx (fun i => algebraMap _ L c * x i) (le_antisymm (fun P hP => by
      have h1 : aeval x (bind₁ (fun i => C c * X i) P) = 0 := by rw [aeval_bind₁]; simpa using mem_vanishing_ideal_iff_aeval_eq_zero.1 hP
      have h2 := mem_vanishing_ideal_iff_aeval_eq_zero.1 (eval_homogeneous_mul_2 hh (fun _ _ h _ => h) (algebraMap _ L c)⁻¹ h1)
      rw [aeval_bind₁] at h2
      simpa [hc, mem_vanishing_ideal_iff_aeval_eq_zero] using h2) (eval_homogeneous_mul_2 hh (fun _ _ h _ => h) _))
    exact ⟨s, hs, fun j => by rw [map_pow]; exact iterate_two_pow_le_ack _ s ((map_ne_zero _).2 hc) hs j⟩
  have hw : eval_eq_zero_of_mapped_theta_vanishing base_field w = T.I := le_antisymm (fun P hP => by
    rw [← sum_homogeneousComponent P]
    refine sum_mem fun j _ => (a1 j _ (homogeneousComponent_isHomogeneous j P)).2 (aeval_homogeneous_component_eq_zero_2 (fun c hc => ?_) j)
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero])
    (by simpa using eval_homogeneous_mul_2 T.hom (fun m P h h' => (a1 m P h').1 h) 1)
  let GermExpressionBound : (Fin (N + 1) → base_field) → (T.ι → base_field) → Prop := fun v z => eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim v z)
  choose c hc using fun i j => (Submodule.mem_span_range_iff_exists_fun base_field).1 (le_one_sub_inv_mul i j)
  have evr_100 : ∀ v z, GermExpressionBound v z → ∀ i j, ∑ b, c i j b * z b = v j ^ r * v i := fun v z h i j => by
    have : aeval (Sum.elim v z) (∑ b, c i j b • X (.inr b) - X (.inl j) ^ r * X (.inl i) :
        MvPolynomial (Fin (N + 1) ⊕ T.ι) base_field) = 0 := h (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by simp [-Fintype.sum_sum_type, hc]))
    simpa [-Fintype.sum_sum_type, sub_eq_zero] using this
  have blm_100 : ∀ v v' z, GermExpressionBound v z → GermExpressionBound v' z → ∃ e : base_field, e ≠ 0 ∧ v' = e • v := fun v v' z h h' => by
    have h1 : ∀ i j, v' j ^ r * v' i = v j ^ r * v i := fun i j => (evr_100 _ _ h' i j).symm.trans (evr_100 _ _ h i j)
    by_cases h0 : v' = 0
    · refine ⟨1, one_ne_zero, funext fun i => ?_⟩
      have := h1 i i
      rw [h0, Pi.zero_apply, mul_zero, ← pow_succ] at this
      simp [h0, eq_zero_of_pow_eq_zero this.symm]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      have hj' : v j ^ r ≠ 0 := left_ne_zero_of_mul (h1 j j ▸ mul_ne_zero (pow_ne_zero _ hj) hj)
      refine ⟨(v' j ^ r)⁻¹ * v j ^ r, mul_ne_zero (inv_ne_zero (pow_ne_zero _ hj)) hj', funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← h1, inv_mul_cancel_left₀ (pow_ne_zero _ hj)]
  have def_100 : ∀ z, ∃ v, T.power_series_evaluation_condition z → GermExpressionBound v z := fun z => by
    by_cases hz : T.power_series_evaluation_condition z
    · obtain ⟨u, h1, rfl⟩ := exists_extension_preserving_relations (Sum.elim x w) Sum.inr (by
        rintro (i | j)
        · refine IsIntegral.of_pow r.succ_pos ?_
          rw [pow_succ]
          exact is_integral_of_mem_subalgebra_1 (Algebra.span_le_adjoin _ _ (le_one_sub_inv_mul i i))
        · exact is_integral_of_mem_subalgebra_1 (Algebra.subset_adjoin (Set.mem_range_self (f := w) j))) z
        (hw.le.trans hz)
      exact ⟨u ∘ Sum.inl, fun _ => (Sum.elim_comp_inl_inr u).symm ▸ h1⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose pr hpr using def_100
  have par_102 : ∀ v z, GermExpressionBound v z → T.power_series_evaluation_condition z := fun v z h P hP => by
    have : aeval (Sum.elim v z) (rename Sum.inr P) = 0 := h (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by rw [aeval_rename]; exact hw.ge hP))
    rwa [aeval_rename] at this
  have hint : ∀ j, IsIntegral (Algebra.adjoin base_field (Set.range x)) (Sum.elim x w j) := by
    rintro (i | j)
    · exact is_integral_of_mem_subalgebra_1 (Algebra.subset_adjoin (Set.mem_range_self (f := x) i))
    · exact a3 j
  refine ⟨⟨T, pr, fun v wed_100 => ?_, fun z hz => ?_, fun m A hA hA' => ?_, fun m P hP hP' => ?_⟩⟩
  · obtain ⟨u, h1, rfl⟩ := exists_extension_preserving_relations (Sum.elim x w) Sum.inl hint v wed_100
    have h2 : GermExpressionBound (u ∘ Sum.inl) (u ∘ Sum.inr) := (Sum.elim_comp_inl_inr u).symm ▸ h1
    exact ⟨_, par_102 _ _ h2, blm_100 _ _ _ h2 (hpr _ (par_102 _ _ h2))⟩
  · have h1 := annihilator_le_of_evaluation (hpr z hz) φ (Sum.elim (fun i => rename Sum.inl (G i)) fun j => rename Sum.inr (T.F j)) (by
      rintro (i | j)
      · exact (hφ i).trans (aeval_rename Sum.inl (Sum.elim x w) (G i)).symm
      · exact (a2 j).trans (aeval_rename Sum.inr (Sum.elim x w) (T.F j)).symm)
    have h2 : GermExpressionBound (fun i => eval (pr z) (G i)) (T.cont_diff_at_complex_linear_apply z) := h1.trans (le_of_eq (congrArg _ (funext (by
      rintro (i | j)
      · exact aeval_rename Sum.inl (Sum.elim (pr z) z) (G i)
      · exact aeval_rename Sum.inr (Sum.elim (pr z) z) (T.F j)))))
    exact blm_100 _ _ _ h2 (hpr _ (par_102 _ _ h2))
  · refine ⟨1 * m, bind₁ (fun i => ∑ b, c i l b • X b) A, hA.aeval _ fun i => IsHomogeneous.sum _ _ _ fun b _ =>
      (homogeneousSubmodule _ _ 1).smul_mem _ (isHomogeneous_X _ b), fun h => hA' ?_, fun z hz h => ?_⟩
    · have h1 := mem_vanishing_ideal_iff_aeval_eq_zero.1 (hw.ge h)
      rw [aeval_bind₁] at h1
      simp only [map_sum, map_smul, aeval_X, hc] at h1
      rw [aeval_smul_of_homogeneous hA] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ hl))
    · show aeval z _ = 0
      rw [aeval_bind₁]
      simp only [map_sum, map_smul, aeval_X, smul_eq_mul, evr_100 _ _ (hpr z hz)]
      rw [aeval_smul_of_homogeneous hA, show aeval (pr z) A = 0 from h, mul_zero]
  · have h0 : aeval w P ≠ 0 := fun h => hP' (hw.le h)
    have h1 : IsIntegral (Algebra.adjoin base_field (Set.range x)) (aeval w P) :=
      (Algebra.adjoin_le (S := (integralClosure (Algebra.adjoin base_field (Set.range x)) L).restrictScalars base_field)
        (by rintro _ ⟨j, rfl⟩; exact a3 j)) ((Algebra.adjoin_range_eq_range_aeval base_field w).ge ⟨P, rfl⟩)
    obtain ⟨p, h2, h3⟩ := h1
    obtain ⟨Q, h4, h5⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h2.ne_zero 0
    rw [map_zero, sub_zero] at h4 h5
    rw [h4, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, mul_eq_zero, or_iff_right (pow_ne_zero _ h0),
      ← Q.X_mul_divX_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at h3
    obtain ⟨A, hA⟩ := (Algebra.adjoin_range_eq_range_aeval base_field x).le (Q.coeff 0).2
    obtain ⟨E, hE⟩ : Q.divX.eval₂ (algebraMap _ L) (aeval w P) ∈ (aeval (R := base_field) (Sum.elim x w)).range := by
      rw [Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun j _ => mul_mem ?_ (pow_mem ((AlgHom.mem_range _).2 ⟨rename Sum.inr P,
        aeval_rename Sum.inr (Sum.elim x w) P⟩) _)
      obtain ⟨A, hA⟩ := (Algebra.adjoin_range_eq_range_aeval base_field x).le (Q.divX.coeff j).2
      exact ⟨rename Sum.inl A, (aeval_rename Sum.inl (Sum.elim x w) A).trans hA⟩
    have abv_100 : rename Sum.inr P * E + rename Sum.inl A ∈ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x w) := by
      rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_add, map_mul, aeval_rename, aeval_rename, ← h3]
      exact congrArg₂ (· + ·) (congrArg _ hE) hA
    obtain ⟨j, hj⟩ : ∃ j, homogeneousComponent j A ∉ eval_eq_zero_of_mapped_theta_vanishing base_field x := by
      by_contra h
      push Not at h
      have : A ∈ eval_eq_zero_of_mapped_theta_vanishing base_field x := sum_homogeneousComponent A ▸ sum_mem fun j _ => h j
      exact h5 (Polynomial.X_dvd_iff.2 (Subtype.ext (hA.symm.trans this)))
    refine ⟨j, _, homogeneousComponent_isHomogeneous j A, hj, fun z hz h => aeval_homogeneous_component_eq_zero_2 (L := base_field) (fun e he => ?_) j⟩
    obtain ⟨s, h7, h_loc_9582⟩ := hs e he
    have h_loc_102 := annihilator_le_of_evaluation (hpr z hz) s
      (Sum.elim (fun i => C e * X (.inl i)) fun j => C (e ^ (r + 1)) * X (.inr j)) (by
        rintro (i | j)
        · simpa using h7 i
        · simpa using h_loc_9582 j) abv_100
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_add, map_mul, aeval_rename, aeval_rename] at h_loc_102
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, map_mul, algHom_C, aeval_X] at h_loc_102
    rwa [aeval_smul_of_homogeneous hP, show aeval z P = 0 from h, mul_zero, zero_mul, zero_add] at h_loc_102

end
end ValuedFieldExtensions_6.lie_subspace_compatible
