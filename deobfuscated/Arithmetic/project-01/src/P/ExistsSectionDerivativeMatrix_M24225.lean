import P.IsIntegralOfPrimeLocalTests_M07877
import P.FieldValuedPoint_M53298
import P.IntermediateFieldRelationTheorem_M99042
import P.IntermediateFieldIntegerCondition_M07006
import P.FieldRingProperty_M50798
import P.PolynomialRelationBound_M12028
import P.PartialDerivativePolynomialProperty_M80639

namespace E291425.SmoothCenterResolutionWithNormalizedGap
open MvPolynomial NumberField Height w_arith.V Corollaries_1.IntermediateFieldDerivations
noncomputable section

theorem cone_condition_of_prime_windows {R K F : Type} [CommRing R] [Field K] [Field F] (ψ : R →+* K) (ev : R →+* F)
    (h : ∀ p, ψ p = 0 → ev p = 0) :
    ∃ z : FieldValuedPoint K F, ∀ u a b, ev b ≠ 0 → u * ψ b = ψ a → u ∈ z.A ∧ z.val u = ev a / ev b := by
  let A : Subring K :=
    { carrier := {u | ∃ a b, ev b ≠ 0 ∧ u * ψ b = ψ a}
      mul_mem' := by
        rintro u u' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
        exact ⟨a * a', b * b', by simp [hb, hb'], by rw [map_mul, map_mul, ← e, ← e']; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro u u' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
        exact ⟨a * b' + a' * b, b * b', by simp [hb, hb'], by simp only [map_mul, map_add, ← e, ← e']; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro u ⟨a, b, hb, e⟩
        exact ⟨-a, b, hb, by rw [map_neg, ← e, neg_mul]⟩ }
  choose n d hd hn using fun u : A => u.2
  have key : ∀ (u : A) a b, ev b ≠ 0 → u * ψ b = ψ a → ev (n u) / ev (d u) = ev a / ev b := fun u a b hb e => by
    have := h (n u * b - a * d u) (by rw [map_sub, map_mul, map_mul, ← e, ← hn]; ring)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact (div_eq_div_iff (hd u) hb).2 this
  let φ : A →+* F :=
    { toFun := fun u => ev (n u) / ev (d u)
      map_one' := (key 1 1 1 (by simp) (by simp)).trans (by simp)
      map_zero' := (key 0 0 1 (by simp) (by simp)).trans (by simp)
      map_mul' := fun u u' => (key _ (n u * n u') (d u * d u') (by simp [hd]) (by
        rw [map_mul, map_mul, ← hn, ← hn, Subring.coe_mul]; ring)).trans (by rw [map_mul, map_mul, div_mul_div_comm])
      map_add' := fun u u' => (key _ (n u * d u' + d u * n u') (d u * d u') (by simp [hd]) (by
        simp only [map_mul, map_add, ← hn, Subring.coe_add]; ring)).trans (by
        rw [div_add_div _ _ (hd u) (hd u'), map_add, map_mul, map_mul, map_mul]) }
  refine ⟨⟨A, φ⟩, fun u a b hb e => ?_⟩
  have hu : u ∈ A := ⟨a, b, hb, e⟩
  exact ⟨hu, (dif_pos hu).trans (key ⟨u, hu⟩ a b hb e)⟩

theorem exists_auxiliary_of_orbit_approximation (b : GeneratedDegreeBound ℚ 2) {L : Type} [CommRing L] [Algebra ℚ L] {y : Fin 3 → L} (hy : y 0 = 1)
    (h : aeval y b ≠ 0) : ∃ b' : GeneratedDegreeBound ℚ 2, CommonFormallyEtaleHypersurfaceChart b' ∧
      ∀ (L : Type) [CommRing L] [Algebra ℚ L] (x : Fin 3 → L), x 0 = 1 → aeval x b' = aeval x b := by
  have h1 : ∀ (L : Type) [CommRing L] [Algebra ℚ L] (x : Fin 3 → L), x 0 = 1 → aeval x (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * homogeneousComponent i b) = aeval x b := fun L _ _ x hx => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]
  refine ⟨_, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (m := b.totalDegree) (IsHomogeneous.sum _ _ _ fun i hi => ?_) fun h0 => h ?_).1, h1⟩
  · have := (isHomogeneous_X_pow (R := ℚ) (0 : Fin 3) (b.totalDegree - i)).mul (homogeneousComponent_isHomogeneous i b)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this
  · rw [← h1 L y hy, h0, map_zero]

def exists_section_derivative_matrix (p : Fin 2 → GeneratedDegreeBound ℚ 2) : GeneratedDegreeBound ℚ 2 := pderiv 1 (p 0) * pderiv 2 (p 1) - pderiv 2 (p 0) * pderiv 1 (p 1)

def eval_coordinate_pair {L : Type} [Field L] [Algebra ℚ L] (x : Fin 3 → L) (p : Fin 2 → GeneratedDegreeBound ℚ 2) : L :=
  aeval x (exists_section_derivative_matrix p) / aeval x (p 0 * p 1)

theorem exists_ternary_polynomial_nonvanishing (hV : admissible_error_bound Set.univ fun C L => C * (1 + L)) {B : Type} [Fintype B] (p : B → Fin 2 → GeneratedDegreeBound ℚ 2) :
    ∃ G : GeneratedDegreeBound ℚ 2, CommonFormallyEtaleHypersurfaceChart G ∧ ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, ∀ x : Fin 3 → F, x 0 = 1 →
      aeval x G ≠ 0 → ∀ (a : InfinitePlace F → B) (b : FinitePlace F → B), (∀ v, eval_coordinate_pair x (p (a v)) ≠ 0) →
        (∀ w, eval_coordinate_pair x (p (b w)) ≠ 0) →
          adelic_height (fun β => eval_coordinate_pair x (p β)) (fun β i => aeval x (p β i)) a b ≤ logHeight x + c := by
  classical
  obtain ⟨K, _, _, ψ, hψ⟩ := polynomial_relation_bound_5 2 ⊥ Ideal.isPrime_bot
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := partial_derivative_polynomial_property field_ring_property
    intermediate_field_integer_condition intermediate_field_relation_theorem K ψ hψ
  have hinj : ∀ q, ψ q = 0 → q = 0 := fun q h => Ideal.mem_bot.1 (hψ.1 ▸ h)
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, y = fun i => ψ (Fin.cons (α := fun _ => MvPolynomial (Fin 2) ℚ) 1 X i) := ⟨_, rfl⟩
  have frame_residual : y 0 = 1 := by simp [hy]
  have distinguished_filtration : ∀ j : Fin 2, y j.succ = ψ (X j) := fun j => by simp [hy]
  have h_loc_25116 : ∀ q, aeval y (rename Fin.succ q) = ψ q := fun q => by
    rw [aeval_rename, show y ∘ Fin.succ = fun j => ψ (X j) from funext distinguished_filtration, ← comp_aeval_apply, aeval_X_left_apply]
  have hD : ∀ (j : Fin 2) (q : GeneratedDegreeBound ℚ 2), aev_100 j (aeval y q) = aeval y (pderiv j.succ q) := fun j q => by
    induction q using MvPolynomial.induction_on with
    | C c => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
    | add q q' h h' => simp only [map_add, h, h']
    | mul_X q i h =>
      have : aev_100 j (y i) = aeval y (pderiv j.succ (X i : GeneratedDegreeBound ℚ 2)) := by
        cases i using Fin.cases with
        | zero => rw [frame_residual, Derivation.map_one_eq_zero, pderiv_X_of_ne (Fin.succ_ne_zero j).symm, map_zero]
        | succ i =>
          rw [distinguished_filtration, has_deriv_at_radial_eval]
          split_ifs with e
          · rw [e, pderiv_X_self, map_one]
          · rw [pderiv_X_of_ne fun e' => e (Fin.succ_injective _ e').symm, map_zero]
      simp only [map_mul, Derivation.leibniz, map_add, aeval_X, h, this, smul_eq_mul]
  let P : AbcStatement_1.Pair :=
    { K := K, M := 2, x := y, x_zero := frame_residual
      x_ne := Fin.cases (frame_residual ▸ one_ne_zero) fun j h => X_ne_zero j (hinj _ ((distinguished_filtration j).symm.trans h))
      integral_comparison_eq := eq_top_iff.2 ((intermediate_field_relation_theorem 2 ⊥ K ψ hψ).symm.le.trans
        (IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, distinguished_filtration j⟩)))
      n := 2, aev_100 := aev_100, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => isHomogeneous_one _ _
      proper := ⟨0, by rw [map_one]; exact one_ne_zero⟩ }
  have blo_104 : ∀ q : Fin 2 → GeneratedDegreeBound ℚ 2, P.der_117 (fun i => aeval y (q i)) = eval_coordinate_pair y q := fun q => by
    change (Matrix.of fun i j : Fin 2 => aev_100 j (aeval y (q i)) / aeval y (q i)).det = _
    simp only [Matrix.det_fin_two, Matrix.of_apply, hD, eval_coordinate_pair, exists_section_derivative_matrix, map_sub, map_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    ring
  have eva_108 : ∀ {L : Type} [Field L] [Algebra ℚ L] {x : Fin 3 → L} {q : Fin 2 → GeneratedDegreeBound ℚ 2}, eval_coordinate_pair x q ≠ 0 →
      ∀ i, aeval x (q i) ≠ 0 := fun h => by
    have := (div_ne_zero_iff.1 h).2
    rw [map_mul] at this
    exact Fin.forall_fin_two.2 (mul_ne_zero_iff.1 this)
  obtain ⟨G, hG⟩ := hV P {β // eval_coordinate_pair y (p β) ≠ 0} (fun β i => aeval y (p β i)) (fun β => eva_108 β.2)
    (fun β => (blo_104 _).symm ▸ β.2) 1 one_pos
  choose n d hd hn using hψ.2
  obtain ⟨G', hG', com_102⟩ := exists_auxiliary_of_orbit_approximation (∏ g ∈ G, rename Fin.succ (d g)) frame_residual (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun g _ => (h_loc_25116 _).symm ▸ hd g)
  refine ⟨G', hG', fun F _ _ => ?_⟩
  obtain ⟨c, hc⟩ := hG _ (Set.mem_univ (Module.finrank ℚ F))
  refine ⟨c * (1 + Real.log |(discr F : ℝ)|), fun x hx h_loc_22605 a b ha hb => ?_⟩
  have exists_det_difference_representation : ∀ q : GeneratedDegreeBound ℚ 2, aeval y q = 0 → aeval x q = 0 := fun q h => by
    have e : x = fun i => aeval (x ∘ Fin.succ) (Fin.cons (α := fun _ => MvPolynomial (Fin 2) ℚ) 1 X i) :=
      funext (Fin.cases (by simp [hx]) fun j => by simp)
    rw [hy, ← comp_aeval_apply] at h
    rw [e, ← comp_aeval_apply, hinj _ h, map_zero]
  obtain ⟨z, hz⟩ := cone_condition_of_prime_windows (aeval y : GeneratedDegreeBound ℚ 2 →ₐ[ℚ] K).toRingHom (aeval x : GeneratedDegreeBound ℚ 2 →ₐ[ℚ] F).toRingHom exists_det_difference_representation
  replace hz : ∀ u (a b : GeneratedDegreeBound ℚ 2), aeval x b ≠ 0 → u * aeval y b = aeval y a →
    u ∈ z.A ∧ z.val u = aeval x a / aeval x b := hz
  have coordinate_height_bound_one : ∀ q : GeneratedDegreeBound ℚ 2, aeval y q ∈ z.A ∧ z.val (aeval y q) = aeval x q := fun q => by
    simpa using hz (aeval y q) q 1
  have hgen : ∀ β, eval_coordinate_pair x (p β) ≠ 0 → eval_coordinate_pair y (p β) ≠ 0 := fun β h =>
    div_ne_zero (mt (exists_det_difference_representation _) (div_ne_zero_iff.1 h).1) (mt (exists_det_difference_representation _) (div_ne_zero_iff.1 h).2)
  have hzJ : ∀ β, eval_coordinate_pair x (p β) ≠ 0 → z.val (eval_coordinate_pair y (p β)) = eval_coordinate_pair x (p β) := fun β h =>
    (hz _ _ _ (div_ne_zero_iff.1 h).2 (div_mul_cancel₀ _ (div_ne_zero_iff.1 (hgen β h)).2)).2
  rw [com_102 F x hx, map_prod] at h_loc_22605
  have key := hc F rfl z (fun g hg => (hz g (rename Fin.succ (n g)) _ (Finset.prod_ne_zero_iff.1 h_loc_22605 g hg) (by
      rw [h_loc_25116, h_loc_25116]
      exact (eq_div_iff (hd g)).1 (hn g))).1)
    (fun q => by simpa using (coordinate_height_bound_one (C q)).1) (fun v => ⟨a v, hgen _ (ha v)⟩) fun w => ⟨b w, hgen _ (hb w)⟩
  have hx' : (fun i => z.val (P.x i)) = x := funext fun i => by simpa using (coordinate_height_bound_one (X i)).2
  rw [hx', one_mul] at key
  refine le_trans (le_of_eq ?_) key
  simp only [adelic_height, blo_104, hzJ _ (ha _), hzJ _ (hb _), (coordinate_height_bound_one _).2]
  congr!

end
end E291425.SmoothCenterResolutionWithNormalizedGap
