module

public import P.IsEtalePolynomialPresentation_M20256

namespace Corollaries_1

open Polynomial WeierstrassCurve

section h_arg_13728

variable {k : Type} [Field k]

private noncomputable def ternary_quadratic_eval {B : Type} [CommRing B] [Algebra k B]
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → B) : B :=
  ∑ i, ∑ j, algebraMap k B (a i j) * v i * v j

private def weierstrass_cubic_coefficients (W : WeierstrassCurve k) : Fin 3 → Fin 3 → Fin 3 → k :=
  ![![![1, 0, -W.b₄], ![0, 0, -W.b₆], ![0, 0, -W.b₈]],
    ![![0, 0, W.b₂], ![2, 0, W.b₄], ![0, 0, W.b₆]],
    ![![0, 0, -4], ![0, 1, 0], ![0, 0, 0]]]

private lemma eval_add_sub_map_eq_quadratic {B : Type} [CommRing B] [Algebra k B]
    (W : WeierstrassCurve k) (v : Fin 3 → B) (i : Fin 3) :
    (addSubMap (W.baseChange B) i).eval v = ternary_quadratic_eval (weierstrass_cubic_coefficients W i) v := by
  fin_cases i <;>
    simp [addSubMap, ternary_quadratic_eval, weierstrass_cubic_coefficients, Fin.sum_univ_three, baseChange, map_ofNat] <;>
    ring

private lemma add_sub_map_eval_eq_quadratic (W : WeierstrassCurve k) (v : Fin 3 → k) (i : Fin 3) :
    (addSubMap W i).eval v = ternary_quadratic_eval (weierstrass_cubic_coefficients W i) v := by
  fin_cases i <;> simp [addSubMap, ternary_quadratic_eval, weierstrass_cubic_coefficients, Fin.sum_univ_three] <;> ring

private lemma quadratic_eval_smul {B : Type} [CommRing B] [Algebra k B] (a : Fin 3 → Fin 3 → k)
    (c : B) (v : Fin 3 → B) : ternary_quadratic_eval a (fun i => c * v i) = c ^ 2 * ternary_quadratic_eval a v := by
  simp only [ternary_quadratic_eval, Fin.sum_univ_three]
  ring

private lemma aeval_ternary_quadratic {B : Type} [CommRing B] [Algebra k B] (ξ : B)
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → k[X]) :
    aeval ξ (ternary_quadratic_eval a v) = ternary_quadratic_eval a (fun i => aeval ξ (v i)) := by
  simp [ternary_quadratic_eval, map_sum, map_mul]

private lemma nat_degree_ternary_quadratic_le {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (wed_100 : ∀ i, (v i).natDegree ≤ d) : (ternary_quadratic_eval a v).natDegree ≤ d + d := by
  unfold ternary_quadratic_eval
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [Polynomial.algebraMap_eq]
  exact natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (wed_100 i)) (wed_100 j)

private lemma top_coeff_ternary_quadratic {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (wed_100 : ∀ i, (v i).natDegree ≤ d) :
    (ternary_quadratic_eval a v).coeff (d + d) = ternary_quadratic_eval a (fun i => (v i).coeff d) := by
  unfold ternary_quadratic_eval
  simp only [finsetSum_coeff, Polynomial.algebraMap_eq, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_C_mul_le _ _).trans (wed_100 i)) (wed_100 j),
    coeff_C_mul]

private noncomputable def polynomial_triple_degree (v : Fin 3 → k[X]) : ℕ :=
  max (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree

private lemma nat_degree_le_max (v : Fin 3 → k[X]) (i : Fin 3) :
    (v i).natDegree ≤ polynomial_triple_degree v := by
  fin_cases i <;> simp [polynomial_triple_degree]

private lemma triple_degree_eq_of_coeff_ne_zero {v : Fin 3 → k[X]} {d : ℕ} (hle : ∀ i, (v i).natDegree ≤ d)
    (eva_108 : ∃ i, (v i).coeff d ≠ 0) : polynomial_triple_degree v = d := by
  refine le_antisymm (max_le (max_le (hle 0) (hle 1)) (hle 2)) ?_
  obtain ⟨i, hi⟩ := eva_108
  exact (le_natDegree_of_ne_zero hi).trans (nat_degree_le_max v i)

private lemma exists_nonzero_top_coeff {v : Fin 3 → k[X]} (wed_100 : v ≠ 0) :
    ∃ i, (v i).coeff (polynomial_triple_degree v) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (v i).natDegree = polynomial_triple_degree v := by
    unfold polynomial_triple_degree
    rcases max_choice (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree with h | h <;>
      rw [h]
    · rcases max_choice (v 0).natDegree (v 1).natDegree with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · exact ⟨2, rfl⟩
  by_cases h0 : v i = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp wed_100
    simp only [Pi.zero_apply] at hj
    have hd : polynomial_triple_degree v = 0 := by rw [← hi, h0, natDegree_zero]
    have hj0 : (v j).natDegree = 0 := Nat.le_zero.mp (hd ▸ nat_degree_le_max v j)
    refine ⟨j, ?_⟩
    have h := leadingCoeff_ne_zero.mpr hj
    rwa [leadingCoeff, hj0, ← hd] at h
  · refine ⟨i, ?_⟩
    have h := leadingCoeff_ne_zero.mpr h0
    rwa [leadingCoeff, hi] at h

private lemma coeff_max_degree_ne_zero_of_coprime {N D : k[X]} (h : IsCoprime N D) :
    N.coeff (max N.natDegree D.natDegree) ≠ 0 ∨ D.coeff (max N.natDegree D.natDegree) ≠ 0 := by
  have wed_100 : (![N, D, 0] : Fin 3 → k[X]) ≠ 0 := by
    intro hz
    have hN : N = 0 := congrFun hz 0
    have hD : D = 0 := congrFun hz 1
    rw [hN, hD] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨i, hi⟩ := exists_nonzero_top_coeff wed_100
  have exists_weighted_homogeneous_monic_relation : polynomial_triple_degree ![N, D, 0] = max N.natDegree D.natDegree := by simp [polynomial_triple_degree]
  rw [exists_weighted_homogeneous_monic_relation] at hi
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd (by simp) hi

private def projective_pair_coordinates {B : Type} [CommRing B] (N D N' D' : B) : Fin 3 → B :=
  ![N * N', N * D' + D * N', D * D']

private lemma coprime_pair_products_span_top {N D N' D' : k[X]} (h : IsCoprime N D) (h' : IsCoprime N' D') :
    Ideal.span (Set.range (projective_pair_coordinates N D N' D')) = ⊤ := by
  set I := Ideal.span (Set.range (projective_pair_coordinates N D N' D'))
  have h0 : N * N' ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h1 : N * D' + D * N' ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have h2 : D * D' ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have r1 : N * D' ∈ I.radical := ⟨2, by
    rw [show (N * D') ^ 2 = N * D' * (N * D' + D * N') - D * D' * (N * N') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h0)⟩
  have r2 : D * N' ∈ I.radical := ⟨2, by
    rw [show (D * N') ^ 2 = D * N' * (N * D' + D * N') - N * N' * (D * D') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)⟩
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, e, hce⟩ := h'
  have one : (1 : k[X]) ∈ I.radical := by
    rw [show (1 : k[X]) = a * c * (N * N') + a * e * (N * D') + b * c * (D * N') +
        b * e * (D * D') by linear_combination (-(c * N' + e * D')) * hab - hce]
    exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.le_radical h0))
      (Ideal.mul_mem_left _ _ r1)) (Ideal.mul_mem_left _ _ r2))
      (Ideal.mul_mem_left _ _ (Ideal.le_radical h2))
  exact Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr one)

private lemma pair_product_degree_eq_add {N D N' D' : k[X]} (h : IsCoprime N D)
    (h' : IsCoprime N' D') : polynomial_triple_degree (projective_pair_coordinates N D N' D') =
      max N.natDegree D.natDegree + max N'.natDegree D'.natDegree := by
  set d := max N.natDegree D.natDegree
  set d' := max N'.natDegree D'.natDegree
  have hN : N.natDegree ≤ d := le_max_left _ _
  have hD : D.natDegree ≤ d := le_max_right _ _
  have hN' : N'.natDegree ≤ d' := le_max_left _ _
  have hD' : D'.natDegree ≤ d' := le_max_right _ _
  apply triple_degree_eq_of_coeff_ne_zero
  · intro i
    fin_cases i
    · exact natDegree_mul_le_of_le hN hN'
    · exact (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le_of_le hN hD') (natDegree_mul_le_of_le hD hN'))
    · exact natDegree_mul_le_of_le hD hD'
  · by_contra H
    push Not at H
    have e0 := H 0
    have e1 := H 1
    have e2 := H 2
    simp only [projective_pair_coordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, coeff_add, coeff_mul_add_eq_of_natDegree_le hN hN',
      coeff_mul_add_eq_of_natDegree_le hN hD', coeff_mul_add_eq_of_natDegree_le hD hN',
      coeff_mul_add_eq_of_natDegree_le hD hD'] at e0 e1 e2
    rcases coeff_max_degree_ne_zero_of_coprime h with hn | hn <;> rcases coeff_max_degree_ne_zero_of_coprime h' with hn' | hn'
    · exact mul_ne_zero hn hn' e0
    · have : N'.coeff d' = 0 := (mul_eq_zero.mp e0).resolve_left hn
      rw [this, mul_zero, add_zero] at e1
      exact mul_ne_zero hn hn' e1
    · have : N.coeff d = 0 := (mul_eq_zero.mp e0).resolve_right hn'
      rw [this, zero_mul, zero_add] at e1
      exact mul_ne_zero hn hn' e1
    · exact mul_ne_zero hn hn' e2

private lemma span_add_sub_quadratics_eq_top {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : Ideal.span (Set.range T) = ⊤) :
    Ideal.span (Set.range fun i => ternary_quadratic_eval (weierstrass_cubic_coefficients W i) T) = ⊤ := by
  set J := Ideal.span (Set.range fun i => ternary_quadratic_eval (weierstrass_cubic_coefficients W i) T)
  have : (W.baseChange k[X]).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have ten_101 : ∀ i, T i ^ 4 ∈ J := by
    intro i
    rw [← addSubMapCoeff_condition (W.baseChange k[X]) T i]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    rw [eval_add_sub_map_eq_quadratic]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hle : ⊤ ≤ J.radical := hT ▸ Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨4, ten_101 i⟩)
  exact Ideal.radical_eq_top.mp (top_le_iff.mp hle)

private lemma degree_add_sub_quadratics_eq_double {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : T ≠ 0) :
    polynomial_triple_degree (fun i => ternary_quadratic_eval (weierstrass_cubic_coefficients W i) T) = 2 * polynomial_triple_degree T := by
  have hle : ∀ i, (T i).natDegree ≤ polynomial_triple_degree T := nat_degree_le_max T
  rw [two_mul]
  refine triple_degree_eq_of_coeff_ne_zero (fun i => nat_degree_ternary_quadratic_le hle) ?_
  have htop : (fun i => (T i).coeff (polynomial_triple_degree T)) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_nonzero_top_coeff hT
    exact fun h => hi (congrFun h i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (addSubMap_ne_zero W htop)
  refine ⟨i, ?_⟩
  rw [top_coeff_ternary_quadratic hle, ← add_sub_map_eval_eq_quadratic]
  simpa using hi

private lemma degree_eq_of_proportional_triples {A S : Fin 3 → k[X]} (hA : Ideal.span (Set.range A) = ⊤)
    (hS : Ideal.span (Set.range S) = ⊤) (h : ∀ i j, A i * S j = A j * S i) :
    polynomial_triple_degree A = polynomial_triple_degree S := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hS ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range S))
  obtain ⟨e, he⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hA ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range A))
  have hA' : ∀ i, A i = (∑ j, c j * A j) * S i := by
    intro i
    calc A i = A i * ∑ j, c j * S j := by rw [hc, mul_one]
      _ = (∑ j, c j * A j) * S i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show A i * (c j * S j) = c j * (A i * S j) by ring, h i j]
        ring
  have hS' : ∀ i, S i = (∑ j, e j * S j) * A i := by
    intro i
    calc S i = S i * ∑ j, e j * A j := by rw [he, mul_one]
      _ = (∑ j, e j * S j) * A i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show S i * (e j * A j) = e j * (A j * S i) by ring, ← h i j]
        ring
  obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
    by_contra H
    push Not at H
    simp [H] at he
  have hlm : (∑ j, c j * A j) * (∑ j, e j * S j) = 1 := by
    refine mul_right_cancel₀ hi ?_
    rw [one_mul, mul_assoc, ← hS' i, ← hA' i]
  obtain ⟨r, hr, h_loc_14562⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hlm)
  have exists_weighted_homogeneous_monic_relation : ∀ i, (A i).natDegree = (S i).natDegree := by
    intro i
    rw [hA' i, ← h_loc_14562, natDegree_C_mul hr.ne_zero]
  simp only [polynomial_triple_degree, exists_weighted_homogeneous_monic_relation]

private lemma exists_scalar_eval_coordinates {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} (hξ : Transcendental k ξ) {Q : (W.baseChange K).toAffine.Point} {N D : k[X]}
    (h : point_specialization_condition_1 ξ Q N D) :
    ∃ c : K, c ≠ 0 ∧ aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1 := by
  obtain ⟨hcop, heq⟩ := h
  have hinj := transcendental_iff_injective.mp hξ
  have h_loc_9999 : ¬ (N = 0 ∧ D = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hcop
  cases Q with
  | zero =>
    simp [Affine.Point.xRep] at heq
    have hD : D = 0 := hinj (by simpa using heq)
    refine ⟨aeval ξ N, fun hN => h_loc_9999 ⟨hinj (by simpa using hN), hD⟩, ?_, ?_⟩ <;>
      simp [Affine.Point.xRep, heq]
  | some hxy =>
    simp [Affine.Point.xRep] at heq
    refine ⟨aeval ξ D, fun hD => h_loc_9999 ⟨hinj ?_, hinj (by simpa using hD)⟩, ?_, ?_⟩
    · simp [← heq, hD]
    · simp [Affine.Point.xRep, ← heq, mul_comm]
    · simp [Affine.Point.xRep]

private lemma aeval_pair_product_coordinates {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} {Q R : (W.baseChange K).toAffine.Point} {N D N' D' : k[X]} {c c' : K}
    (hQ : aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1)
    (hR : aeval ξ N' = c' * R.xRep 0 ∧ aeval ξ D' = c' * R.xRep 1) (i : Fin 3) :
    aeval ξ (projective_pair_coordinates N D N' D' i) = c * c' * Q.sym2x R i := by
  fin_cases i <;>
    simp [projective_pair_coordinates, Affine.Point.sym2x_eq, hQ.1, hQ.2, hR.1, hR.2] <;> ring

end h_arg_13728

public theorem weierstrass_polynomial_identity_5 : integral_curve_condition_1 := by
  intro k K _ _ _ W hΔ ξ hξ Q R N D h0 h1 h2 h3
  classical
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨c0, hc0, e0⟩ := exists_scalar_eval_coordinates hξ h0
  obtain ⟨c1, hc1, e1⟩ := exists_scalar_eval_coordinates hξ h1
  obtain ⟨c2, nor_101, e2⟩ := exists_scalar_eval_coordinates hξ h2
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3, spe_100⟩ := exists_scalar_eval_coordinates hξ h3
  obtain ⟨t, -, polynomial_criterion_of_level_bounds⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x Q R
  set T := projective_pair_coordinates (N 0) (D 0) (N 1) (D 1)
  set S := projective_pair_coordinates (N 2) (D 2) (N 3) (D 3)
  have hlo_102 : ∀ i, aeval ξ (ternary_quadratic_eval (weierstrass_cubic_coefficients W i) T) =
      (c0 * c1) ^ 2 * t * (c2 * curve_point_vanishing_of_fiber_hypotheses)⁻¹ * aeval ξ (S i) := by
    intro i
    have hi : (addSubMap (W.baseChange K) i).eval (Q.sym2x R) =
        t * (Q + R).sym2x (Q - R) i := by
      have := congrFun polynomial_criterion_of_level_bounds i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [aeval_ternary_quadratic, funext (aeval_pair_product_coordinates e0 e1), quadratic_eval_smul,
      ← eval_add_sub_map_eq_quadratic, hi, aeval_pair_product_coordinates e2 spe_100]
    field_simp
  have h_loc_4251 : ∀ i j, ternary_quadratic_eval (weierstrass_cubic_coefficients W i) T * S j =
      ternary_quadratic_eval (weierstrass_cubic_coefficients W j) T * S i := by
    intro i j
    apply transcendental_iff_injective.mp hξ
    simp only [map_mul, hlo_102]
    ring
  have h_loc_7270 : Ideal.span (Set.range T) = ⊤ := coprime_pair_products_span_top h0.1 h1.1
  have adj_101 : T ≠ 0 := by
    intro hz
    rw [hz] at h_loc_7270
    simp at h_loc_7270
  have exists_weighted_homogeneous_monic_relation := degree_eq_of_proportional_triples (span_add_sub_quadratics_eq_top (W := W) h_loc_7270)
    (coprime_pair_products_span_top h2.1 h3.1) h_loc_4251
  rw [degree_add_sub_quadratics_eq_double adj_101, pair_product_degree_eq_add h0.1 h1.1,
    pair_product_degree_eq_add h2.1 h3.1] at exists_weighted_homogeneous_monic_relation
  omega

end Corollaries_1
