module
public import P.BoundedProjectiveMap_M62262

@[expose] public section

noncomputable section

namespace Corollaries_1

open MvPolynomial ProjectiveLineMap FinitePredicates

section DifferentialExactness
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def restrict_to_line (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem eval_restrict_to_line (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (restrict_to_line G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [restrict_to_line, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem restrict_to_line_degree_and_coeff {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (restrict_to_line G u v).natDegree ≤ n ∧ (restrict_to_line G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : restrict_to_line G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [restrict_to_line]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end DifferentialExactness

section Points
variable {K : Type} [Field K]

open Classical in
private def extend_coordinates_one (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def projective_line_repr : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem projective_line_repr_ne_zero (p : Option K) : projective_line_repr p ≠ 0 := by
  intro h
  cases p
  · simpa [projective_line_repr] using congrFun h 0
  · simpa [projective_line_repr] using congrFun h 1

private theorem extend_coordinates_projective_line_repr (p : Option K) : extend_coordinates_one (projective_line_repr p) = p := by
  cases p <;> simp [extend_coordinates_one, projective_line_repr]

private theorem extend_coordinates_one_smul {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    extend_coordinates_one (c • x) = extend_coordinates_one x := by
  by_cases h : x 1 = 0 <;> simp [extend_coordinates_one, h, hc, mul_div_mul_left]

private theorem exists_smul_projective_repr_1 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • projective_line_repr (extend_coordinates_one x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [extend_coordinates_one, projective_line_repr, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [extend_coordinates_one, projective_line_repr, h1, mul_div_cancel₀ _ h1]
    · simp [extend_coordinates_one, projective_line_repr, h1]

private theorem pair_det_eq_zero_iff (p q : Option K) :
    pair_determinant (projective_line_repr p) (projective_line_repr q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [pair_determinant, projective_line_repr, sub_eq_zero]

private theorem projective_eq_iff_det_eq_zero {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    extend_coordinates_one x = extend_coordinates_one y ↔ pair_determinant x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := exists_smul_projective_repr_1 hx
  obtain ⟨b, hb, hyb⟩ := exists_smul_projective_repr_1 hy
  have : pair_determinant x y = a * b * pair_determinant (projective_line_repr (extend_coordinates_one x))
      (projective_line_repr (extend_coordinates_one y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [pair_determinant, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, pair_det_eq_zero_iff]
  simp [ha, hb]

private theorem extend_coordinates_eq_some_iff {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    extend_coordinates_one x = some b ↔ x 0 = b * x 1 := by
  have h := projective_eq_iff_det_eq_zero hx (projective_line_repr_ne_zero (some b))
  rw [extend_coordinates_projective_line_repr] at h
  rw [h, pair_determinant, sub_eq_zero]
  simp [projective_line_repr, mul_comm]

end Points

namespace ProjectiveLineMap
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d)

private theorem algebraic_pair_transform_ne_zero {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.algebraic_pair_transform x ≠ 0 :=
  fun h => hx (f.polynomial_system_1 x fun e => congrFun h e)

private theorem algebraic_pair_transform_smul (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.algebraic_pair_transform (c • x) = c ^ d • f.algebraic_pair_transform x := by
  funext e
  exact ridout_form_condition.aeval_smul_of_is_homogeneous (f.homogeneous e) c x

private def map_affine_weierstrass_point (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  extend_coordinates_one (f.algebraic_pair_transform (projective_line_repr p))

private theorem extend_coordinates_transform {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    extend_coordinates_one (f.algebraic_pair_transform x) = f.map_affine_weierstrass_point (extend_coordinates_one x) := by
  obtain ⟨c, hc, hxc⟩ := exists_smul_projective_repr_1 hx
  conv_lhs => rw [hxc, algebraic_pair_transform_smul, extend_coordinates_one_smul (pow_ne_zero d hc)]
  rfl

private theorem extend_coordinates_iterate {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    extend_coordinates_one (f.algebraic_pair_transform^[i] x) = f.map_affine_weierstrass_point^[i] (extend_coordinates_one x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.extend_coordinates_transform (iterate_algebraic_pair_transform_ne_zero f i hx), ih]

private theorem projective_image_eq_iff_det_eq_zero {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.map_affine_weierstrass_point (extend_coordinates_one x) = y ↔ pair_determinant (f.algebraic_pair_transform x) (projective_line_repr y) = 0 := by
  rw [← f.extend_coordinates_transform hx, ← projective_eq_iff_det_eq_zero (f.algebraic_pair_transform_ne_zero hx)
    (projective_line_repr_ne_zero y), extend_coordinates_projective_line_repr]

private def specialize_coefficients_1 (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * restrict_to_line (f.form 0) u v - Polynomial.C (w 0) * restrict_to_line (f.form 1) u v

private theorem eval_pair_determinant_polynomial (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.specialize_coefficients_1 w u v).eval t = pair_determinant (f.algebraic_pair_transform (u + t • v)) w := by
  simp only [specialize_coefficients_1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    eval_restrict_to_line, pair_determinant, algebraic_pair_transform]
  ring

private theorem coeff_specialized_form (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.specialize_coefficients_1 w u v).coeff k =
      w 1 * (restrict_to_line (f.form 0) u v).coeff k - w 0 * (restrict_to_line (f.form 1) u v).coeff k := by
  simp [specialize_coefficients_1]

private theorem nat_degree_specialize_eq {w u v : Fin 2 → AlgebraicClosure F}
    (h : pair_determinant (f.algebraic_pair_transform v) w ≠ 0) : (f.specialize_coefficients_1 w u v).natDegree = d := by
  have h0 := restrict_to_line_degree_and_coeff (f.homogeneous 0) u v
  have h1 := restrict_to_line_degree_and_coeff (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [coeff_specialized_form, h0.2, h1.2]
    convert h using 1
    simp only [pair_determinant, algebraic_pair_transform]
    ring

private theorem surjective_map_affine_point (hd : d ≠ 0) : Function.Surjective f.map_affine_weierstrass_point := by
  intro y
  have hw := projective_line_repr_ne_zero y
  have hn := projective_line_repr_ne_zero (none : Option (AlgebraicClosure F))
  by_cases h : pair_determinant (f.algebraic_pair_transform (projective_line_repr none)) (projective_line_repr y) = 0
  · refine ⟨none, ?_⟩
    rw [← extend_coordinates_projective_line_repr (none : Option (AlgebraicClosure F))]
    exact (f.projective_image_eq_iff_det_eq_zero hn y).2 h
  · have exists_weighted_homogeneous_monic_relation := f.nat_degree_specialize_eq (u := projective_line_repr (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.specialize_coefficients_1 (projective_line_repr y) (projective_line_repr (some 0)) (projective_line_repr none)) (by
        intro h0
        exact hd (exists_weighted_homogeneous_monic_relation.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have wed_100 : projective_line_repr (some 0) + t • projective_line_repr none = projective_line_repr (some t) := by
      funext e; fin_cases e <;> simp [projective_line_repr]
    rw [Polynomial.IsRoot, eval_pair_determinant_polynomial, wed_100] at ht
    rw [← extend_coordinates_projective_line_repr (some t)]
    exact (f.projective_image_eq_iff_det_eq_zero (projective_line_repr_ne_zero _) y).2 ht

end ProjectiveLineMap

namespace ProjectiveLineMap
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d)

private theorem eq_linear_pow_of_unique_root {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem no_three_distinct_exceptional_points [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : point_condition f.map_affine_weierstrass_point y₁)
    (h₂ : point_condition f.map_affine_weierstrass_point y₂) (h₃ : point_condition f.map_affine_weierstrass_point y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.surjective_map_affine_point (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.surjective_map_affine_point (by omega) y₂
  set u := projective_line_repr x₁
  set v := projective_line_repr x₂
  have huv : pair_determinant u v ≠ 0 := by
    rw [Ne, pair_det_eq_zero_iff]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have dif_105 : ∀ t s : AlgebraicClosure F,
      pair_determinant (u + t • v) (u + s • v) = (s - t) * pair_determinant u v :=
    fun t s => by simp only [pair_determinant, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_loc_17868 : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := dif_105 t (t + 1)
    rw [h] at this
    simpa [pair_determinant] using this.symm
  have scaled_root_bound : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.specialize_coefficients_1 (projective_line_repr y) u v).eval t = 0 ↔ f.map_affine_weierstrass_point (extend_coordinates_one (u + t • v)) = y := by
    intro y t
    rw [eval_pair_determinant_polynomial, f.projective_image_eq_iff_det_eq_zero (h_loc_17868 t)]
  have bounded_field_representation_one : ∀ y, point_condition f.map_affine_weierstrass_point y → ∀ t s : AlgebraicClosure F,
      (f.specialize_coefficients_1 (projective_line_repr y) u v).eval t = 0 → (f.specialize_coefficients_1 (projective_line_repr y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (projective_eq_iff_det_eq_zero (h_loc_17868 t) (h_loc_17868 s)).1
      (hy _ _ ((scaled_root_bound y t).1 ht) ((scaled_root_bound y s).1 hs))
    rw [dif_105] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.map_affine_weierstrass_point x₂ ≠ y → pair_determinant (f.algebraic_pair_transform v) (projective_line_repr y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← extend_coordinates_projective_line_repr x₂]
    exact (f.projective_image_eq_iff_det_eq_zero (projective_line_repr_ne_zero x₂) y).2 h
  have hu : ∀ y, (f.specialize_coefficients_1 (projective_line_repr y) u v).eval 0 = 0 ↔ f.map_affine_weierstrass_point x₁ = y := by
    intro y
    rw [scaled_root_bound, zero_smul, add_zero, extend_coordinates_projective_line_repr]
  have c₁ : (f.specialize_coefficients_1 (projective_line_repr y₁) u v).coeff 1 = 0 := by
    have hq := eq_linear_pow_of_unique_root (fun t ht => bounded_field_representation_one y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.nat_degree_specialize_eq (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.specialize_coefficients_1 (projective_line_repr y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.specialize_coefficients_1 (projective_line_repr y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((scaled_root_bound y₂ t).1 ht) hx₂
    rw [← extend_coordinates_projective_line_repr x₂, projective_eq_iff_det_eq_zero (h_loc_17868 t) (projective_line_repr_ne_zero x₂)] at h2
    apply huv
    rw [← h2]
    simp only [pair_determinant, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have h_loc_2844 := f.nat_degree_specialize_eq (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have h_ne_zero_406 : f.specialize_coefficients_1 (projective_line_repr y₃) u v ≠ 0 := fun h => by
    simp [h] at h_loc_2844; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.specialize_coefficients_1 (projective_line_repr y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (h_loc_2844.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have h_le_4907 : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.specialize_coefficients_1 (projective_line_repr y₃) u v).coeff 1 =
      (f.specialize_coefficients_1 (projective_line_repr y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := eq_linear_pow_of_unique_root (fun t ht => bounded_field_representation_one y₃ h₃ τ t hτ ht)
    rw [h_loc_2844, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.specialize_coefficients_1 (projective_line_repr y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_406)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 h_le_4907)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      pair_determinant (projective_line_repr y₂) (projective_line_repr y₃) * (f.specialize_coefficients_1 (projective_line_repr y₁) u v).coeff 1 +
      pair_determinant (projective_line_repr y₃) (projective_line_repr y₁) * (f.specialize_coefficients_1 (projective_line_repr y₂) u v).coeff 1 +
      pair_determinant (projective_line_repr y₁) (projective_line_repr y₂) * (f.specialize_coefficients_1 (projective_line_repr y₃) u v).coeff 1 =
        0 := by
    simp only [coeff_specialized_form, pair_determinant]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, pair_det_eq_zero_iff]; exact h12) c₃' hrel

end ProjectiveLineMap

namespace ProjectiveLineMap
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d)

private theorem eval_eq_zero_iff_iterate_eq (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β s)) = 0 ↔
      f.map_affine_weierstrass_point^[s] (some t) = some (algebraMap F _ β) := by
  have wed_100 : projective_line_repr (some t) ≠ 0 := projective_line_repr_ne_zero _
  rw [aeval_reindexed_coordinate, ← extend_coordinates_projective_line_repr (some t), ← f.extend_coordinates_iterate wed_100,
    extend_coordinates_eq_some_iff (iterate_algebraic_pair_transform_ne_zero f s wed_100), ← aeval_iterate_forms f]
  simp [binary_auxiliary_polynomial_1, projective_line_repr, sub_eq_zero]

end ProjectiveLineMap

private theorem coprime_of_distinct_minpolys {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace NumberFieldPolynomials_4

theorem number_field_integral_map_criterion : dedekind_integrality_condition_31 := by
  intro h_loc_13319 F _ _ d f β hd h_le_8549
  classical
  have h_loc_24339 : ∃ γ, f.map_affine_weierstrass_point^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, h_ne_zero_669, hγ, eva_108⟩ := h_le_8549
    refine ⟨extend_coordinates_one γ, ?_, ?_⟩
    · rw [← f.extend_coordinates_iterate h_ne_zero_669,
        extend_coordinates_eq_some_iff (iterate_algebraic_pair_transform_ne_zero f 2 h_ne_zero_669)]
      exact hγ
    · rwa [Ne, extend_coordinates_eq_some_iff h_ne_zero_669]
  obtain ⟨i, hi, S, hS, hcard⟩ := h_loc_13319 _ f.map_affine_weierstrass_point _ (f.surjective_map_affine_point (by omega))
    (fun _ _ _ => f.no_three_distinct_exceptional_points hd) h_loc_24339 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, index_admissible_1 f.map_affine_weierstrass_point (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have scaled_root_bound : ∀ t ∈ T, Polynomial.aeval t (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i)) = 0 :=
    fun t ht => (f.eval_eq_zero_iff_iterate_eq β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' eva_108
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact coprime_of_distinct_minpolys (hint t) (hint t') eva_108
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' eva_108 => hcop hq hq' eva_108) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (scaled_root_bound t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.eval_eq_zero_iff_iterate_eq β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end NumberFieldPolynomials_4

end Corollaries_1
