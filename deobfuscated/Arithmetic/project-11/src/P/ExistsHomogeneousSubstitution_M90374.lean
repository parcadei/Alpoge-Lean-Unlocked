import P.IntegralMatrixWitness_M04338
import P.ExistsBoundedCounterexampleCondition_M40515
import P.MulEqIffOfUnitRelation_M98982

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

section number_field_polynomial_hypothesis_2
variable {γ ι φ : Type}

private def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_monomial_le {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem polynomial_size_sum_le_1 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [iterated_polynomial_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private def polynomial_variable_embedding : γ ⊕ ι → Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sum_index_degree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def split_adjoint_index (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem split_degrees_add (s : γ ⊕ ι →₀ ℕ) :
    sum_index_degree s + split_adjoint_index s = s.sum fun _ e => e := by
  unfold sum_index_degree split_adjoint_index
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def adapted_exponent_vector (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ →₀ ℕ :=
  s.mapDomain polynomial_variable_embedding + Finsupp.single (.inl none) (K - sum_index_degree s) +
    Finsupp.single (.inr (.inl none)) (K - split_adjoint_index s)

private def exists_homogeneous_substitution (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (adapted_exponent_vector K s) (P.coeff s)

private theorem eval_nested_monomial {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    eval_sum_vars c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [eval_sum_vars, eval₂_monomial]

private theorem product_split_by_index_degree {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sum_index_degree s * M ^ split_adjoint_index s := by
  unfold sum_index_degree split_adjoint_index Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem homogeneous_evaluation_formula (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    eval_sum_vars c' x (exists_homogeneous_substitution φ K P) = (c' none * x (.inl none)) ^ K * eval_sum_vars c t P := by
  have wed_100 : ∀ v, Sum.elim c' x (polynomial_variable_embedding (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [polynomial_variable_embedding, hc, hx]
  have h_monic_17 : ∀ s ∈ P.support, eval_sum_vars c' x (monomial (adapted_exponent_vector K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * eval_sum_vars c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := split_degrees_add s
    have e1 : c' none ^ sum_index_degree s * c' none ^ (K - sum_index_degree s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ split_adjoint_index s * x (.inl none) ^ (K - split_adjoint_index s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [eval_nested_monomial, eval_nested_monomial, adapted_exponent_vector,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [wed_100, mul_pow, Finsupp.prod_mul, product_split_by_index_degree, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [exists_homogeneous_substitution, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_monic_17

private theorem homogeneous_substitution_bounded (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 K P) :
    Bounded_1 (2 * K) (exists_homogeneous_substitution φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := split_degrees_add s
    rw [adapted_exponent_vector, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : iterated_polynomial_size (exists_homogeneous_substitution φ K P) ≤ iterated_polynomial_size P :=
      (polynomial_size_sum_le_1 _ _).trans_eq (by simp only [polynomial_size_monomial_le]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end number_field_polynomial_hypothesis_2

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono_1 (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ g g' P 0).1 h hP

private theorem variable_bounded (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ 0 0 0 0).2.2.1 i

private theorem alg_of_size_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ g 0 P 0).2.2.2.2.1 hP

private theorem alg_of_size_add_1 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem alg_of_size_mul_2 (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem size_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem residue_perturbation_weight_bound (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem polynomial_size_bounds_prod (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  ((ArithmeticPolynomials.bombieri_lang_height_conjecture_holds σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem bounded_polynomial_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : height_polynomial_bound g q) (hr : Bounded_1 g r) : Bounded_1 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have h_loc_5629 : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded_1 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => bounded_mono_1 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (alg_of_size_mul_2 (hq.2 i) (size_pow_1 hr i))
  refine bounded_mono_1 ?_ (residue_perturbation_weight_bound _ _ h_loc_5629)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def auxiliary_relation_polynomial_2 (K A : ℕ) (evaluation_hom_condition : MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ) : MvPolynomial (Option γ ⊕
             height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
      (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
          (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) ^ A
          * h_loc_18442 f)

private def indexed_substitution_polynomial_2 (K e : ℕ) (evaluation_hom_condition bilinear_indexed_matrix : MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (h_loc_6597 : φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ) : MvPolynomial (Option γ ⊕
             height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * bilinear_indexed_matrix * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
    (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
        (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def relation_polynomial_2 (K A : ℕ) (evaluation_hom_condition : MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (compatible_residues : φ × ζ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ) :
    height_bound_with_error.is_adapted_family.polynomial_index_type_of_two_types ζ φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
            (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true))
              ^ A * h_loc_18442 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false))
              ^ A * h_loc_18442 f))
    fun h_arg_473 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
            (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) ^
            A * h_loc_18442 f) *
      (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation h_arg_473.1 h_arg_473.2.1)) * compatible_residues (h_arg_473.1, h_arg_473.2.2))

open Classical in
private theorem linear_invariant_family_construction (𝒜 : ParametricPolynomialData γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (evaluation_hom_condition bilinear_indexed_matrix : MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (compatible_residues : φ × ζ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_sum_vars c' x evaluation_hom_condition = (c' none * x (.inl none)) ^ K * eval_sum_vars c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_sum_vars c' x bilinear_indexed_matrix =
          (c' none * x (.inl none)) ^ K * eval_sum_vars c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_sum_vars c' x (h_loc_6597 f) =
          (c' none * x (.inl none)) ^ K * eval_sum_vars c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (int_109 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ group_action_of_lie_data : φ × ζ, eval_sum_vars c' x (compatible_residues group_action_of_lie_data) =
          (c' none * x (.inl none)) ^ K * eval_sum_vars c t ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : height_bound_with_error.is_adapted_family.polynomial_index_family ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_sum_vars c' x (h_loc_18442 f) = (c' none * x (.inl none)) ^ K *
          eval_sum_vars c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    height_bound_with_error.is_adapted_family.CompatiblePolynomialPresentation 𝒜 A e (auxiliary_relation_polynomial_2 K A evaluation_hom_condition h_loc_6597 h_loc_18442) (indexed_substitution_polynomial_2 K e evaluation_hom_condition bilinear_indexed_matrix h_loc_6597) (relation_polynomial_2 K A evaluation_hom_condition h_loc_6597 h_loc_18442
        compatible_residues) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [auxiliary_relation_polynomial_2, map_mul, map_pow, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have scaled_root_bound := height_bound_with_error.is_adapted_family.nested_evaluation_eq 𝒜 hW c t Θ hΘ
    have h_loc_8291 : ∀ j s, eval_sum_vars c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f s)) ^
              A * h_loc_18442 f) =
        (c' none * x (.inl none)) ^ K *
          height_bound_with_error.is_adapted_family.triple_coordinate_term A x (eval_sum_vars c t 𝒜.D)
            (fun f => eval_sum_vars c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        height_bound_with_error.is_adapted_family.triple_coordinate_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [auxiliary_relation_polynomial_2, indexed_substitution_polynomial_2, scaled_root_bound, map_mul, map_pow, map_prod, height_bound_with_error.is_adapted_family.eval_rat_func_x,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [relation_polynomial_2, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291] at h'
          exact (height_bound_with_error.is_adapted_family.mul_eq_iff_of_unit_relation hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [relation_polynomial_2, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291] at h'
          exact (height_bound_with_error.is_adapted_family.mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [relation_polynomial_2, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
          exact (height_bound_with_error.is_adapted_family.mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [relation_polynomial_2, Option.elim]
          simp only [map_mul, map_pow, map_prod, height_bound_with_error.is_adapted_family.eval_rat_func_x, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291]
          exact (height_bound_with_error.is_adapted_family.mul_eq_iff_of_unit_relation hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem invariant_family_degree_estimate {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {evaluation_hom_condition bilinear_indexed_matrix : MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ}
    {h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ}
    {compatible_residues : φ × ζ → MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ} (hD : Bounded_1 H evaluation_hom_condition) (hP :
             Bounded_1 H bilinear_indexed_matrix)
    (hB : ∀ f, Bounded_1 H (h_loc_6597 f)) (hE : ∀ f, Bounded_1 H (h_loc_18442 f)) (int_109 : ∀ group_action_of_lie_data, Bounded_1 H (compatible_residues group_action_of_lie_data)) :
    Bounded_1 (4 * (g + 2) * (H + 2)) (auxiliary_relation_polynomial_2 K A evaluation_hom_condition h_loc_6597 h_loc_18442) ∧
      Bounded_1 (4 * (g + 2) * (H + 2)) (indexed_substitution_polynomial_2 K e evaluation_hom_condition bilinear_indexed_matrix h_loc_6597) ∧
      ∀ l, Bounded_1 (4 * (g + 2) * (H + 2)) (relation_polynomial_2 K A evaluation_hom_condition h_loc_6597 h_loc_18442 compatible_residues l) := by
  have h_mem_1800 : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h_loc_12064 : ∀ u v : Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ, Bounded_1 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => alg_of_size_mul_2 (variable_bounded u) (variable_bounded v)
  have h_loc_5284 : Bounded_1 (card φ * H) (∏ f, h_loc_6597 f) := by
    simpa using polynomial_size_bounds_prod Finset.univ h_loc_6597 fun f _ => hB f
  have h_loc_20985 : Bounded_1 (card φ * (1 + 1))
      (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
          (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)) :
        MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ)) := by
    simpa using polynomial_size_bounds_prod Finset.univ _ fun f _ => h_loc_12064 _ _
  have h_loc_2605 : ∀ (j : Fin 4) (s : Bool), Bounded_1 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f s)) ^ A *
          h_loc_18442 f :
        MvPolynomial (Option γ ⊕ height_bound_with_error.is_adapted_family.polynomial_index_family ι φ) ℤ) := by
    intro j s
    simpa using residue_perturbation_weight_bound Finset.univ _ fun f _ =>
      alg_of_size_mul_2 (alg_of_size_mul_2 (variable_bounded _) (size_pow_1 (variable_bounded _) A)) (hE f)
  have h_loc_122 : Bounded_1 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f true)) * X (.inr
            (height_bound_with_error.is_adapted_family.polynomial_index_family.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (size_pow_1 (variable_bounded _) A) hD) h_loc_5284) h_loc_20985)
      (variable_bounded _)) (variable_bounded _)
  refine ⟨bounded_mono_1 ?_ (alg_of_size_mul_2 (size_pow_1 (h_loc_12064 _ _) (K + 1)) (alg_of_size_mul_2 h_loc_122 (h_loc_2605 2 true))),
    bounded_mono_1 ?_ (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2
      (h_loc_12064 _ _) hP) hD) h_loc_5284) h_loc_20985) (variable_bounded _)) (size_pow_1 (h_loc_12064 _ _) K))
      (size_pow_1 (variable_bounded _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := alg_of_size_add_1 (bounded_mono_1 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (alg_of_size_mul_2 (variable_bounded (.inr (.inr (.inr 1)))) (h_loc_2605 2 true)))
      (bounded_mono_1 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (alg_of_size_neg (alg_of_size_mul_2 (variable_bounded (.inr (.inr (.inr 0)))) (h_loc_2605 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have h_loc_12932 := alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2
      (size_pow_1 (variable_bounded (.inr (.inl none))) A) hD) h_loc_5284) h_loc_20985) (variable_bounded (.inr (.inr (.inr 1))))
    refine bounded_mono_1 ?_ (alg_of_size_mul_2 (alg_of_size_mul_2 (size_pow_1 (h_loc_12064 _ _) (K + 1)) h_loc_12932) hsub)
    nlinarith
  · have h_loc_12932 := alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2 (alg_of_size_mul_2
      (size_pow_1 (variable_bounded (.inr (.inl none))) A) h_loc_5284) h_loc_20985)
      (variable_bounded (.inr (.inr (.inr 0))))) (variable_bounded (.inr (.inr (.inr 1))))
    refine bounded_mono_1 ?_ (alg_of_size_mul_2 (alg_of_size_mul_2 (size_pow_1 (h_loc_12064 _ _) (K + 1))
      (alg_of_size_mul_2 h_loc_12932 (h_loc_2605 2 true))) (alg_of_size_mul_2 (variable_bounded _) (int_109 _)))
    nlinarith

private theorem power_growth_le_of_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) :
    power_growth_bound a b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_3110⟩, hG'⟩ := h
  have homogeneous_component_eq_self_1 : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (h_le_3110 y)
  have local_valuation_transfer_of_variable_family : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (homogeneous_component_eq_self_1 _)
  calc power_growth_bound a b ≤ G b := h_le_3110 b
    _ ≤ G (G^[8] b) := hmono (local_valuation_transfer_of_variable_family 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem quartic_le_power_growth (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ power_growth_bound a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem bound_of_linear_weight {γ ι ζ φ : Type} [Fintype φ] (𝒜 : ParametricPolynomialData γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (h_loc_18421 : Bounded_1 K 𝒜.D) (hPK : Bounded_1 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded_1 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (h_loc_12289 : ∀ group_action_of_lie_data : φ × ζ, Bounded_1 K ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0)))
    (h_loc_3842 : ∀ f, Bounded_1 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded_1 (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded_1 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded_1 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ height_bound_with_error.is_adapted_family.CompatiblePolynomialPresentation 𝒜 A e den cof
          num := by
  have hb := invariant_family_degree_estimate (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (homogeneous_substitution_bounded (φ := φ) K h_loc_18421) (homogeneous_substitution_bounded (φ := φ) K hPK)
    (fun f => homogeneous_substitution_bounded (φ := φ) K (hBK f)) (fun f => homogeneous_substitution_bounded (φ := φ) K (h_loc_3842 f))
    (fun group_action_of_lie_data => homogeneous_substitution_bounded (φ := φ) K (h_loc_12289 group_action_of_lie_data))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, linear_invariant_family_construction 𝒜 hW K A e (exists_homogeneous_substitution φ K 𝒜.D)
    (exists_homogeneous_substitution φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => exists_homogeneous_substitution φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => exists_homogeneous_substitution φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun group_action_of_lie_data => exists_homogeneous_substitution φ K ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => homogeneous_evaluation_formula K _ h_loc_18421.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => homogeneous_evaluation_formula K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => homogeneous_evaluation_formula K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx group_action_of_lie_data => homogeneous_evaluation_formula K _ (h_loc_12289 group_action_of_lie_data).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => homogeneous_evaluation_formula K _ (h_loc_3842 f).1 c' x c t hc hx

theorem IntegralMatrixEstimates.integral_matrix_witness_for_polynomial_condition : IntegralMatrixWitness ArithmeticPolynomials.number_field_polynomial_condition_88 := by
  intro a G G' exists_square_parameter_configuration γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨h_loc_2606, h_le_8422, h_mem_2380, h_loc_23168⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded_1 g (-𝒜.W.coeff 0) := alg_of_size_neg (h_le_8422.2 0)
  have hβ : ∀ f, Bounded_1 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => bounded_polynomial_eval (h_loc_23168 f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h_le_7069 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded_1 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine bounded_mono_1 ?_ (polynomial_size_bounds_prod Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have h_loc_3842 : ∀ f, Bounded_1 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine bounded_mono_1 ?_ (alg_of_size_mul_2 h_loc_2606 (polynomial_size_bounds_prod _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    bound_of_linear_weight 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (bounded_mono_1 (hgb.trans h_le_7069) h_loc_2606) hPK (fun f => bounded_mono_1 h_le_7069 (hβ f))
    (fun group_action_of_lie_data => bounded_mono_1 h_le_7069 (bounded_polynomial_eval (h_mem_2380 group_action_of_lie_data.1 group_action_of_lie_data.2) hr)) h_loc_3842
  have hT := (quartic_le_power_growth a g).trans (power_growth_le_of_generator_step exists_square_parameter_configuration g)
  exact ⟨den, cof, num, bounded_mono_1 hT h1, bounded_mono_1 hT h2,
    fun l => bounded_mono_1 hT (h3 l), hp⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
