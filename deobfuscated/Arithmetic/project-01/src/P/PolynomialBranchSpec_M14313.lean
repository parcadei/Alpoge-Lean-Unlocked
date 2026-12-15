module
public import P.InrMemRangeSumMapIff_M90375
public import P.WittConstantCoeffEval_M30312

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem prime_cast_polynomial_ne_zero (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem witt_mul_first_coordinate :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem witt_mul_coeff_one_3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (prime_cast_polynomial_ne_zero _) witt_mul_first_coordinate
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem witt_inverse_first_coefficients {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← witt_mul_coeff_one_3, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have eva_108 : n.coeff 0 ≠ 0 := hu.ne_zero
  have height_cons_one_le_sum : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨height_cons_one_le_sum, ?_⟩
  rw [height_cons_one_le_sum] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ eva_108, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section RationalValues_1

variable {p : ℕ} [Fact p.Prime]

private theorem witt_coordinate_eq_mul_inverse {S : Type} [CommRing S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag c t) :
    polynomial_witt_coordinate x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [has_boolean_tag] at h
  · simp only [has_boolean_tag] at h
    subst h
    cases c' <;> simp [polynomial_witt_coordinate, has_boolean_tag, den]
  · simp [has_boolean_tag] at h

private theorem witt_coordinate_coeff_zero {S : Type} [Field S] [CharP S p] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (polynomial_witt_coordinate x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (polynomial_witt_coordinate x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := witt_inverse_first_coefficients (x (den c)) hu
  rw [witt_coordinate_eq_mul_inverse x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [witt_mul_coeff_one_3, h0, h1]
  ring

end RationalValues_1

section scalar_tower_polynomial_relation_condition

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_coeff_zero_eval (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end scalar_tower_polynomial_relation_condition

section PolynomialDiscriminant

variable {p : ℕ} [Fact p.Prime]

private theorem coeff_sum_aeval_eq_coeff {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem coeff_monic_completion {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_aeval_eq_coeff]
  split_ifs <;> first | omega | simp

private theorem polynomial_branch_spec (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem map_eq_of_lifts_eq_locus {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem derivative_mem_lifts {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem sum_monomials_mem_lifts {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (wed_100 : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := wed_100 k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]

private def coordinate_subring (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S) :
    Subring (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  RingHom.eqLocus ((witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r).toRingHom.comp
    (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (witt_eval_hom x))

private theorem variable_mem_ring_of_tag {c : Bool} {x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag c t) :
    X t ∈ coordinate_subring c x r := by
  change (witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r) (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c (X t)) =
    WittVector.constantCoeff (witt_eval_hom x (X t))
  rw [branch_polynomial_hom, eval₂Hom_X', ite_eq_left ht, polynomial_coordinate_2, polynomial_coordinate_component, signed_polynomial_family, map_mul, witt_atlas_eval,
    aeval_X, aeval_X, witt_eval_hom, eval₂Hom_X', WittVector.constantCoeff_apply,
    (witt_coordinate_coeff_zero x ht hu).1]
  rfl

end PolynomialDiscriminant

section h_arg_9600

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]

omit [CharP S p] in
private theorem witt_atlas_evaluation {c : Bool} {x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (coordinate_subring c x r).subtype)
    (w : relation_bool_polynomial_ring 𝒞 d₀ d' (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (s : S) (hw : witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r w = s) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r ((h.map (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c)).eval w) =
      ((h.map (witt_eval_hom x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := map_eq_of_lifts_eq_locus hh
  have h1 : witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r ((h.map (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c)).eval w) =
      ((h.map (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c)).map
        (witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c))
      (witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem polynomial_sum_over_extension {c : Bool} {x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → number_field_polynomial_2 𝒞 d₀ d')
    (ht : ∀ k, has_boolean_tag c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : indexed_int_mv_polynomial 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (coordinate_subring c x r).subtype :=
  sum_monomials_mem_lifts _ _ fun k => ⟨⟨X (t k), variable_mem_ring_of_tag r hu (ht k)⟩, rfl⟩

end h_arg_9600

section h_arg_12881

variable {p : ℕ} [Fact p.Prime]

private theorem map_eval_int_eq_aeval {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem nat_degree_monic_sum {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem nat_degree_sum_monomials_le {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]

private theorem witt_coordinate_coeff_transform {c : Bool} (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag c t) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (polynomial_coordinate_2 (PrimeLocalAnalysis.padic_matrix_set_transform p) t) = (polynomial_witt_coordinate x t).coeff 0 := by
  rw [(witt_coordinate_coeff_zero x ht hu).1, polynomial_coordinate_2, polynomial_coordinate_component, signed_polynomial_family, map_mul, witt_atlas_eval, aeval_X, aeval_X]
  rfl

private theorem witt_coordinate_coeff_specialize {c : Bool} (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag c t) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (coordinate_of_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) p c t) = (polynomial_witt_coordinate x t).coeff 1 := by
  rw [(witt_coordinate_coeff_zero x ht hu).2, coordinate_of_polynomial, polynomial_coordinate_component, polynomial_coordinate_component, polynomial_coordinate_component, signed_polynomial_family]
  simp only [map_sub, map_mul, map_pow, witt_atlas_eval, aeval_X]
  rfl

private theorem atlas_eval_coordinate {c : Bool} (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (coordinate_polynomial_of_bool (𝒞 := 𝒞) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) c k) =
      (((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).coeff k).coeff 0 ∧
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (prime_coordinate_component (𝒞 := 𝒞) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p c k) =
      (((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, bool_indexed_auxiliary_polynomial, coeff_monic_completion, coordinate_polynomial_of_bool, prime_coordinate_component]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [witt_eval_hom, eval₂Hom_X']
    exact ⟨witt_coordinate_coeff_transform x r hu rfl, witt_coordinate_coeff_specialize x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem atlas_eval_reindex {c : Bool} (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (parameter_coordinate_polynomial (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) c a k) =
      (((indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (witt_eval_hom x)).coeff k).coeff 0 ∧
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x r (indexed_prime_component (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p c a k) =
      (((indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (witt_eval_hom x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, indexed_extension_polynomial, coeff_sum_aeval_eq_coeff, parameter_coordinate_polynomial, indexed_prime_component]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [witt_eval_hom, eval₂Hom_X']
    exact ⟨witt_coordinate_coeff_transform x r hu rfl, witt_coordinate_coeff_specialize x r hu rfl⟩
  · simp [dite_eq_right h]

end h_arg_12881

section Homogenize

private theorem aeval_scaled_relation {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : Pol_101 K dep)
    (hP : ∀ m ∈ P.support, relation_weight m ≤ g) (B : S) (z : RelationTerm dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (atlas_relation_polynomial K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [atlas_relation_polynomial, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : RelationTerm dep ⊕ Unit)) ^ k) = B ^ relation_weight m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, relation_weight, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ relation_weight m * B ^ (g - relation_weight m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem witt_lift_prime_atlas_eval {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth} (hP : 𝒞.cone_polynomial_condition p g e b P)
    {S : Type} [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (log_height_rat_cast_le_1 : ∀ i, witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ = 0) :
    witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x (ρ.coeff 0) (prime_polynomial_atlas (PrimeLocalAnalysis.padic_matrix_set_transform p) p g a b a₀ c P) =
      eval_witt_coordinate_1 g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  set φ := witt_atlas_eval (PrimeLocalAnalysis.padic_matrix_set_transform p) c x (ρ.coeff 0) with hφ
  have scaled_root_bound : φ (ternary_coordinate_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p)) = ρ.coeff 0 := by
    rw [hφ, witt_atlas_eval, ternary_coordinate_polynomial_1, aeval_X]
    rfl
  set exists_rational_intertwiner_of_weight_vanishing := ((branch_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ with h_arg_11496
  have hprim : branch_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (coordinate_subring c x (ρ.coeff 0)).subtype :=
    polynomial_sum_over_extension hu _ fun _ => rfl
  have h_loc_17464 : φ (block_coordinate_point (PrimeLocalAnalysis.padic_matrix_set_transform p) c) = exists_rational_intertwiner_of_weight_vanishing.coeff 0 := by
    rw [block_coordinate_point, witt_atlas_evaluation hprim _ _ scaled_root_bound, witt_coeff_zero_eval]
  have h_loc_3805 : bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (coordinate_subring c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (polynomial_sum_over_extension hu _ fun _ => rfl)
  have hA : φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) =
      ((Polynomial.derivative ((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x))).eval
        exists_rational_intertwiner_of_weight_vanishing).coeff 0 := by
    rw [boolean_coordinate, witt_atlas_evaluation (derivative_mem_lifts _ h_loc_3805) _ _ h_loc_17464,
      witt_coeff_zero_eval (Polynomial.derivative ((bool_indexed_auxiliary_polynomial c).map (witt_eval_hom x))) exists_rational_intertwiner_of_weight_vanishing,
      Polynomial.derivative_map]
  have h_loc_12849 : ((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval exists_rational_intertwiner_of_weight_vanishing = 0 := by
    set M := (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x) with hM
    set Q := ((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (branch_polynomial_1 c)).map (witt_eval_hom x)
      with hQ
    have h_monic_27 : M.Monic := (polynomial_branch_spec c).map _
    have h_loc_14898 : M.natDegree = d' := by
      rw [hM, (polynomial_branch_spec c).natDegree_map, branch_polynomial, nat_degree_monic_sum]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := log_height_rat_cast_le_1 (Sum.inl ⟨k, hk⟩)
        rw [polynomial_block_substitution, polynomial_coefficient_vector, truncated_coefficient_vector, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (polynomial_branch_spec c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_monic_27) ?_
        rw [Polynomial.degree_eq_natDegree h_monic_27.ne_zero, h_loc_14898]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have h_loc_109 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at h_loc_109
  have hy : ∀ a, lift_witt_coordinates c x ρ (Sum.inl a) =
      ((indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (witt_eval_hom x)).eval exists_rational_intertwiner_of_weight_vanishing := by
    intro a
    simp only [lift_witt_coordinates, frame_rank_coordinates, Sum.elim_inl, extension_coordinate_polynomial, indexed_extension_polynomial, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, h_arg_11496]
  have h_loc_6707 : ∀ a, indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (coordinate_subring c x (ρ.coeff 0)).subtype :=
    fun a => polynomial_sum_over_extension hu _ fun _ => rfl
  have h_loc_24493 : ∀ a, φ (theta_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c a) = (lift_witt_coordinates c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [theta_coordinate, witt_atlas_evaluation (h_loc_6707 a) _ _ h_loc_17464, hy,
      witt_coeff_zero_eval ((indexed_extension_polynomial c a).map (witt_eval_hom x)) exists_rational_intertwiner_of_weight_vanishing]
  have h_loc_20768 : ∀ a, φ (prime_coordinate_vector (PrimeLocalAnalysis.padic_matrix_set_transform p) p c a) =
      φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p * (lift_witt_coordinates c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, com_102⟩ := Classical.choose_spec (polynomial_family_criterion_2 d₀ p)
    set bounded_projection_weight := (bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)
    set hW := (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (witt_eval_hom x) with h_loc_4783
    have hcd : bounded_projection_weight.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [bool_indexed_auxiliary_polynomial, nat_degree_monic_sum])
    have h_le_545 : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (nat_degree_sum_monomials_le _ _)
    have aeval_tower_eq_eval_map := com_102 S bounded_projection_weight exists_rational_intertwiner_of_weight_vanishing hcd
    have common_divisor_coordinates := com_102 S hW exists_rational_intertwiner_of_weight_vanishing h_le_545
    rw [h_loc_12849, WittVector.zero_coeff] at aeval_tower_eq_eval_map
    have hD : φ (((Polynomial.derivative (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (branch_polynomial_hom (PrimeLocalAnalysis.padic_matrix_set_transform p) c)).eval (block_coordinate_point (PrimeLocalAnalysis.padic_matrix_set_transform p) c)) =
        ((Polynomial.derivative hW).eval exists_rational_intertwiner_of_weight_vanishing).coeff 0 := by
      rw [witt_atlas_evaluation (derivative_mem_lifts _ (h_loc_6707 a)) _ _ h_loc_17464,
        witt_coeff_zero_eval (Polynomial.derivative hW) exists_rational_intertwiner_of_weight_vanishing, h_loc_4783, Polynomial.derivative_map]
    have h_mem_999 : φ (prime_coordinate_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (bounded_projection_weight.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (bounded_projection_weight.coeff k).coeff 1)) fun _ => exists_rational_intertwiner_of_weight_vanishing.coeff 0)
          (Classical.choose (polynomial_family_criterion_2 d₀ p)) := by
      rw [prime_coordinate_1, prime_pair_polynomial]
      refine (map_eval_int_eq_aeval (φ : relation_bool_polynomial_ring 𝒞 d₀ d' (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (polynomial_family_criterion_2 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (atlas_eval_coordinate x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (atlas_eval_coordinate x (ρ.coeff 0) hu k).2
      · simpa using h_loc_17464
    have h_loc_10177 : φ (indexed_prime_coordinate (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => exists_rational_intertwiner_of_weight_vanishing.coeff 0)
          (Classical.choose (polynomial_family_criterion_2 d₀ p)) := by
      rw [indexed_prime_coordinate, prime_pair_polynomial]
      refine (map_eval_int_eq_aeval (φ : relation_bool_polynomial_ring 𝒞 d₀ d' (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (polynomial_family_criterion_2 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (atlas_eval_reindex x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (atlas_eval_reindex x (ρ.coeff 0) hu a k).2
      · simpa using h_loc_17464
    rw [prime_coordinate_vector, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, h_mem_999, h_loc_10177, hA, hy a]
    linear_combination (-(((Polynomial.derivative bounded_projection_weight).eval exists_rational_intertwiner_of_weight_vanishing).coeff 0 ^ p)) * common_divisor_coordinates +
      (((Polynomial.derivative hW).eval exists_rational_intertwiner_of_weight_vanishing).coeff 0 ^ p) * aeval_tower_eq_eval_map
  have h_loc_13721 : ∀ j,
      φ (coordinate_of_index (PrimeLocalAnalysis.padic_matrix_set_transform p) c j) = (lift_witt_coordinates c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [coordinate_of_index, witt_atlas_evaluation
      (h := polynomial_of_vector_1 fun k => X (paired_polynomial_variable c j k))
      (polynomial_sum_over_extension hu (fun k => paired_polynomial_variable c j k) fun _ => rfl) _ _ scaled_root_bound,
      ← witt_coeff_zero_eval]
    rfl
  have h_loc_9115 : ∀ f, φ (phi_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c f) =
      (((extension_polynomial_1 c f).map (witt_eval_hom x)).eval ρ).coeff 0 := by
    intro f
    rw [phi_coordinate, witt_atlas_evaluation
      (h := extension_polynomial_1 c f)
      (polynomial_sum_over_extension hu (fun k => branch_coordinate_polynomial_1 c f k) fun _ => rfl) _ _ scaled_root_bound,
      witt_coeff_zero_eval]
  have hhom : ∀ f,
      φ (aeval (relation_term_coordinates (PrimeLocalAnalysis.padic_matrix_set_transform p) p c) (atlas_relation_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) g (P f))) =
        φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ (p * g) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (lift_witt_coordinates c x ρ) (P f) := by
    intro f
    have exists_weighted_homogeneous_monic_relation : ∀ m ∈ (P f).support, relation_weight m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : RelationTerm 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : relation_weight m = Finsupp.weight (fun v : RelationTerm 𝒞.depth => v.1.2) m := by
        rw [relation_weight, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (relation_term_coordinates (d₀ := d₀) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p c i)) =
        Sum.elim (fun v => (φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p) ^ v.1.2 *
          (lift_witt_coordinates c x ρ v.1.1).coeff v.1.2) fun _ => φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then theta_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c a
              else prime_coordinate_vector (PrimeLocalAnalysis.padic_matrix_set_transform p) p c a) =
            (φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p) ^ 0 * (lift_witt_coordinates c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, h_loc_24493, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then theta_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c a
              else prime_coordinate_vector (PrimeLocalAnalysis.padic_matrix_set_transform p) p c a) =
            (φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p) ^ 1 * (lift_witt_coordinates c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, h_loc_20768, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (coordinate_of_index (PrimeLocalAnalysis.padic_matrix_set_transform p) c j) =
            (φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p) ^ 0 * (lift_witt_coordinates c x ρ (Sum.inr j)).coeff 0
          rw [h_loc_13721, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c ^ p) = φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ p
        rw [map_pow]
    rw [hsub, aeval_scaled_relation g (P f) exists_weighted_homogeneous_monic_relation, ← pow_mul]
    rfl
  have hA' : φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) =
      (((Polynomial.derivative (bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (witt_eval_hom x)).eval
        exists_rational_intertwiner_of_weight_vanishing).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [prime_polynomial_atlas, map_mul, map_pow, map_pow, map_sum, h_loc_24493, eval_witt_coordinate_1, ← hA']
  simp only [map_mul, map_pow, h_loc_9115, hhom,
    mul_left_comm _ (φ (boolean_coordinate (PrimeLocalAnalysis.padic_matrix_set_transform p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end w_arith.AbelianHeights_1
