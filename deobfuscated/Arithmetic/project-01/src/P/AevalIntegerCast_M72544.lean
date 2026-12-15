module
public import P.AuxiliaryRelationPolynomial_M00268

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

section h_arg_1075

private theorem aeval_partial_homogenization {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (polynomial_condition_succ T n E) = f n ^ (E.support.sup (multiindex_size T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (multiindex_size T)
  conv_rhs => rw [E.as_sum]
  simp only [polynomial_condition_succ, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : multiindex_size T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have height_bound_prod : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ multiindex_size T m := by
    simp only [Finsupp.prod, multiindex_size, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [height_bound_prod]
  have hD : f n ^ D = f n ^ (D - multiindex_size T m) * f n ^ multiindex_size T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ multiindex_size T m * u ^ multiindex_size T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - multiindex_size T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def polynomial_coordinate_eval {R : Type} [CommRing R] (f : number_field_polynomial_2 𝒞 d₀ d' → R)
    (t : number_field_polynomial_2 𝒞 d₀ d') : R :=
  if has_boolean_tag true t then f t * Ring.inverse (f (den true))
  else if has_boolean_tag false t then f t * Ring.inverse (f (den false))
  else if is_right_left_right t then f t * Ring.inverse (f auxiliary_number_field_polynomial) else f t

private theorem aeval_transform_eq_unit_mul {R : Type} [CommRing R] (f : number_field_polynomial_2 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f auxiliary_number_field_polynomial))
    (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (transform_polynomial E) = U * aeval (polynomial_coordinate_eval f) E := by
  classical
  unfold transform_polynomial
  rw [aeval_partial_homogenization _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_partial_homogenization _ _ _ (Ring.inverse (f (den false))) (by
    simpa [has_boolean_tag, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_partial_homogenization _ _ _ (Ring.inverse (f auxiliary_number_field_polynomial)) (by
    simpa [has_boolean_tag, auxiliary_number_field_polynomial] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [has_boolean_tag, den]
  have e₂ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxiliary_number_field_polynomial := by
    simp [has_boolean_tag, auxiliary_number_field_polynomial]
  have e₃ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxiliary_number_field_polynomial := by
    simp [has_boolean_tag, auxiliary_number_field_polynomial]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [polynomial_coordinate_eval, has_boolean_tag, is_right_left_right, den, auxiliary_number_field_polynomial]

end h_arg_1075

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem branch_polynomial_eq (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (block_coordinate_poly c k) : indexed_int_mv_polynomial 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [branch_polynomial, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem aeval_frame_coordinates_1 {R : Type} [CommRing R] (ψ : indexed_int_mv_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem frame_coefficient_vanishing {R : Type} [CommRing R] (ψ : indexed_int_mv_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := branch_polynomial_eq (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← aeval_frame_coordinates_1, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ branch_polynomial c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem coefficient_vanishing_of_span_eq {R : Type} [CommRing R] (ψ : indexed_int_mv_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (frame_coefficient_vanishing ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (frame_coefficient_vanishing ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem bihomogeneous_relations_span {R : Type} [CommRing R] (f : number_field_polynomial_2 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f auxiliary_number_field_polynomial))
    (exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (h_mem_1227 : Ideal.span (exists_finite_bihomogeneous_relations : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (auxiliary_relation_polynomial_1 (d₀ := d₀) (d' := d') exists_finite_bihomogeneous_relations g e a a' i) = 0 := by
  have hz : ∀ E : indexed_int_mv_polynomial 𝒞 d₀ d',
      aeval f (transform_polynomial E) = 0 ↔ (aeval (polynomial_coordinate_eval f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := aeval_transform_eq_unit_mul f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.defining_polynomials : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.defining_polynomials, ∀ k, aeval f (transform_polynomial
        (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ exists_finite_bihomogeneous_relations, ∀ k, aeval f (transform_polynomial
        (polynomial_coefficient_vector c (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact coefficient_vanishing_of_span_eq _ c _ _ (hrel.trans h_mem_1227.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem aeval_integer_cast (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem mv_polynomial_condition_holds : auxiliary_relation_vanishing_iff := by
  intro 𝒞 d₀ d' g e a a' a₀ α exists_finite_bihomogeneous_relations h_mem_1227
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : indexed_int_mv_polynomial 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [aeval_integer_cast, Int.cast_eq_zero]
    simp only [hcast]
    exact bihomogeneous_relations_span _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      exists_finite_bihomogeneous_relations h_mem_1227 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [theta_parameter_polynomial, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact bihomogeneous_relations_span x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      exists_finite_bihomogeneous_relations h_mem_1227 g e a a'

end w_arith.AbelianHeights_1
