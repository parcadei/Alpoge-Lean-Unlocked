module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_arg_3649

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem multiindex_size_zero_of_disjoint (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    multiindex_size T m = 0 := by
  unfold multiindex_size
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem polynomial_step_eq_self_of_disjoint_support (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    polynomial_condition_succ T n E = E := by
  have hz : ∀ m ∈ E.support, multiindex_size T m = 0 := fun m hm =>
    multiindex_size_zero_of_disjoint T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (multiindex_size T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold polynomial_condition_succ
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem vars_transform_subset (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (polynomial_condition_succ T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold polynomial_condition_succ at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem aeval_succ_eq_pow_mul {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (polynomial_condition_succ T n E) =
      x n ^ (E.support.sup (multiindex_size T)) * eval₂ (Int.castRingHom R) y E := by
  unfold polynomial_condition_succ
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : multiindex_size T m ≤ E.support.sup (multiindex_size T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have height_bound_prod : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ multiindex_size T m := by
    rw [Finsupp.prod, multiindex_size, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), height_bound_prod]
  have ten_101 : x n ^ (E.support.sup (multiindex_size T)) = x n ^ multiindex_size T m *
      x n ^ (E.support.sup (multiindex_size T) - multiindex_size T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [ten_101]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end h_arg_3649

section h_arg_8190

open Polynomial in
private def tagged_polynomial_hom (c : Bool) :
    MvPolynomial.supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t} →+* indexed_int_mv_polynomial 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t}).val.toRingHom

private def polynomial_coefficient_subring_1 (c : Bool) : Subring (Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) :=
  Polynomial.liftsRing (tagged_polynomial_hom c)

private theorem constant_variable_mem_of_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag c t) :
    Polynomial.C (X t) ∈ polynomial_coefficient_subring_1 c := by
  rw [polynomial_coefficient_subring_1, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (tagged_polynomial_hom c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem var_mem_polynomial_ring (c : Bool) :
    (Polynomial.X : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) ∈ polynomial_coefficient_subring_1 c := by
  rw [polynomial_coefficient_subring_1, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem coordinate_polynomial_mem_of_tag {c : Bool} {t : Fin d' → number_field_polynomial_2 𝒞 d₀ d'}
    (h : ∀ k, has_boolean_tag c (t k)) : polynomial_of_vector_1 (fun k => X (t k)) ∈ polynomial_coefficient_subring_1 c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (constant_variable_mem_of_tag (h k)) (Subring.pow_mem _ (var_mem_polynomial_ring c) _)

private theorem branch_polynomial_formula (c : Bool) :
    branch_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polynomial_coefficient_subring_1 c :=
  coordinate_polynomial_mem_of_tag fun _ => rfl

private theorem tagged_polynomial_mem {c : Bool} {t : Fin d₀ → number_field_polynomial_2 𝒞 d₀ d'}
    (h : ∀ k, has_boolean_tag c (t k)) : extension_coordinate_polynomial c (fun k => X (t k)) ∈ polynomial_coefficient_subring_1 c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (constant_variable_mem_of_tag (h k))
    (Subring.pow_mem _ (branch_polynomial_formula c) _)

private theorem auxiliary_polynomial_mem (c : Bool) :
    bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polynomial_coefficient_subring_1 c :=
  Subring.add_mem _ (Subring.pow_mem _ (var_mem_polynomial_ring c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (constant_variable_mem_of_tag rfl) (Subring.pow_mem _ (var_mem_polynomial_ring c) _))

private theorem branch_polynomial_mem (c : Bool) :
    branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polynomial_coefficient_subring_1 c :=
  Subring.add_mem _ (Subring.pow_mem _ (var_mem_polynomial_ring c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (constant_variable_mem_of_tag rfl) (Subring.pow_mem _ (var_mem_polynomial_ring c) _))

private theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem frame_coordinates_mem (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    frame_rank_coordinates (d₀ := d₀) (d' := d') c v ∈ polynomial_coefficient_subring_1 c := by
  rcases v with a | j
  · exact tagged_polynomial_mem fun _ => rfl
  · exact coordinate_polynomial_mem_of_tag fun _ => rfl

private theorem aeval_frame_rank_coordinates (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (frame_rank_coordinates (d₀ := d₀) (d' := d') c) G ∈ polynomial_coefficient_subring_1 c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (frame_coordinates_mem c)

private theorem comp_mem_tagged_polynomials {c : Bool} {q r : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')}
    (hq : q ∈ polynomial_coefficient_subring_1 c) (hr : r ∈ polynomial_coefficient_subring_1 c) : q.comp r ∈ polynomial_coefficient_subring_1 c := by
  rw [polynomial_coefficient_subring_1, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem vector_supported_on_tag {c : Bool} {h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')}
    (hh : h ∈ polynomial_coefficient_subring_1 c) (k : Fin d') :
    polynomial_coefficient_vector c h k ∈ MvPolynomial.supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t} := by
  have hm := branch_polynomial_mem (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [polynomial_coefficient_subring_1, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, h_monic_17⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (polynomial_branch_spec c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold polynomial_coefficient_vector truncated_coefficient_vector
  rw [← hq', ← Polynomial.map_modByMonic _ h_monic_17, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem block_substitution_support (g : ℕ) (c : Bool) (i : coefficient_extension 𝒞 d') :
    ∀ t ∈ (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, has_boolean_tag c t := by
  have key : polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact vector_supported_on_tag (comp_mem_tagged_polynomials (auxiliary_polynomial_mem c)
        (branch_polynomial_formula c)) k
    · exact vector_supported_on_tag (aeval_frame_rank_coordinates c _) k
    · refine vector_supported_on_tag (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (coordinate_polynomial_mem_of_tag (t := fun k => branch_coordinate_polynomial_1 c f k) fun _ => rfl)
          (Subring.pow_mem _ (aeval_frame_rank_coordinates c _) _))
        (Subring.pow_mem _
          (coordinate_polynomial_mem_of_tag (t := fun k => uniform_relation_term c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem not_right_left_right_of_boolean_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) : ¬ is_right_left_right t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [has_boolean_tag, is_right_left_right]

private theorem not_has_tag_of_ne {c c' : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) (hc : c' ≠ c) : ¬ has_boolean_tag c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [has_boolean_tag]; try exact fun h' => hc h'.symm)

private theorem den_not_has_boolean_tag (c c' : Bool) :
    ¬ has_boolean_tag c' (den c : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [has_boolean_tag, den]

private theorem transform_eq_tagged_transform {c : Bool} (E : indexed_int_mv_polynomial 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, has_boolean_tag c t) :
    transform_polynomial E = polynomial_condition_succ (has_boolean_tag c) (den c) E := by
  unfold transform_polynomial
  rw [polynomial_step_eq_self_of_disjoint_support _ _ E fun t ht => not_right_left_right_of_boolean_tag (hE t ht)]
  cases c
  · refine polynomial_step_eq_self_of_disjoint_support _ _ _ fun t ht => ?_
    rcases vars_transform_subset _ _ E t ht with h | rfl
    · exact not_has_tag_of_ne (hE t h) (by decide)
    · exact den_not_has_boolean_tag _ _
  · rw [polynomial_step_eq_self_of_disjoint_support (has_boolean_tag false) _ E fun t ht =>
      not_has_tag_of_ne (hE t ht) (by decide)]

end h_arg_8190

def witt_eval_eq_scaled_root_product (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (branch_polynomial c).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, eval_witt_coordinate_1 g a b a₀ c P x (ρ σ)

section Shape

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

private theorem coeff_one_mul_1 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (prime_cast_polynomial_ne_zero _) witt_mul_first_coordinate
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def transform_witt_lift_1 {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) :
    WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S :=
  fun t => if has_left_tag c t then WittVector.teichmuller p l * x t else x t

private theorem unit_mul_inverse_cancel {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem witt_coordinate_update {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (t : number_field_polynomial_2 𝒞 d₀ d') (ht : t ≠ den c) :
    polynomial_witt_coordinate (transform_witt_lift_1 c l x) t = polynomial_witt_coordinate x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [polynomial_witt_coordinate, transform_witt_lift_1, has_boolean_tag, has_left_tag, is_right_left_right]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [polynomial_witt_coordinate, transform_witt_lift_1, has_boolean_tag, has_left_tag, den,
        unit_mul_inverse_cancel hT]
    · cases c <;> cases c' <;> simp_all [polynomial_witt_coordinate, transform_witt_lift_1, has_boolean_tag, has_left_tag, den]
  · cases c <;> simp [polynomial_witt_coordinate, transform_witt_lift_1, has_boolean_tag, has_left_tag, is_right_left_right, auxiliary_number_field_polynomial]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : indexed_int_mv_polynomial 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem map_eq_of_avoids_denominator {v : Fin d' → number_field_polynomial_2 𝒞 d₀ d'} (wed_100 : ∀ k, v k ≠ den c) :
    (polynomial_of_vector_1 fun k => X (v k)).map f₁ = (polynomial_of_vector_1 fun k => X (v k)).map f₂ := by
  simp only [polynomial_of_vector_1, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (wed_100 _)]

private theorem branch_polynomial_map_eq : (branch_polynomial_1 c).map f₁ = (branch_polynomial_1 c).map f₂ :=
  map_eq_of_avoids_denominator f₁ f₂ c hX fun k => by simp [indexed_field_polynomial, den]

private theorem map_tagged_polynomial_congr {v : Fin d₀ → number_field_polynomial_2 𝒞 d₀ d'} (wed_100 : ∀ k, v k ≠ den c) :
    (extension_coordinate_polynomial c fun k => X (v k)).map f₁ = (extension_coordinate_polynomial c fun k => X (v k)).map f₂ := by
  simp only [extension_coordinate_polynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, branch_polynomial_map_eq f₁ f₂ c hX, hX _ (wed_100 _)]

private theorem map_auxiliary_congr : (bool_indexed_auxiliary_polynomial c).map f₁ = (bool_indexed_auxiliary_polynomial c).map f₂ := by
  simp only [bool_indexed_auxiliary_polynomial, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (rational_basis_coordinate c k) (by simp [rational_basis_coordinate, den])]

private theorem map_branch_congr : (branch_polynomial c).map f₁ = (branch_polynomial c).map f₂ := by
  simp only [branch_polynomial, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (block_coordinate_poly c k) (by simp [block_coordinate_poly, den])]

private theorem map_auxiliary_derivative_congr :
    (Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map f₁ = (Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, map_auxiliary_congr f₁ f₂ c hX]

private theorem map_component_congr (f : 𝒞.Φ) :
    (extension_polynomial_1 c f).map f₁ = (extension_polynomial_1 c f).map f₂ :=
  map_eq_of_avoids_denominator f₁ f₂ c hX fun k => by simp [branch_coordinate_polynomial_1, den]

private theorem map_frame_coordinates_congr (v : 𝒞.θ ⊕ 𝒞.η) :
    (frame_rank_coordinates c v).map f₁ = (frame_rank_coordinates c v).map f₂ := by
  rcases v with a | j
  · exact map_tagged_polynomial_congr f₁ f₂ c hX fun k => by simp [number_field_coordinate, den]
  · exact map_eq_of_avoids_denominator f₁ f₂ c hX fun k => by simp [paired_polynomial_variable, den]

end Blocks

section scaled_space

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_eval_unchanged_off_denominator (c : Bool) {l : S} (hl : IsUnit l)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (t : number_field_polynomial_2 𝒞 d₀ d') (ht : t ≠ den c) :
    witt_eval_hom (transform_witt_lift_1 c l x) (X t) = witt_eval_hom x (X t) := by
  simp only [witt_eval_hom, eval₂Hom_X']
  exact witt_coordinate_update c hl x t ht

private theorem lift_witt_coordinates_invariant (c : Bool) {l : S} (hl : IsUnit l)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) :
    lift_witt_coordinates c (transform_witt_lift_1 c l x) ρ = lift_witt_coordinates c x ρ := by
  funext v
  simp only [lift_witt_coordinates]
  rw [map_frame_coordinates_congr _ _ c (witt_eval_unchanged_off_denominator c hl x)]

private theorem eval_witt_coordinate_smul [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) :
    eval_witt_coordinate_1 g a b a₀ c P (transform_witt_lift_1 c l x) ρ = eval_witt_coordinate_1 g a b a₀ c P x ρ := by
  have hX := witt_eval_unchanged_off_denominator c hl x
  simp only [eval_witt_coordinate_1, lift_witt_coordinates_invariant c hl x ρ, map_auxiliary_derivative_congr _ _ c hX,
    branch_polynomial_map_eq _ _ c hX, map_component_congr _ _ c hX]

end scaled_space

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def prime_local_pole_data (𝒞 : Cone) (d₀ d' p : ℕ) : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem ne_den_of_boolean_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [has_boolean_tag, den] at ht

private theorem witt_coeff_smul {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (v : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d')) (wed_100 : has_left_tag c v.1.1) :
    (transform_witt_lift_1 c l x v.1.1).coeff v.1.2 = l ^ prime_local_pole_data 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [finite_ball_iteration_bound] at hj; omega
  simp only [transform_witt_lift_1, wed_100, ↓reduceIte, prime_local_pole_data]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [coeff_one_mul_1, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def transformed_polynomial_1 {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (prime_local_pole_data 𝒞 d₀ d' p) m

private theorem eval_smul_of_left_tag {S : Type} [CommRing S] [CharP S p]
    [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'))
    (wed_100 : ∀ v ∈ R.vars, has_left_tag c v.1.1) (l : S) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (transform_witt_lift_1 c l x) R = (transformed_polynomial_1 x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [transformed_polynomial_1, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, has_left_tag c v.1.1 := fun v hvm =>
    wed_100 v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ prime_local_pole_data 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [witt_coeff_smul c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ prime_local_pole_data 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (prime_local_pole_data 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem eval_weighted_component {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')) (n : ℕ) :
    (transformed_polynomial_1 x R).coeff n =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (weightedHomogeneousComponent (prime_local_pole_data 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, transformed_polynomial_1, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (prime_local_pole_data 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem weight_div_prime (m : Mat_100 (finite_ball_iteration_bound 𝒞 d₀ d')) :
    finrank_adjoin_le_card_of_galois_labels p (1 : number_field_polynomial_2 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (prime_local_pole_data 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, exists_monic_division_degree_bound, prime_local_pole_data, finite_ball_iteration_bound, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem aeval_block_substitution {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (g : ℕ) (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have wed_100 := block_substitution_support (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, has_boolean_tag c t → x t = polynomial_witt_coordinate x t * x (den c) := by
    intro t ht
    have com_102 : polynomial_witt_coordinate x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ has_boolean_tag true t := not_has_tag_of_ne ht (by decide)
        simp [polynomial_witt_coordinate, h1, ht]
      · simp [polynomial_witt_coordinate, ht]
    rw [com_102, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [transform_eq_tagged_transform _ wed_100, aeval_succ_eq_pow_mul _ _ _ x (polynomial_witt_coordinate x) wed_100 hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem prime_atlas_variable_comparison {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth} {R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')}
    (hR : witt_eval_eq_scaled_root_product p g a b a' a₀ c P R) (wed_100 : ∀ v ∈ R.vars, has_left_tag c v.1.1) :
    ∃ R', local_atlas_condition_1 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (prime_local_pole_data 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [weight_filtration_1, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (prime_local_pole_data 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, weight_div_prime, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply wed_100
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ nonvanishing_on_closed_ball_of_frequently hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective
    have log_height_rat_cast_le_1 := aeval_block_substitution g c x nonvanishing_on_closed_ball_of_frequently hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, eval_witt_coordinate_1 g a b a₀ c P x (ρ σ) with hT
    have com_102 : ∀ l : S, l ≠ 0 → (transformed_polynomial_1 x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := witt_eval_unchanged_off_denominator c hlu x
      have hden : (transform_witt_lift_1 c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : has_left_tag c (den c : number_field_polynomial_2 𝒞 d₀ d') := by cases c <;> simp [has_left_tag, den]
        simp [transform_witt_lift_1, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← eval_smul_of_left_tag c x R wed_100 l, hR S (transform_witt_lift_1 c l x) ρ ?_ ?_ ?_]
      · simp only [eval_witt_coordinate_smul g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← log_height_rat_cast_le_1 i]
        simp only [witt_eval_hom]
        exact eval₂Hom_congr' rfl (fun t ht _ => witt_coordinate_update c hlu x t
          (ne_den_of_boolean_tag (block_substitution_support g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [map_branch_congr _ _ c hX, hsplit]
    have hQ : transformed_polynomial_1 x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, com_102 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← eval_weighted_component, hc]
    simp

end w_arith.AbelianHeights_1
