module
public import P.ExistsAlgClosedValuationExtension_M90671
public import P.WittConstantCoeffEval_M30312

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev relation_bool_polynomial_ring : Type := MvPolynomial (RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def polynomial_coordinate_component (t : number_field_polynomial_2 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def ternary_coordinate_polynomial_1 : relation_bool_polynomial_ring 𝒞 d₀ d' K := X (Sum.inr false)

def signed_polynomial_family : relation_bool_polynomial_ring 𝒞 d₀ d' K := X (Sum.inr true)

def polynomial_coordinate_2 (t : number_field_polynomial_2 𝒞 d₀ d') : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  polynomial_coordinate_component K t 0 (by norm_num) * signed_polynomial_family K

def coordinate_of_polynomial (p : ℕ) (c : Bool) (t : number_field_polynomial_2 𝒞 d₀ d') : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  polynomial_coordinate_component K t 1 (by norm_num) * signed_polynomial_family K ^ p -
    polynomial_coordinate_component K t 0 (by norm_num) ^ p * polynomial_coordinate_component K (den c) 1 (by norm_num) * signed_polynomial_family K ^ (2 * p)

def branch_polynomial_hom (c : Bool) : indexed_int_mv_polynomial 𝒞 d₀ d' →+* relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if has_boolean_tag c t then polynomial_coordinate_2 K t else 0

def witt_atlas_eval {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S) : relation_bool_polynomial_ring 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def block_coordinate_point (c : Bool) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  ((branch_polynomial_1 c).map (branch_polynomial_hom K c)).eval (ternary_coordinate_polynomial_1 K)

def boolean_coordinate (c : Bool) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map (branch_polynomial_hom K c)).eval (block_coordinate_point K c)

def indexed_extension_polynomial (c : Bool) (a : 𝒞.θ) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (number_field_coordinate c a k)) * Polynomial.X ^ (k : ℕ)

def prime_pair_polynomial (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (polynomial_family_criterion_2 d p)

def coordinate_polynomial_of_bool (c : Bool) (k : Fin (d₀ + 1)) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomial_coordinate_2 K (rational_basis_coordinate c ⟨k, h⟩) else 1

def prime_coordinate_component (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordinate_of_polynomial K p c (rational_basis_coordinate c ⟨k, h⟩) else 0

def parameter_coordinate_polynomial (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomial_coordinate_2 K (number_field_coordinate c a ⟨k, h⟩) else 0

def indexed_prime_component (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordinate_of_polynomial K p c (number_field_coordinate c a ⟨k, h⟩) else 0

def prime_coordinate_1 (p : ℕ) [Fact p.Prime] (c : Bool) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (coordinate_polynomial_of_bool K c) (prime_coordinate_component K p c)) fun _ => block_coordinate_point K c) (prime_pair_polynomial p d₀)

def indexed_prime_coordinate (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (parameter_coordinate_polynomial K c a) (indexed_prime_component K p c a)) fun _ => block_coordinate_point K c)
    (prime_pair_polynomial p d₀)

def theta_coordinate (c : Bool) (a : 𝒞.θ) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  ((indexed_extension_polynomial c a).map (branch_polynomial_hom K c)).eval (block_coordinate_point K c)

def prime_coordinate_vector (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  (((Polynomial.derivative (indexed_extension_polynomial c a)).map (branch_polynomial_hom K c)).eval (block_coordinate_point K c)) ^ p *
      -prime_coordinate_1 K p c + boolean_coordinate K c ^ p * indexed_prime_coordinate K p c a

def coordinate_of_index (c : Bool) (j : 𝒞.η) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  ((polynomial_of_vector_1 fun k => X (paired_polynomial_variable c j k)).map (branch_polynomial_hom K c)).eval (ternary_coordinate_polynomial_1 K)

def phi_coordinate (c : Bool) (f : 𝒞.Φ) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  ((extension_polynomial_1 c f).map (branch_polynomial_hom K c)).eval (ternary_coordinate_polynomial_1 K)

def relation_weight {ι : Type} {dep : ι → ℕ} (m : RelationTerm dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def atlas_relation_polynomial {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : Pol_101 K dep) :
    MvPolynomial (RelationTerm dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - relation_weight m))
      (P.coeff m)

def relation_term_coordinates (p : ℕ) [Fact p.Prime] (c : Bool) :
    RelationTerm 𝒞.depth ⊕ Unit → relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then theta_coordinate K c a else prime_coordinate_vector K p c a)
    (fun j => coordinate_of_index K c j) v.1.1) fun _ => boolean_coordinate K c ^ p

def prime_polynomial_atlas (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 K 𝒞.depth) : relation_bool_polynomial_ring 𝒞 d₀ d' K :=
  (∑ f, phi_coordinate K c f ^ p * aeval (relation_term_coordinates K p c) (atlas_relation_polynomial K g (P f))) ^ a *
    theta_coordinate K c a₀ ^ (p - a * b)

end Universal

section h_arg_2409

variable (K : Type) [CommRing K]

def boolean_relation_terms (c : Bool) : Set (RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → has_left_tag c v.1.1}

private theorem left_tag_of_boolean_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) : has_left_tag c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [has_boolean_tag, has_left_tag]

private theorem denominator_has_left_tag (c : Bool) : has_left_tag c (den c : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [has_left_tag, den]

private theorem variable_mem_tag_support {c : Bool} {w : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ boolean_relation_terms c) :
    (X w : relation_bool_polynomial_ring 𝒞 d₀ d' K) ∈ supported K (boolean_relation_terms c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem left_tag_mem_supported {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_left_tag c t) (l : ℕ)
    (hl : l < 2) :
    polynomial_coordinate_component K t l hl ∈ supported K (boolean_relation_terms c) := by
  refine variable_mem_tag_support K ?_
  intro v wed_100
  cases wed_100
  exact ht

private theorem inr_mem_range_sum_map_iff (c : Bool) (u : Bool) :
    (X (Sum.inr u) : relation_bool_polynomial_ring 𝒞 d₀ d' K) ∈ supported K (boolean_relation_terms c) := by
  refine variable_mem_tag_support K ?_
  intro v wed_100
  cases wed_100

private theorem supported_of_left_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_left_tag c t) :
    polynomial_coordinate_2 K t ∈ supported K (boolean_relation_terms c) :=
  Subalgebra.mul_mem _ (left_tag_mem_supported K ht _ _) (inr_mem_range_sum_map_iff K c true)

private theorem tagged_substitution_mem_support (p : ℕ) {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_left_tag c t) :
    coordinate_of_polynomial K p c t ∈ supported K (boolean_relation_terms c) := by
  unfold coordinate_of_polynomial
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (left_tag_mem_supported K ht _ _)
    (Subalgebra.pow_mem _ (inr_mem_range_sum_map_iff K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (left_tag_mem_supported K ht _ _) _)
        (left_tag_mem_supported K (denominator_has_left_tag c) _ _)) (Subalgebra.pow_mem _ (inr_mem_range_sum_map_iff K c true) _))

private theorem eval_mem_supported {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → relation_bool_polynomial_ring 𝒞 d₀ d' K)
    (wed_100 : ∀ i, v i ∈ supported K (boolean_relation_terms c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (boolean_relation_terms c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (wed_100 i)

private theorem aeval_mem_supported {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → relation_bool_polynomial_ring 𝒞 d₀ d' K) (wed_100 : ∀ i, v i ∈ supported K (boolean_relation_terms c)) :
    aeval v F ∈ supported K (boolean_relation_terms c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact wed_100 i) h

private theorem branch_polynomial_mem_supported (c : Bool) (q : indexed_int_mv_polynomial 𝒞 d₀ d') :
    branch_polynomial_hom K c q ∈ supported K (boolean_relation_terms c) := by
  unfold branch_polynomial_hom
  refine eval_mem_supported K q _ fun t => ?_
  split_ifs with h
  · exact supported_of_left_tag K (left_tag_of_boolean_tag h)
  · exact Subalgebra.zero_mem _

private theorem eval_mem_branch_supported {c : Bool} (q : Polynomial (relation_bool_polynomial_ring 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (boolean_relation_terms c)) {z : relation_bool_polynomial_ring 𝒞 d₀ d' K}
    (hz : z ∈ supported K (boolean_relation_terms c)) : q.eval z ∈ supported K (boolean_relation_terms c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem eval_branch_mem_supported (c : Bool) (q : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    {z : relation_bool_polynomial_ring 𝒞 d₀ d' K} (hz : z ∈ supported K (boolean_relation_terms c)) :
    (q.map (branch_polynomial_hom K c)).eval z ∈ supported K (boolean_relation_terms c) :=
  eval_mem_branch_supported K _ (fun n => by rw [Polynomial.coeff_map]; exact branch_polynomial_mem_supported K c _) hz

private theorem polynomial_bool_case (c : Bool) : block_coordinate_point (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (boolean_relation_terms c) :=
  eval_branch_mem_supported K c _ (inr_mem_range_sum_map_iff K c false)

private theorem denominator_polynomial_identity (c : Bool) :
    boolean_coordinate (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (boolean_relation_terms c) :=
  eval_branch_mem_supported K c _ (polynomial_bool_case K c)

private theorem branch_prime_integer_condition (p : ℕ) [Fact p.Prime] (c : Bool) :
    prime_coordinate_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (boolean_relation_terms c) := by
  refine eval_mem_supported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, coordinate_polynomial_of_bool]
    split_ifs
    · exact supported_of_left_tag K (by simp [has_left_tag, rational_basis_coordinate])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, prime_coordinate_component]
    split_ifs
    · exact tagged_substitution_mem_support K p (by simp [has_left_tag, rational_basis_coordinate])
    · exact Subalgebra.zero_mem _
  · exact polynomial_bool_case K c

private theorem branch_prime_parameter_condition (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    indexed_prime_coordinate (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (boolean_relation_terms c) := by
  refine eval_mem_supported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, parameter_coordinate_polynomial]
    split_ifs
    · exact supported_of_left_tag K (by simp [has_left_tag, number_field_coordinate])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, indexed_prime_component]
    split_ifs
    · exact tagged_substitution_mem_support K p (by simp [has_left_tag, number_field_coordinate])
    · exact Subalgebra.zero_mem _
  · exact polynomial_bool_case K c

private theorem branch_prime_term_condition (p : ℕ) [Fact p.Prime] (c : Bool) (w : RelationTerm 𝒞.depth ⊕ Unit) :
    relation_term_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (boolean_relation_terms c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then theta_coordinate K c a else prime_coordinate_vector K p c a) ∈ _
    split_ifs
    · exact eval_branch_mem_supported K c _ (polynomial_bool_case K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (eval_branch_mem_supported K c _ (polynomial_bool_case K c)) _)
        (Subalgebra.neg_mem _ (branch_prime_integer_condition K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (denominator_polynomial_identity K c) _) (branch_prime_parameter_condition K p c a))
  · exact eval_branch_mem_supported K c _ (inr_mem_range_sum_map_iff K c false)
  · exact Subalgebra.pow_mem _ (denominator_polynomial_identity K c) _

private theorem branch_prime_polynomial_atlas {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 K 𝒞.depth) :
    prime_polynomial_atlas (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (boolean_relation_terms c) := by
  unfold prime_polynomial_atlas
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (eval_branch_mem_supported K c _ (polynomial_bool_case K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (eval_branch_mem_supported K c _ (inr_mem_range_sum_map_iff K c false)) _)
    (aeval_mem_supported K _ _ (branch_prime_term_condition K p c))

end h_arg_2409

section h_arg_1075

variable (K : Type) [CommRing K]

def branch_relation_term (c : Bool) : RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') := ⟨(den c, 0), by simp [finite_ball_iteration_bound]⟩

def atlas_polynomial_hom :
    relation_bool_polynomial_ring 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem split_monomial_formula (m : (RelationTerm (finite_ball_iteration_bound 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    atlas_polynomial_hom K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [atlas_polynomial_hom, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem coeff_eq_filtered_monomial_sum (E : relation_bool_polynomial_ring 𝒞 d₀ d' K) (k : ℕ) :
    (atlas_polynomial_hom K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [split_monomial_formula, Polynomial.coeff_monomial]

end h_arg_1075

theorem prime_atlas_variable_condition {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth} :
    ∀ w ∈ (prime_polynomial_atlas (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (PrimeLocalAnalysis.padic_matrix_set_transform p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → has_left_tag c v.1.1 := by
  intro w hw v wed_100
  exact (mem_supported.mp (branch_prime_polynomial_atlas _ g a b a₀ c P)) hw v wed_100

theorem coordinate_polynomial_degree_bound {K : Type} [Field K] (c : Bool) (D : ℕ) (E : relation_bool_polynomial_ring 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (wed_100 : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → has_left_tag c v.1.1) :
    ∃ H : Polynomial (Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, has_left_tag c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (finite_ball_iteration_bound 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * witt_atlas_eval K c x r E := by
  classical
  set n : Pol_101 K (finite_ball_iteration_bound 𝒞 d₀ d') := X (branch_relation_term c) with hn
  set Q := atlas_polynomial_hom K E with hQ
  have h_lt_1096 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, coeff_eq_filtered_monomial_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have h_le_3407 : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, coeff_eq_filtered_monomial_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have h_mem_1964 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, has_left_tag c v.1.1 := by
    intro k j v h_loc_18550
    rw [hQ, coeff_eq_filtered_monomial_sum, Polynomial.finsetSum_coeff] at h_loc_18550
    obtain ⟨m, hm, h_loc_18550⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h_loc_18550)
    split_ifs at h_loc_18550 with h1
    · rw [Polynomial.coeff_monomial] at h_loc_18550
      split_ifs at h_loc_18550 with h2
      · obtain ⟨d, hd, h_loc_15804⟩ := (mem_vars_iff_mem_support v).mp h_loc_18550
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at h_loc_15804
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h_loc_15804⟩
        exact wed_100 (Sum.inl v) hw v rfl
      · simp at h_loc_18550
    · simp at h_loc_18550
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (h_le_3407 k)
  · intro j v wed_100
    rw [Polynomial.finsetSum_coeff] at wed_100
    obtain ⟨k, _, wed_100⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ wed_100)
    rw [Polynomial.coeff_mul_C] at wed_100
    rcases Finset.mem_union.mp (vars_mul _ _ wed_100) with wed_100 | wed_100
    · exact h_mem_1964 k j v wed_100
    · have polynomial_span_condition_holds := vars_pow _ _ wed_100
      rw [hn, vars_X, Finset.mem_singleton] at polynomial_span_condition_holds
      subst polynomial_span_condition_holds
      exact denominator_has_left_tag c
  · intro p _ S _ _ x r form_nonneg_of_mem
    set φ := (ev K (finite_ball_iteration_bound 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (witt_atlas_eval K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (atlas_polynomial_hom K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [atlas_polynomial_hom, witt_atlas_eval, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [atlas_polynomial_hom, witt_atlas_eval, hφ, ev]
        · cases u <;> simp [atlas_polynomial_hom, witt_atlas_eval, hφ, ev]
    have hle_121 : witt_atlas_eval K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have h_lt_594 : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h_lt_1096)
    rw [hle_121, Polynomial.eval₂_eq_sum_range' _ h_lt_594, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h_ne_93 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h_loc_12324 : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, h_loc_12324, pow_sub₀ _ form_nonneg_of_mem h_ne_93, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end w_arith.AbelianHeights_1
