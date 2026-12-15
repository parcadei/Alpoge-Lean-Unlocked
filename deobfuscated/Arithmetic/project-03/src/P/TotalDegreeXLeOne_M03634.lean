module
public import P.InrMemRangeSumMapIff_M90375
public import P.WittConstantCoeffEval_M30312

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_arg_3210

private theorem total_degree_bind_le {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem total_degree_int_cast_1 {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem total_degree_eval_le {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem coeff_total_degree_le {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem nat_degree_sum_le {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem total_degree_coeff_sum_le {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (coeff_total_degree_le f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem nat_degree_sum_monomials_le_1 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (nat_degree_sum_le f))

private theorem derivative_coeff_total_degree_le {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem quadratic_coordinate_total_degree_le (t : number_field_polynomial_2 𝒞 d₀ d') :
    (polynomial_coordinate_2 K t : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [polynomial_coordinate_component, signed_polynomial_family, totalDegree_X]

private theorem total_degree_branch_coordinate_le (c : Bool) (t : number_field_polynomial_2 𝒞 d₀ d') :
    (if has_boolean_tag c t then polynomial_coordinate_2 K t else (0 : relation_bool_polynomial_ring 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact quadratic_coordinate_total_degree_le K t
  · simp

private theorem total_degree_branch_map_le (c : Bool) (q : indexed_int_mv_polynomial 𝒞 d₀ d') :
    (branch_polynomial_hom K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine total_degree_bind_le _ (fun r => total_degree_int_cast_1 r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if has_boolean_tag c j then polynomial_coordinate_2 K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (total_degree_branch_coordinate_le K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem branch_eval_total_degree_le_1 (c : Bool) (q : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    (x : relation_bool_polynomial_ring 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (branch_polynomial_hom K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine total_degree_eval_le _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (total_degree_branch_map_le K c _).trans (by have := hq n; omega)

private theorem total_degree_x_le_one (t : number_field_polynomial_2 𝒞 d₀ d') :
    (X t : indexed_int_mv_polynomial 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem linear_coordinate_total_degree_le : (ternary_coordinate_polynomial_1 K : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [ternary_coordinate_polynomial_1, totalDegree_X]

private theorem coordinate_total_degree_le (c : Bool) :
    (block_coordinate_point K c : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := branch_eval_total_degree_le_1 K c (branch_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) c) (ternary_coordinate_polynomial_1 K) d' 1
    (coeff_total_degree_le _ 1 fun k => total_degree_x_le_one _) (nat_degree_sum_le _)
    (linear_coordinate_total_degree_le K)
  unfold block_coordinate_point
  omega

private theorem branch_eval_total_degree_le (c : Bool) (q : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (branch_polynomial_hom K c)).eval (block_coordinate_point K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  branch_eval_total_degree_le_1 K c q _ d₀ (d' + 2) hq hD (coordinate_total_degree_le K c)

private theorem auxiliary_polynomial_coeff (c : Bool) (n : ℕ) :
    ((bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  total_degree_coeff_sum_le _ 1 (fun _ => total_degree_x_le_one _) n

private theorem auxiliary_polynomial_degree (c : Bool) :
    (bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := nat_degree_sum_monomials_le_1 _

private theorem auxiliary_total_degree_le_1 (c : Bool) :
    (boolean_coordinate K c : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := auxiliary_polynomial_degree (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact branch_eval_total_degree_le K c _ (derivative_coeff_total_degree_le _ 1 (auxiliary_polynomial_coeff c))
    (by omega)

private theorem parameter_total_degree_le (c : Bool) (a : 𝒞.θ) :
    (theta_coordinate K c a : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  branch_eval_total_degree_le K c _ (coeff_total_degree_le _ 1 fun _ => total_degree_x_le_one _)
    (nat_degree_sum_le _)

private theorem branch_derivative_bound (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (branch_polynomial_hom K c)).eval (block_coordinate_point K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  branch_eval_total_degree_le K c _ (derivative_coeff_total_degree_le _ 1
      (coeff_total_degree_le _ 1 fun _ => total_degree_x_le_one _))
    (by
      have h1 : (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        nat_degree_sum_le _
      have h2 := Polynomial.natDegree_derivative_le (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem total_degree_branch_relation_le (c : Bool) (j : 𝒞.η) :
    (coordinate_of_index K c j : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := branch_eval_total_degree_le_1 K c (polynomial_of_vector_1 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (paired_polynomial_variable c j k))
    (ternary_coordinate_polynomial_1 K) d' 1 (coeff_total_degree_le _ 1 fun k => total_degree_x_le_one _)
    (nat_degree_sum_le _) (linear_coordinate_total_degree_le K)
  unfold coordinate_of_index
  omega

private theorem coordinate_total_degree_le_2 (c : Bool) (f : 𝒞.Φ) :
    (phi_coordinate K c f : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := branch_eval_total_degree_le_1 K c (extension_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) c f)
    (ternary_coordinate_polynomial_1 K) d' 1 (coeff_total_degree_le _ 1 fun k => total_degree_x_le_one _)
    (nat_degree_sum_le _) (linear_coordinate_total_degree_le K)
  unfold phi_coordinate
  omega

private theorem indexed_total_degree_le (p : ℕ) (c : Bool) (t : number_field_polynomial_2 𝒞 d₀ d') :
    (coordinate_of_polynomial K p c t : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold coordinate_of_polynomial
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (signed_polynomial_family K : relation_bool_polynomial_ring 𝒞 d₀ d' K) p
    simp only [polynomial_coordinate_component, signed_polynomial_family, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [polynomial_coordinate_component, signed_polynomial_family, totalDegree_X]
    omega

private theorem total_degree_le_of_coeff_bounds (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → relation_bool_polynomial_ring 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → relation_bool_polynomial_ring 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => block_coordinate_point K c)
      (prime_pair_polynomial p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, bounded_field_representation_one, -⟩ := Classical.choose_spec (polynomial_family_criterion_2 d₀ p)
  refine total_degree_bind_le _ (fun r => total_degree_int_cast_1 r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := bounded_field_representation_one m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have int_109 := coordinate_total_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have spe_100 : m (Sum.inr ()) * (block_coordinate_point K c : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ int_109
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) spe_100
    _ ≤ _ := by nlinarith

end h_arg_3210

section h_arg_11339

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem prime_relation_total_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) :
    (prime_coordinate_1 K p c : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine total_degree_le_of_coeff_bounds K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [coordinate_polynomial_of_bool, dite_eq_left hk]; exact quadratic_coordinate_total_degree_le K _
  · simp only [coordinate_polynomial_of_bool, dite_eq_right hk, totalDegree_one]
  · unfold prime_coordinate_component
    split_ifs
    · exact indexed_total_degree_le K p c _
    · simp

private theorem indexed_prime_relation_total_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (indexed_prime_coordinate K p c a : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine total_degree_le_of_coeff_bounds K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [parameter_coordinate_polynomial, dite_eq_left hk]; exact quadratic_coordinate_total_degree_le K _
  · simp only [parameter_coordinate_polynomial, dite_eq_right hk, totalDegree_zero]
  · unfold indexed_prime_component
    split_ifs
    · exact indexed_total_degree_le K p c _
    · simp

private theorem combined_relation_total_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (prime_coordinate_vector K p c a : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := branch_derivative_bound K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := auxiliary_total_degree_le_1 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := prime_relation_total_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := indexed_prime_relation_total_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold prime_coordinate_vector
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (indexed_extension_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (branch_polynomial_hom K c)).eval (block_coordinate_point K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (boolean_coordinate K c : relation_bool_polynomial_ring 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem aeval_weighted_degree_le {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : Pol_101 K dep)
    (G : RelationTerm dep ⊕ Unit → relation_bool_polynomial_ring 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (atlas_relation_polynomial K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : RelationTerm dep => v.1.2) P + g * W := by
  unfold atlas_relation_polynomial
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (relation_bool_polynomial_ring 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - relation_weight m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : RelationTerm dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : RelationTerm dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - relation_weight m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y exists_weighted_homogeneous_monic_relation
  have := Nat.mul_le_mul_left M hw
  omega

end h_arg_11339

def polynomial_degree_bound_of_parameters (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem polynomial_degree_bound_mono {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    polynomial_degree_bound_of_parameters d₀ d' g e a ≤ polynomial_degree_bound_of_parameters D₀ D' G E A := by
  unfold polynomial_degree_bound_of_parameters
  gcongr

theorem degree_of_atlas_boolean_variable (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth)
    (hP : 𝒞.cone_polynomial_condition p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (prime_polynomial_atlas (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeLocalAnalysis.padic_matrix_set_transform p) p g a b a₀ c P) ≤
      p * polynomial_degree_bound_of_parameters d₀ d' g e a := by
  unfold polynomial_degree_bound_of_parameters
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := PrimeLocalAnalysis.padic_matrix_set_transform p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (relation_term_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then theta_coordinate K c a' else prime_coordinate_vector K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (parameter_total_degree_le K c a').trans (by omega)
      · have level_ne_one : l = 1 := by simp [Cone.depth] at hl; omega
        subst level_ne_one
        exact (combined_relation_total_degree_le              K p c a').trans (by simp [hL])
    · change (coordinate_of_index K c j).totalDegree ≤ _
      exact (total_degree_branch_relation_le K c j).trans (by omega)
  have hW : (relation_term_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [relation_term_coordinates, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (auxiliary_total_degree_le_1 K c))
  have hf : ∀ f, (phi_coordinate K c f ^ p * aeval (relation_term_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (atlas_relation_polynomial K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, h_loc_18223⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (phi_coordinate K c f ^ p : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (coordinate_total_degree_le_2 K c f))
    have h2 := aeval_weighted_degree_le K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) h_loc_18223
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold prime_polynomial_atlas
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have ten_101 := (totalDegree_pow (∑ f, phi_coordinate K c f ^ p * aeval (relation_term_coordinates (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (atlas_relation_polynomial K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have hei_109 : (theta_coordinate K c a₀ ^ (p - a * b) : relation_bool_polynomial_ring 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (parameter_total_degree_le K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add ten_101 hei_109
    _ = _ := by ring

end w_arith.AbelianHeights_1

