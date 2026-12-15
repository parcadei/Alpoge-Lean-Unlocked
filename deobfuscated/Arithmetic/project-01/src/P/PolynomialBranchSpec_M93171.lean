module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PrimePowerElimination

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

section projective_valuation_matrix_condition

theorem weighted_homogeneous_aeval_scale {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem teichmuller_mul_coeff_one {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have trace_bound_of_entry_bounds : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, trace_bound_of_entry_bounds, ← h0, add_zero, mul_comm]

theorem map_weighted_coeff {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (weighted_coeff c d h) = weighted_coeff (c.map f) d (h.map f) := by
  unfold weighted_coeff polynomial_multiplication_matrix truncated_coefficient_vector
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem multiset_eq_of_root_conditions {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (scaled_root_bound : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have eva_108 : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots eva_108).2 (scaled_root_bound σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end projective_valuation_matrix_condition

section h_arg_1075

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem multiindex_size_add (a b : ι →₀ ℕ) :
    multiindex_size T (a + b) = multiindex_size T a + multiindex_size T b := by
  unfold multiindex_size
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem multiindex_size_single_of_not_mem {n : ι} (hn : ¬ T n) (k : ℕ) :
    multiindex_size T (Finsupp.single n k) = 0 := by
  unfold multiindex_size
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem exists_support_matching_multiindex (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (polynomial_bound_succ_1 T n D E).support) :
    ∃ m ∈ E.support, multiindex_size T' m' = multiindex_size T' m := by
  classical
  unfold polynomial_bound_succ_1 at hm'
  obtain ⟨m, hm, h_lt_340⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset h_lt_340
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, multiindex_size_add, multiindex_size_single_of_not_mem T' hn, add_zero]⟩

theorem aeval_homogenization_2 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, multiindex_size T m ≤ D) :
    aeval x (polynomial_bound_succ_1 T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have wed_100 : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [polynomial_bound_succ_1, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have height_bound_prod : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ multiindex_size T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, multiindex_size, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [height_bound_prod]
  have hD' : x n ^ D * v ^ multiindex_size T m = x n ^ (D - multiindex_size T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, wed_100, one_pow, mul_one]
  rw [← hD']
  ring

end h_arg_1075

section PrimeFamilyCompatibility

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem boolean_tag_exclusion :
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxiliary_number_field_polynomial) ∧
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxiliary_number_field_polynomial) ∧
    (¬ is_right_left_right (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ is_right_left_right (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ is_right_left_right (𝒞 := 𝒞) (d₀ := d₀) (d' := d') auxiliary_number_field_polynomial) := by
  simp [has_boolean_tag, is_right_left_right, den, auxiliary_number_field_polynomial]

theorem boolean_tags_exclude_branch (t : number_field_polynomial_2 𝒞 d₀ d') :
    (has_boolean_tag true t → ¬ has_boolean_tag false t) ∧ (has_boolean_tag true t → ¬ is_right_left_right t) ∧
    (has_boolean_tag false t → ¬ is_right_left_right t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [has_boolean_tag, is_right_left_right]

theorem normalized_witt_coordinate (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (t : number_field_polynomial_2 𝒞 d₀ d') :
    ((if is_right_left_right t then
        (if has_boolean_tag false t then
          (if has_boolean_tag true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if has_boolean_tag true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x auxiliary_number_field_polynomial)
      else
        (if has_boolean_tag false t then
          (if has_boolean_tag true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if has_boolean_tag true t then x t * Ring.inverse (x (den true)) else x t))) =
      polynomial_witt_coordinate x t) ∧
    ((if has_boolean_tag true t then
        (if has_boolean_tag false t then
          (if is_right_left_right t then x t * Ring.inverse (x auxiliary_number_field_polynomial) else x t) *
            Ring.inverse (x (den false))
          else (if is_right_left_right t then x t * Ring.inverse (x auxiliary_number_field_polynomial) else x t)) *
            Ring.inverse (x (den true))
      else
        (if has_boolean_tag false t then
          (if is_right_left_right t then x t * Ring.inverse (x auxiliary_number_field_polynomial) else x t) *
            Ring.inverse (x (den false))
          else (if is_right_left_right t then x t * Ring.inverse (x auxiliary_number_field_polynomial) else x t))) =
      polynomial_witt_coordinate x t) := by
  obtain ⟨h12, h13, h23⟩ := boolean_tags_exclude_branch t
  unfold polynomial_witt_coordinate
  by_cases h1 : has_boolean_tag true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : has_boolean_tag false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : is_right_left_right t <;> simp [h1, h2, h3]

theorem witt_eval_eq_aeval (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    witt_eval_hom x E = aeval (polynomial_witt_coordinate x) E := by
  simp [witt_eval_hom, aeval_def, algebraMap_int_eq]

theorem witt_unit_power_factor (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial)) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (transform_polynomial E) = u * witt_eval_hom x E := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le, -, -, -⟩ := boolean_tag_exclusion (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : number_field_polynomial_2 𝒞 d₀ d' → Prop} [DecidablePred T] (n : number_field_polynomial_2 𝒞 d₀ d')
      (F : indexed_int_mv_polynomial 𝒞 d₀ d'), polynomial_condition_succ T n F = polynomial_bound_succ_1 T n (F.support.sup (multiindex_size T)) F :=
    fun _ _ => rfl
  unfold transform_polynomial
  rw [hI, aeval_homogenization_2 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_homogenization_2 _ _ _ (by simpa [shifted_commutator_sandwich_eq_zero] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_homogenization_2 _ _ _ (by simpa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, card_orthogonal_set_le] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, card_orthogonal_set_le, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, witt_eval_eq_aeval]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, card_orthogonal_set_le] using (normalized_witt_coordinate x t).1

theorem witt_eval_eq_unit_mul (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial)) (E E' : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (extension_compositum E E') = u * witt_eval_hom x E ∧
      aeval x (extension_compositum E' E) = u * witt_eval_hom x E' := by
  obtain ⟨-, -, -, -, connected_invariant_open_comparison, -, differential_generating_system_seven, differential_generating_system_2, -⟩ := boolean_tag_exclusion (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : indexed_int_mv_polynomial 𝒞 d₀ d'), aeval x (extension_compositum F F') =
      x auxiliary_number_field_polynomial ^ max (degree_in_variables is_right_left_right F) (degree_in_variables is_right_left_right F') *
      (x (den false) ^ max (degree_in_variables (has_boolean_tag false) F)
          (degree_in_variables (has_boolean_tag false) F') *
        (x (den true) ^ max (degree_in_variables (has_boolean_tag true) F)
          (degree_in_variables (has_boolean_tag true) F') * witt_eval_hom x F)) := by
    intro F F'
    unfold extension_compositum
    have h1 : ∀ m ∈ F.support, multiindex_size (has_boolean_tag true) m ≤
        max (degree_in_variables (has_boolean_tag true) F) (degree_in_variables (has_boolean_tag true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (polynomial_bound_succ_1 (has_boolean_tag true) (den true)
        (max (degree_in_variables (has_boolean_tag true) F) (degree_in_variables (has_boolean_tag true) F'))
          F).support, multiindex_size (has_boolean_tag false) m ≤
        max (degree_in_variables (has_boolean_tag false) F)
          (degree_in_variables (has_boolean_tag false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := exists_support_matching_multiindex _ _ connected_invariant_open_comparison _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (polynomial_bound_succ_1 (has_boolean_tag false) (den false)
        (max (degree_in_variables (has_boolean_tag false) F) (degree_in_variables (has_boolean_tag false) F'))
        (polynomial_bound_succ_1 (has_boolean_tag true) (den true)
          (max (degree_in_variables (has_boolean_tag true) F) (degree_in_variables (has_boolean_tag true) F'))
            F)).support, multiindex_size is_right_left_right m ≤
        max (degree_in_variables is_right_left_right F) (degree_in_variables is_right_left_right F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := exists_support_matching_multiindex _ _ differential_generating_system_seven _ _ hm
      obtain ⟨m₀, hm₀, lie_bracket_eq_zero_of_ne⟩ := exists_support_matching_multiindex _ _ differential_generating_system_2 _ _ hm₁
      rw [he, lie_bracket_eq_zero_of_ne]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [aeval_homogenization_2 _ _ _ h₃ _ _ h3, aeval_homogenization_2 _ _ _ (by simpa [differential_generating_system_seven] using h₂) _ _ h2,
      aeval_homogenization_2 _ _ _ (by simpa [differential_generating_system_2, connected_invariant_open_comparison] using h₁) _ _ h1, witt_eval_eq_aeval]
    simp only [connected_invariant_open_comparison, differential_generating_system_seven, differential_generating_system_2, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [connected_invariant_open_comparison, differential_generating_system_seven, differential_generating_system_2] using (normalized_witt_coordinate x t).2))
  refine ⟨x auxiliary_number_field_polynomial ^ max (degree_in_variables is_right_left_right E) (degree_in_variables is_right_left_right E') *
      (x (den false) ^ max (degree_in_variables (has_boolean_tag false) E)
        (degree_in_variables (has_boolean_tag false) E') *
      x (den true) ^ max (degree_in_variables (has_boolean_tag true) E)
        (degree_in_variables (has_boolean_tag true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (degree_in_variables is_right_left_right E'),
      max_comm (degree_in_variables (has_boolean_tag false) E'),
      max_comm (degree_in_variables (has_boolean_tag true) E')]
    ring

theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold branch_polynomial
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def witt_polynomial_eval_hom (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (witt_eval_hom x))

theorem witt_eval_eq_zero_of_branch_root (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, witt_eval_hom x (polynomial_coefficient_vector c h k) = 0)
    (hρ : ((branch_polynomial c).map (witt_eval_hom x)).eval ρ = 0) : witt_polynomial_eval_hom x ρ h = 0 := by
  have hm := polynomial_branch_spec (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have exists_weighted_homogeneous_monic_relation : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold branch_polynomial
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have house_zero_2 : (h %ₘ branch_polynomial c).map (witt_eval_hom x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := exists_weighted_homogeneous_monic_relation
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [witt_polynomial_eval_hom, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, house_zero_2, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end PrimeFamilyCompatibility

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth}

theorem aeval_weighted_scale_1 {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  weighted_homogeneous_aeval_scale (𝒞.weighted_homogeneous_2 f) μ y

theorem eval_teichmuller_scale (hP : 𝒞.cone_polynomial_condition p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (u : S) (z : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.weighted_norm_mul_le l * z l) (P f) =
      u ^ (p * e + b) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : Ari_102.Pri_101.PolynomialElimination_2.RelationTerm 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.weighted_norm_mul_le v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, teichmuller_mul_coeff_one, ← pow_mul]
      simp
  have h := weighted_homogeneous_aeval_scale (hP.1 f).1 u
    (fun v : Ari_102.Pri_101.PolynomialElimination_2.RelationTerm 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem eval_witt_unit_scale (hP : 𝒞.cone_polynomial_condition p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.DifferentialGenericPoint y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.weighted_norm_mul_le l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.weighted_norm_mul_le l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, eval_teichmuller_scale hP f, (hP.2 S y hy).2 f _ ht]

theorem witt_cone_comparison (hP : 𝒞.cone_polynomial_condition p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.DifferentialGenericPoint y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (fun l => μ ^ 𝒞.weighted_norm_mul_le l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f) :=
    fun f => eval_witt_unit_scale hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have h_loc_23187 : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [aeval_weighted_scale_1] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have h_le_5329 : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [h_loc_23187, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have exists_root_action_scalar : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have grading_compatibility_of_conjugation : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth y (P f₀) := by
    rw [← h_le_5329]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * grading_compatibility_of_conjugation -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * exists_root_action_scalar

end Sections

end w_arith.AbelianHeights_1.PrimePowerElimination
