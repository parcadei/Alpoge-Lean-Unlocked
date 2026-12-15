module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

section h_arg_1075

variable {ι A : Type} [CommRing A]

private lemma monomial_factor_normalized (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ multiindex_size T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, multiindex_size, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma successor_polynomial_evaluation (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (polynomial_condition_succ T n E) =
      f n ^ E.support.sup (multiindex_size T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [polynomial_condition_succ, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), monomial_factor_normalized T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := multiindex_size T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end h_arg_1075

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma not_right_left_right_of_boolean_tag {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'}
    (h : has_boolean_tag c t) : ¬ is_right_left_right t := by
  rcases t with ⟨c', v⟩ | t
  · simp [is_right_left_right]
  · simp [has_boolean_tag] at h

private lemma not_tagged_false {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag true t) :
    ¬ has_boolean_tag false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [has_boolean_tag] at h
  · simp only [has_boolean_tag] at h ⊢
    simp [h]
  · simp [has_boolean_tag] at h

private lemma den_not_has_boolean_tag (c c' : Bool) :
    ¬ has_boolean_tag c (den c' : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [has_boolean_tag, den]

private lemma auxiliary_not_boolean (c : Bool) :
    ¬ has_boolean_tag c (auxiliary_number_field_polynomial : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [has_boolean_tag, auxiliary_number_field_polynomial]

private lemma auxiliary_not_right_left : ¬ is_right_left_right (auxiliary_number_field_polynomial : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [is_right_left_right, auxiliary_number_field_polynomial]

private lemma witt_unit_power_factor (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x auxiliary_number_field_polynomial)) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (transform_polynomial E) = k * witt_eval_hom x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : number_field_polynomial_2 𝒞 d₀ d' → WittVector p S,
      g = fun t => if has_boolean_tag true t then polynomial_witt_coordinate x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : number_field_polynomial_2 𝒞 d₀ d' → WittVector p S,
      g = fun t => if is_right_left_right t then x t else polynomial_witt_coordinate x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [den_not_has_boolean_tag, ↓reduceIte]
  have v₂ : g₂ auxiliary_number_field_polynomial = x auxiliary_number_field_polynomial := by
    rw [hg₂]
    simp only [auxiliary_not_right_left, polynomial_witt_coordinate, auxiliary_not_boolean, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if has_boolean_tag true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : has_boolean_tag true t
    · simp only [h, polynomial_witt_coordinate, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if has_boolean_tag false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : has_boolean_tag false t
    · have h₁ := not_right_left_right_of_boolean_tag h
      have h₂ : ¬ has_boolean_tag true t := fun h' => not_tagged_false h' h
      simp only [h, h₁, h₂, polynomial_witt_coordinate, ↓reduceIte]
    · by_cases h' : is_right_left_right t
      · have h₂ : ¬ has_boolean_tag true t := fun h'' => not_right_left_right_of_boolean_tag h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : has_boolean_tag true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, polynomial_witt_coordinate, ↓reduceIte]
  have e₃ : ∀ t, polynomial_witt_coordinate x t =
      if is_right_left_right t then g₂ t * Ring.inverse (g₂ auxiliary_number_field_polynomial) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : is_right_left_right t
    · have h₁ : ¬ has_boolean_tag true t := fun h' => not_right_left_right_of_boolean_tag h' h
      have h₂ : ¬ has_boolean_tag false t := fun h' => not_right_left_right_of_boolean_tag h' h
      simp only [h, h₁, h₂, polynomial_witt_coordinate, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have finite_index_system_data : IsUnit (g₂ auxiliary_number_field_polynomial) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, transform_polynomial, successor_polynomial_evaluation _ _ _ x g₁ ht e₁,
    successor_polynomial_evaluation _ _ _ g₁ g₂ u₁ e₂, successor_polynomial_evaluation _ _ _ g₂ (polynomial_witt_coordinate x) finite_index_system_data e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma units_of_witt_mul_coeff_zero {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma map_weighted_coeff {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (weighted_coeff c d h) = weighted_coeff (c.map f) d (h.map f) := by
  unfold weighted_coeff
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomial_multiplication_matrix, truncated_coefficient_vector,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma weighted_coeff_eq_zero_of_dvd {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (h_loc_3709 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    weighted_coeff c c.natDegree h = 0 := by
  unfold weighted_coeff
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, h_loc_3709⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree h_loc_3709]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, polynomial_multiplication_matrix, truncated_coefficient_vector, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma separable_of_derivative_weight_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : weighted_coeff c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have h_loc_4405 : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_loc_4405
    exact hc.ne_zero h_loc_4405.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (weighted_coeff_eq_zero_of_dvd hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← h_loc_4405]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← h_loc_4405]
    rw [hs]
    ring

private lemma eq_prod_of_distinct_roots {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (scaled_root_bound : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (scaled_root_bound σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have height_bound_prod := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at height_bound_prod
  rw [← height_bound_prod]
  rfl

private lemma polynomial_branch_spec (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma branch_polynomial_identity_2 (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold branch_polynomial
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem intermediate_field_extension_property_holds : intermediate_field_extension_property := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  simp only [theta_parameter_polynomial, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := units_of_witt_mul_coeff_zero hunit
  obtain ⟨hunit, -⟩ := units_of_witt_mul_coeff_zero hunit
  obtain ⟨hunit, -⟩ := units_of_witt_mul_coeff_zero hunit
  obtain ⟨hden, hnorm⟩ := units_of_witt_mul_coeff_zero hunit
  obtain ⟨hden, h_loc_4251⟩ := units_of_witt_mul_coeff_zero hden
  obtain ⟨h_loc_7497, hfalse⟩ := units_of_witt_mul_coeff_zero hden
  obtain ⟨hnt, exists_bounded_lattice_generators_1⟩ := units_of_witt_mul_coeff_zero hnorm
  obtain ⟨hnt, -⟩ := units_of_witt_mul_coeff_zero hnt
  obtain ⟨hnt, -⟩ := units_of_witt_mul_coeff_zero hnt
  obtain ⟨exists_bounded_lattice_generators_1, -⟩ := units_of_witt_mul_coeff_zero exists_bounded_lattice_generators_1
  obtain ⟨exists_bounded_lattice_generators_1, -⟩ := units_of_witt_mul_coeff_zero exists_bounded_lattice_generators_1
  have hdisc : IsUnit ((MvPolynomial.aeval x (transform_polynomial (weighted_coeff (branch_polynomial c) d'
      (derivative (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [exists_bounded_lattice_generators_1, hnt]
  obtain ⟨k, hk⟩ := witt_unit_power_factor x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_loc_7497.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_loc_4251.ne_zero)
    (weighted_coeff (branch_polynomial c) d' (derivative (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have com_102 := (units_of_witt_mul_coeff_zero hdisc).2
  have h_monic_17 := (polynomial_branch_spec (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)
  have exists_weighted_homogeneous_monic_relation :
      ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).natDegree = d' := by
    rw [(polynomial_branch_spec c).natDegree_map, branch_polynomial_identity_2]
  rw [map_weighted_coeff _ (polynomial_branch_spec c), ← derivative_map] at com_102
  change IsUnit (WittVector.constantCoeff _) at com_102
  rw [map_weighted_coeff _ h_monic_17, ← derivative_map] at com_102
  have hsep := separable_of_derivative_weight_ne_zero (h_monic_17.map _)
    (by rw [h_monic_17.natDegree_map WittVector.constantCoeff, exists_weighted_homogeneous_monic_relation]; exact com_102.ne_zero)
  obtain ⟨ρ, scaled_root_bound, hinj, h_arg_10202⟩ := hroots p S d' _ h_monic_17 exists_weighted_homogeneous_monic_relation hsep
  refine ⟨ρ, eq_prod_of_distinct_roots h_monic_17 exists_weighted_homogeneous_monic_relation ρ ?_ scaled_root_bound, hinj, h_arg_10202⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end w_arith.AbelianHeights_1
