module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2

section h_arg_10888

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_eq_teichmuller_add_verschiebung (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem coeff_one_add_verschiebung (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [witt_eq_teichmuller_add_verschiebung t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_coeff_zero_eval (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem eval_coeff_zero_congr (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [witt_coeff_zero_eval, witt_coeff_zero_eval, ht]

private theorem witt_eval_first_coeff [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := witt_eq_teichmuller_add_verschiebung t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have coefficient_linear_map_3 : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, coefficient_linear_map_3, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := eval_coeff_zero_congr _ hu0
  rw [hsum, coeff_one_add_verschiebung, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end h_arg_10888

section h_arg_14599

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem polynomial_step_eq_self_of_disjoint_support {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : polynomial_condition_succ T n E = E := by
  have h_mem_558 : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, multiindex_size T m = 0 := by
    intro m hm
    unfold multiindex_size Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (h_mem_558 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (multiindex_size T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold polynomial_condition_succ
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem supported_polynomial_step {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : polynomial_condition_succ T n E ∈ supported ℤ (insert n s) := by
  have h_mem_558 : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold polynomial_condition_succ
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact h_mem_558 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem monomial_rescale_subset {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ multiindex_size T m := by
  unfold multiindex_size Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem aeval_succ_eq_pow_mul {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (polynomial_condition_succ T n E) = x n ^ (E.support.sup (multiindex_size T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold polynomial_condition_succ
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : multiindex_size T m ≤ E.support.sup (multiindex_size T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    monomial_rescale_subset T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end h_arg_14599

section NaturalArithmetic

variable {𝒞 : Cone} {d₀ d' : ℕ}

open number_field_polynomial_2

private theorem boolean_label_unique {c c' : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag c t)
    (h' : has_boolean_tag c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [has_boolean_tag]

private theorem not_right_left_right {c : Bool} {t : number_field_polynomial_2 𝒞 d₀ d'} (h : has_boolean_tag c t) :
    ¬ is_right_left_right t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [has_boolean_tag, is_right_left_right]

private theorem den_not_has_boolean_tag (c c' : Bool) :
    ¬ has_boolean_tag c (den c' : number_field_polynomial_2 𝒞 d₀ d') := by
  simp [has_boolean_tag, den]

private theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem branch_polynomial_identity_1 (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_transform_eq_pow_mul (c : Bool) {E : indexed_int_mv_polynomial 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | has_boolean_tag c t}) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (transform_polynomial E) = x (den c) ^ N * witt_eval_hom x E := by
  have h_mem_558 : (E.vars : Set (number_field_polynomial_2 𝒞 d₀ d')) ⊆ {t | has_boolean_tag c t} :=
    mem_supported.mp hE
  have h_loc_4251 : polynomial_condition_succ is_right_left_right auxiliary_number_field_polynomial E = E :=
    polynomial_step_eq_self_of_disjoint_support _ hE fun i hi => not_right_left_right hi
  have com_102 : aeval (fun i => if has_boolean_tag c i then x i * Ring.inverse (x (den c)) else x i) E =
      witt_eval_hom x E := by
    rw [witt_eval_hom, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : has_boolean_tag c i :=
      h_mem_558 ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ has_boolean_tag true i := fun h => absurd (boolean_label_unique hci h) (by decide)
      simp [polynomial_witt_coordinate, hci, hnt]
    · simp [polynomial_witt_coordinate, hci]
  unfold transform_polynomial
  rw [h_loc_4251]
  cases c
  · have hmem := supported_polynomial_step (has_boolean_tag false) (n := den false) hE
    rw [polynomial_step_eq_self_of_disjoint_support (has_boolean_tag true) hmem, aeval_succ_eq_pow_mul _ x hu]
    · exact ⟨_, by rw [com_102]⟩
    · rintro i (rfl | hi)
      · exact den_not_has_boolean_tag _ _
      · exact fun h => absurd (boolean_label_unique hi h) (by decide)
  · rw [polynomial_step_eq_self_of_disjoint_support (has_boolean_tag false) hE, aeval_succ_eq_pow_mul _ x hu]
    · exact ⟨_, by rw [com_102]⟩
    · exact fun i hi h => absurd (boolean_label_unique hi h) (by decide)

private theorem block_substitution_branch (g : ℕ) (c : Bool) (k : Fin d') :
    polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t} := by
  set B := supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag c t}
  have hX : ∀ t : number_field_polynomial_2 𝒞 d₀ d', has_boolean_tag c t → (X t : indexed_int_mv_polynomial 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let com_124 : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (rational_basis_coordinate c k), hX _ (by simp [has_boolean_tag, rational_basis_coordinate])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (block_coordinate_poly c k), hX _ (by simp [has_boolean_tag, block_coordinate_poly])⟩ *
      Polynomial.X ^ (k : ℕ)
  let valuation_bound_polynomial_eval : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (indexed_field_polynomial c k), hX _ (by simp [has_boolean_tag, indexed_field_polynomial])⟩ *
      Polynomial.X ^ (k : ℕ)
  have parabolic_automorphism_and_mul_inv : com_124.map (algebraMap B (indexed_int_mv_polynomial 𝒞 d₀ d')) = bool_indexed_auxiliary_polynomial c := by
    simp [com_124, bool_indexed_auxiliary_polynomial, Polynomial.map_sum]
  have h_loc_19295 : mc'.map (algebraMap B (indexed_int_mv_polynomial 𝒞 d₀ d')) = branch_polynomial c := by
    simp [mc', branch_polynomial, Polynomial.map_sum]
  have hpe : valuation_bound_polynomial_eval.map (algebraMap B (indexed_int_mv_polynomial 𝒞 d₀ d')) = branch_polynomial_1 c := by
    simp [valuation_bound_polynomial_eval, branch_polynomial_1, polynomial_of_vector_1, Polynomial.map_sum]
  have h_monic_17 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((com_124.comp valuation_bound_polynomial_eval) %ₘ mc').map (algebraMap B (indexed_int_mv_polynomial 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ h_monic_17, Polynomial.map_comp, parabolic_automorphism_and_mul_inv, h_loc_19295, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end NaturalArithmetic

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open number_field_polynomial_2 Polynomial

private theorem block_substitution_vanishing {g : ℕ} {c : Bool}
    {x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S}
    (h_mem_1036 : ∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ = 0) :
    ((bool_indexed_auxiliary_polynomial c).map (witt_eval_hom x)).eval (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := aeval_transform_eq_pow_mul c (block_substitution_branch g c k) x hu
    have h := h_mem_1036 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have h_monic_17 := polynomial_branch_spec (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((bool_indexed_auxiliary_polynomial c).comp (branch_polynomial_1 c) %ₘ branch_polynomial c).map (witt_eval_hom x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_monic_17)
        ((branch_polynomial_identity_1 c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ h_monic_17, modByMonic_eq_zero_iff_dvd (h_monic_17.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem ev_eq_of_truncate_eq (y y' : WittCoordinateLift p ι S) (F : Pol_101 K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open number_field_polynomial_2 in
public theorem prime_field_polynomial_condition_1 : eval_witt_eq_of_coeff_zero_eq := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' h_mem_1036 hu hρ h_loc_17569 h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have h_loc_17464 : (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ).coeff 0 =
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ').coeff 0 := eval_coeff_zero_congr _ h0
  have hD : (((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map (witt_eval_hom x)).eval
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map (witt_eval_hom x)).eval
        (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ')).coeff 0 := eval_coeff_zero_congr _ h_loc_17464
  have hy0 : ∀ v, (lift_witt_coordinates c x ρ v).coeff 0 = (lift_witt_coordinates c x ρ' v).coeff 0 :=
    fun v => eval_coeff_zero_congr _ h0
  have hB0 : ∀ f, (((extension_polynomial_1 c f).map (witt_eval_hom x)).eval ρ).coeff 0 =
      (((extension_polynomial_1 c f).map (witt_eval_hom x)).eval ρ').coeff 0 := fun f => eval_coeff_zero_congr _ h0
  have h_loc_7890 : (∀ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (lift_witt_coordinates c x ρ) (P f) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (lift_witt_coordinates c x ρ') (P f)) →
      eval_witt_coordinate_1 g a b a₀ c P x ρ = eval_witt_coordinate_1 g a b a₀ c P x ρ' := by
    intro exi_115
    simp only [eval_witt_coordinate_1, hD, hB0, exi_115, hy0]
  by_cases hD0 : (((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map (witt_eval_hom x)).eval
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine h_loc_7890 fun f => ev_eq_of_truncate_eq _ _ _ fun m hm v wed_100 => ?_
      have hw : Finsupp.weight (fun v : Pri_101.PolynomialElimination_2.RelationTerm 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have h_cont_63 : m v ≠ 0 := Finsupp.mem_support_iff.mp wed_100
      have h_loc_13319 : v.1.2 = 0 := by
        have := hw v wed_100
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left h_cont_63
      rw [h_loc_13319]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [eval_witt_coordinate_1, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have h_ne_zero_577 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [eval_witt_coordinate_1, ← hD, hD0, zero_pow h_ne_zero_577, zero_mul]
  · have hC := block_substitution_vanishing h_mem_1036 hu' hρ
    have hC' := block_substitution_vanishing h_mem_1036 hu' h_loc_17569
    have e1 := witt_eval_first_coeff ((bool_indexed_auxiliary_polynomial c).map (witt_eval_hom x))
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ)
    have e2 := witt_eval_first_coeff ((bool_indexed_auxiliary_polynomial c).map (witt_eval_hom x))
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← h_loc_17464, ← hD] at e2
    have h_loc_455 : (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ).coeff 1 =
        (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have hei_109 : ∀ (a' : 𝒞.θ) (r : WittVector p S), lift_witt_coordinates c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (witt_eval_hom x (X (number_field_coordinate c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((branch_polynomial_1 c).map (witt_eval_hom x)).eval r) := by
      intro a' r
      simp [lift_witt_coordinates, frame_rank_coordinates, extension_coordinate_polynomial, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine h_loc_7890 fun f => ev_eq_of_truncate_eq _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (lift_witt_coordinates c x ρ (Sum.inl a')).coeff 1 = (lift_witt_coordinates c x ρ' (Sum.inl a')).coeff 1
        rw [hei_109, hei_109]
        conv_lhs => rw [witt_eval_first_coeff]
        conv_rhs => rw [witt_eval_first_coeff]
        rw [← h_loc_17464, h_loc_455, eval_coeff_zero_congr (Polynomial.derivative _) h_loc_17464]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end w_arith.AbelianHeights_1
