module
public import P.DyadicScaleBounds_M53251

@[expose] public section

namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_support_eq (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (w_arith.Roth_1.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, w_arith.Roth_1.wt]

private theorem local_pair_weighted_homogeneous {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (local_pair_of_polynomial p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [local_pair_of_polynomial, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem is_weighted_homogeneous_pderiv {w : Fin 2 → ℕ} {φ : local_pair_relation p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homogeneous_const_mul_1 {w : Fin 2 → ℕ} {φ : local_pair_relation p} {n : ℕ} (c : preserves_product_and_polynomial p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem polynomial_derivative_identity {a b δ : ℕ} {f : local_pair_relation p} (hf : f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ) :
    C (a : preserves_product_and_polynomial p) * (X 0 * pderiv 0 f) + C (b : preserves_product_and_polynomial p) * (X 1 * pderiv 1 f) = C (δ : preserves_product_and_polynomial p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w_arith.Roth_1.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem cast_ne_zero_of_pos_lt_prime {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : preserves_product_and_polynomial p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem dvd_of_dvd_const_mul {c : preserves_product_and_polynomial p} (hc : c ≠ 0) {π f : local_pair_relation p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem prime_first_variable : Prime (X 0 : local_pair_relation p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (preserves_product_and_polynomial p))
  rw [← finSuccEquiv_X_zero (R := preserves_product_and_polynomial p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (preserves_product_and_polynomial p) 1).toMulEquiv).mp h

private theorem rel_prime_of_no_common_prime {x y : local_pair_relation p}
    (h : ∀ π : local_pair_relation p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases has_matrix_derivative_at_ratio : d = 0
  · subst has_matrix_derivative_at_ratio
    exact h _ prime_first_variable (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, h_loc_21278⟩ := WfDvdMonoid.exists_irreducible_factor hd has_matrix_derivative_at_ratio
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (h_loc_21278.trans hdx) (h_loc_21278.trans hdy)

private theorem pderiv_eq_zero_of_dvd {q : local_pair_relation p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra has_matrix_derivative_at_ratio
  have tan_101 : q ≠ 0 := by
    rintro rfl
    exact has_matrix_derivative_at_ratio (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact has_matrix_derivative_at_ratio hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 has_matrix_derivative_at_ratio
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' h_lt_340
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp h_lt_340
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) tan_101 hr0
  rw [← hr] at h1
  omega

private theorem not_dvd_all_pderiv {f π : local_pair_relation p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (szp_100 : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have uniformizer_ne_zero_1 := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply pderiv_eq_zero_of_dvd i
    have hi := szp_100 i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have exists_weighted_homogeneous_monic_relation : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq uniformizer_ne_zero_1 hg0
    have h_lt_26 : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : preserves_product_and_polynomial p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (parabolic_lie_automorphism_exp_of_nilpotent_ad m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => uniformizer_ne_zero_1 (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem linear_dvd_of_common_prime {ℓ f π : local_pair_relation p} (hℓ : ℓ ≠ 0)
    (exists_weighted_homogeneous_monic_relation : ℓ.totalDegree ≤ 1) (hπ : Prime π) (h_arg_13071 : π ∣ ℓ) (h_loc_3000 : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := h_arg_13071
  obtain ⟨g, hg⟩ := h_loc_3000
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have h_le_2070 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at h_le_2070
  have h_loc_21278 : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem exists_dehomogenization_of_degree_le {f : local_pair_relation p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (w_arith.Roth_1.wt 1 1) δ)
    (eq_zero_of_rat_mul_integral : f ≠ 0) : ∃ g : Polynomial (preserves_product_and_polynomial p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 eq_zero_of_rat_mul_integral
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm eva_108
      rw [if_neg, mul_zero]
      intro h1
      apply eva_108
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [weighted_support_eq] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [weighted_support_eq] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem polynomial_condition_implication (h_arg_13538 : binary_polynomial_condition_1) : mvpoly_height_condition := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have h_loc_15676 := hD.exi_138
  have hiso : (local_pair_of_polynomial p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ := local_pair_weighted_homogeneous hD.iso
  have hsq : Squarefree (local_pair_of_polynomial p Φ) := hG.1
  have hF0 : local_pair_of_polynomial p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (local_pair_of_polynomial p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [weighted_support_eq] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : preserves_product_and_polynomial p) ≠ 0 := cast_ne_zero_of_pos_lt_prime (by omega) (by omega)
  have hE := polynomial_derivative_identity (p := p) hiso
  have hM : ∀ π : local_pair_relation p, Prime π → π ∣ pderiv 0 (local_pair_of_polynomial p Φ) → π ∣ pderiv 1 (local_pair_of_polynomial p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ local_pair_of_polynomial p Φ := dvd_of_dvd_const_mul hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact not_dvd_all_pderiv hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have harnack_imaginary_part : a = 1 := by
      have h := hD.eventually_distance_bound_of_rationality
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst harnack_imaginary_part
    subst hab
    have number_field_polynomial_4 := hE
    simp only [Nat.cast_one, map_one, one_mul] at number_field_polynomial_4
    have hw : ∀ l m : ZMod p, (polynomial_pair_relation p l m Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (local_pair_of_polynomial p Φ)).IsWeightedHomogeneous (w_arith.Roth_1.wt 1 1) (δ - 1) :=
        is_weighted_homogeneous_pderiv hiso 0
      have h1 : (pderiv 1 (local_pair_of_polynomial p Φ)).IsWeightedHomogeneous (w_arith.Roth_1.wt 1 1) (δ - 1) :=
        is_weighted_homogeneous_pderiv hiso 1
      unfold polynomial_pair_relation
      exact (weighted_homogeneous_const_mul_1 _ h0).add (weighted_homogeneous_const_mul_1 _ h1)
    have hlo_168 : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (preserves_product_and_polynomial p) t] (local_pair_of_polynomial p Φ) ≠ 0 →
        ∀ π : local_pair_relation p, Prime π → π ∣ polynomial_pair_relation p 1 t Φ → π ∣ local_pair_of_polynomial p Φ → False := by
      intro t exi_115 π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (preserves_product_and_polynomial p) t = s := ⟨_, rfl⟩
      rw [hs] at exi_115
      have hg' : polynomial_pair_relation p 1 t Φ = pderiv 0 (local_pair_of_polynomial p Φ) + C s * pderiv 1 (local_pair_of_polynomial p Φ) := by
        simp only [polynomial_pair_relation, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (local_pair_of_polynomial p Φ) =
          X 0 * (pderiv 0 (local_pair_of_polynomial p Φ) + C s * pderiv 1 (local_pair_of_polynomial p Φ)) - C (δ : preserves_product_and_polynomial p) * local_pair_of_polynomial p Φ := by
        linear_combination (-1 : local_pair_relation p) * number_field_polynomial_4
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (local_pair_of_polynomial p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have h_ne_zero_134 : (C s * X 0 - X 1 : local_pair_relation p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have h_loc_20164 : (C s * X 0 - X 1 : local_pair_relation p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := linear_dvd_of_common_prime h_ne_zero_134 h_loc_20164 hπ hl hF
        apply exi_115
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (local_pair_of_polynomial p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, h_le_1675, h_loc_18562⟩ := exists_dehomogenization_of_degree_le hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : local_pair_relation p, Prime π → π ∣ polynomial_pair_relation p 1 t Φ → π ∣ local_pair_of_polynomial p Φ → False
    have h_loc_9509 : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (preserves_product_and_polynomial p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (preserves_product_and_polynomial p) t] (local_pair_of_polynomial p Φ) = 0 := by
          by_contra h
          exact ht' (hlo_168 t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [h_loc_18562]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (preserves_product_and_polynomial p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := h_le_1675
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, eva_108⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, rel_prime_of_no_common_prime (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, rel_prime_of_no_common_prime (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      rel_prime_of_no_common_prime fun π hπ h₁ h₂ => ?_⟩
    have h_loc_9608 : ∀ t : ZMod p, polynomial_pair_relation p 1 t Φ =
        pderiv 0 (local_pair_of_polynomial p Φ) + C (algebraMap (ZMod p) (preserves_product_and_polynomial p) t) * pderiv 1 (local_pair_of_polynomial p Φ) := by
      intro t
      simp only [polynomial_pair_relation, map_one, one_mul]
    rw [h_loc_9608] at h₁ h₂
    have hd : algebraMap (ZMod p) (preserves_product_and_polynomial p) t₁ - algebraMap (ZMod p) (preserves_product_and_polynomial p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => eva_108 ((algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective h)
    have h1 : π ∣ pderiv 1 (local_pair_of_polynomial p Φ) := dvd_of_dvd_const_mul hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (local_pair_of_polynomial p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨h_loc_24386, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : preserves_product_and_polynomial p) ≠ 0 := cast_ne_zero_of_pos_lt_prime ha (by omega)
    have h_le_7069 : (b : preserves_product_and_polynomial p) ≠ 0 := cast_ne_zero_of_pos_lt_prime hb (by omega)
    have h_mem_1283 : IsRelPrime (pderiv 0 (local_pair_of_polynomial p Φ)) (local_pair_of_polynomial p Φ) := by
      refine rel_prime_of_no_common_prime fun π hπ h0 hF => ?_
      have e : C (b : preserves_product_and_polynomial p) * (X 1 * pderiv 1 (local_pair_of_polynomial p Φ)) =
          C (δ : preserves_product_and_polynomial p) * local_pair_of_polynomial p Φ - C (a : preserves_product_and_polynomial p) * (X 0 * pderiv 0 (local_pair_of_polynomial p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (local_pair_of_polynomial p Φ) := dvd_of_dvd_const_mul h_le_7069 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (linear_dvd_of_common_prime (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have h_prime : IsRelPrime (pderiv 1 (local_pair_of_polynomial p Φ)) (local_pair_of_polynomial p Φ) := by
      refine rel_prime_of_no_common_prime fun π hπ h1 hF => ?_
      have e : C (a : preserves_product_and_polynomial p) * (X 0 * pderiv 0 (local_pair_of_polynomial p Φ)) =
          C (δ : preserves_product_and_polynomial p) * local_pair_of_polynomial p Φ - C (b : preserves_product_and_polynomial p) * (X 1 * pderiv 1 (local_pair_of_polynomial p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (local_pair_of_polynomial p Φ) := dvd_of_dvd_const_mul haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine h_loc_24386 (linear_dvd_of_common_prime (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have h_loc_7948 : polynomial_pair_relation p 1 0 Φ = pderiv 0 (local_pair_of_polynomial p Φ) := by
      simp only [polynomial_pair_relation, map_one, map_zero, one_mul, zero_mul, add_zero]
    have h_loc_16622 : polynomial_pair_relation p 0 1 Φ = pderiv 1 (local_pair_of_polynomial p Φ) := by
      simp only [polynomial_pair_relation, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [h_loc_7948]; exact h_mem_1283
    · rw [h_loc_7948]; exact is_weighted_homogeneous_pderiv hiso 0
    · rw [h_loc_16622]; exact h_prime
    · rw [h_loc_16622]; exact is_weighted_homogeneous_pderiv hiso 1
    · rw [h_loc_7948, h_loc_16622]
      exact rel_prime_of_no_common_prime hM

end w_arith.Roth_1.NaturalScalarFamilyCondition
