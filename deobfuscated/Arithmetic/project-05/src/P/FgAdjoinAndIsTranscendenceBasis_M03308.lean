module
public import P.AevalSmulOfIsHomogeneous_M75299

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_condition_2
open MvPolynomial NumberField Module Height

variable {F τ : Type} [Field F] [NumberField F] {s : ℝ} {C C' : ℕ} {p q : MvPolynomial τ F}

theorem coeff_height_nonneg (p : MvPolynomial τ F) : 0 ≤ coeffHeight_1 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

private theorem coeff_height_eq_sum_of_support_subset (p : MvPolynomial τ F) {S : Finset (τ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffHeight_1 p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem sum_log_height_coeff_le (p : MvPolynomial τ F) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ coeffHeight_1 p := by
  classical
  rw [coeff_height_eq_sum_of_support_subset p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem log_height_nat_cast_le_finrank_mul_log (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) fun _ => (1 : F)
  simpa [totalWeight_eq_finrank] using h

private theorem log_nat_le (n : ℕ) : Real.log n ≤ n :=
  Real.log_le_self (Nat.cast_nonneg n)

private theorem coeff_height_monomial_le (a : τ →₀ ℕ) (c : F) : coeffHeight_1 (monomial a c) ≤ logHeight₁ c :=
  (coeff_height_eq_sum_of_support_subset _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem coeff_height_sum_le {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ F) :
    coeffHeight_1 (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) + ∑ j ∈ t, coeffHeight_1 (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ F : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc coeffHeight_1 (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [coeffHeight_1, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ F : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ F * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => sum_log_height_coeff_le _ _)

omit [NumberField F] in
private theorem card_support_le_of_homogeneous [Fintype τ] {D : ℕ} (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card τ := by
  classical
  have hsub : p.support.image (fun α : τ →₀ ℕ => (α : τ → ℕ)) ⊆
      Fintype.piFinset fun _ => Finset.range (D + 1) := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans hD)
  calc p.support.card = (p.support.image fun α : τ →₀ ℕ => (α : τ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (D + 1) ^ Fintype.card τ := by simp [Fintype.card_piFinset]

theorem number_field_polynomial_height_condition_4.mono (h : number_field_polynomial_height_condition_4 C s p) (hC : C ≤ C') (hs : 0 ≤ s) : number_field_polynomial_height_condition_4 C' s p :=
  ⟨h.1.trans hC, h.2.1.trans hC, h.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hs)⟩

theorem polynomial_height_add_bound [Fintype τ] {D H : ℕ} (hD : p.totalDegree ≤ D) (hH : coeffHeight_1 p ≤ H * s) (hs : 0 ≤ s) :
    number_field_polynomial_height_condition_4 (D + H + (D + 1) ^ Fintype.card τ) s p := by
  have hc := card_support_le_of_homogeneous hD
  refine ⟨by omega, by omega, hH.trans (mul_le_mul_of_nonneg_right ?_ hs)⟩
  exact_mod_cast (by omega : H ≤ D + H + (D + 1) ^ Fintype.card τ)

private theorem polynomial_bound_of_degree_support [DecidableEq τ] (hs : (finrank ℚ F : ℝ) ≤ s) (hp : number_field_polynomial_height_condition_4 C s p) (hq : number_field_polynomial_height_condition_4 C' s q)
    {r : MvPolynomial τ F} (exists_weighted_homogeneous_monic_relation : r.totalDegree ≤ max p.totalDegree q.totalDegree)
    (hsupp : r.support ⊆ p.support ∪ q.support)
    (h : ∀ α, logHeight₁ (r.coeff α) ≤
      finrank ℚ F * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :
    number_field_polynomial_height_condition_4 (2 * (C + C')) s r := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := hq
  have hcard : r.support.card ≤ C + C' :=
    (Finset.card_le_card hsupp).trans ((Finset.card_union_le _ _).trans (add_le_add hp2 rat_norm_inv_two_le_one))
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hl : (finrank ℚ F : ℝ) * Real.log 2 ≤ s :=
    (mul_le_of_le_one_right hw0 (Real.log_two_lt_d9.le.trans (by norm_num))).trans hs
  have hc : (r.support.card : ℝ) ≤ C + C' := by exact_mod_cast hcard
  refine ⟨exists_weighted_homogeneous_monic_relation.trans (max_le (by omega) (by omega)), by omega, ?_⟩
  have hsum : coeffHeight_1 r ≤ r.support.card * (finrank ℚ F * Real.log 2) + coeffHeight_1 p + coeffHeight_1 q := by
    calc coeffHeight_1 r
          ≤ ∑ α ∈ r.support, ((finrank ℚ F : ℝ) * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :=
          Finset.sum_le_sum fun α _ => h α
      _ = r.support.card * (finrank ℚ F * Real.log 2) + ∑ α ∈ r.support, logHeight₁ (p.coeff α) +
            ∑ α ∈ r.support, logHeight₁ (q.coeff α) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (add_le_add le_rfl (sum_log_height_coeff_le _ _)) (sum_log_height_coeff_le _ _)
  have hm : (r.support.card : ℝ) * (finrank ℚ F * Real.log 2) ≤ (C + C') * s :=
    mul_le_mul hc hl (mul_nonneg hw0 (Real.log_nonneg (by norm_num))) (by positivity)
  push_cast
  linarith

theorem number_field_polynomial_height_condition_4.add (hs : (finrank ℚ F : ℝ) ≤ s) (hp : number_field_polynomial_height_condition_4 C s p) (hq : number_field_polynomial_height_condition_4 C' s q) :
    number_field_polynomial_height_condition_4 (2 * (C + C')) s (p + q) := by
  classical
  refine polynomial_bound_of_degree_support hs hp hq (totalDegree_add p q) support_add fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_add_le (p.coeff α) (q.coeff α)

theorem number_field_polynomial_height_condition_4.fg_adjoin_and_is_transcendence_basis (hs : (finrank ℚ F : ℝ) ≤ s) (hp : number_field_polynomial_height_condition_4 C s p) (hq : number_field_polynomial_height_condition_4 C' s q) :
    number_field_polynomial_height_condition_4 (2 * (C + C')) s (p - q) := by
  classical
  refine polynomial_bound_of_degree_support hs hp hq (totalDegree_sub p q) (support_sub _ p q) fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_sub_le (p.coeff α) (q.coeff α)

omit [NumberField F] in
private theorem mul_eq_sum_support_product (p q : MvPolynomial τ F) :
    p * q = ∑ x ∈ p.support ×ˢ q.support, monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2) := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp only [monomial_mul_monomial]

theorem number_field_polynomial_height_condition_4.mul (hs : (finrank ℚ F : ℝ) ≤ s) (hp : number_field_polynomial_height_condition_4 C s p) (hq : number_field_polynomial_height_condition_4 C' s q) :
    number_field_polynomial_height_condition_4 ((C + C' + 1) ^ 4) s (p * q) := by
  classical
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := hq
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set t := p.support ×ˢ q.support with h_arg_6956
  have ht : t.card ≤ C * C' := by rw [Finset.card_product]; exact Nat.mul_le_mul hp2 rat_norm_inv_two_le_one
  have bounded_field_representation_one : ∀ x : (τ →₀ ℕ) × (τ →₀ ℕ),
      (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ 1 := fun x =>
    (Finset.card_le_card support_monomial_subset).trans (by simp)
  have hcs : ∑ x ∈ t, (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ t.card :=
    (Finset.sum_le_sum fun x _ => bounded_field_representation_one x).trans (by simp)
  have hcard : (p * q).support.card ≤ C * C' := by
    rw [mul_eq_sum_support_product]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans ht)
  have hN : (t.card : ℝ) ≤ C * C' := by exact_mod_cast ht
  have h_mem_829 : ∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ) ≤ t.card := by
    exact_mod_cast hcs
  have h_loc_7251 : ∑ x ∈ t, coeffHeight_1 (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)) ≤
      q.support.card * coeffHeight_1 p + p.support.card * coeffHeight_1 q := by
    calc ∑ x ∈ t, coeffHeight_1 (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2))
          ≤ ∑ x ∈ t, (logHeight₁ (p.coeff x.1) + logHeight₁ (q.coeff x.2)) :=
          Finset.sum_le_sum fun x _ => (coeff_height_monomial_le _ _).trans (logHeight₁_mul_le _ _)
      _ = q.support.card * coeffHeight_1 p + p.support.card * coeffHeight_1 q := by
          rw [h_arg_6956, Finset.sum_product, coeffHeight_1, coeffHeight_1, Finset.mul_sum, Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp [Finset.mul_sum]
  have exh_100 : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * (C * C') :=
    mul_le_mul hs ((log_nat_le _).trans hN) (Real.log_natCast_nonneg _) hs0
  have hH : coeffHeight_1 (p * q) ≤ ((C * C') ^ 2 + 2 * (C * C') : ℕ) * s := by
    have h1 := coeff_height_sum_le t fun x => monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)
    rw [← mul_eq_sum_support_product] at h1
    have h2 : (∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ)) *
        (finrank ℚ F * Real.log t.card) ≤ (C * C') * (s * (C * C')) :=
      mul_le_mul (h_mem_829.trans hN) exh_100 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
    have hp' : (q.support.card : ℝ) * coeffHeight_1 p ≤ C' * (C * s) :=
      mul_le_mul (by exact_mod_cast rat_norm_inv_two_le_one) hp3 (coeff_height_nonneg p) (by positivity)
    have hq' : (p.support.card : ℝ) * coeffHeight_1 q ≤ C * (C' * s) :=
      mul_le_mul (by exact_mod_cast hp2) hq3 (coeff_height_nonneg q) (by positivity)
    push_cast
    nlinarith
  have log_height_nat_cast_le_finrank_mul : (C * C') ^ 2 + 2 * (C * C') ≤ (C + C' + 1) ^ 4 := by
    have h1 : C * C' + 1 ≤ (C + C' + 1) ^ 2 := by nlinarith
    calc (C * C') ^ 2 + 2 * (C * C') ≤ (C * C' + 1) ^ 2 := by nlinarith
      _ ≤ ((C + C' + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (C + C' + 1) ^ 4 := by ring
  have homogeneous_component_eq_self_1 : C + C' + 1 ≤ (C + C' + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  refine ⟨(totalDegree_mul p q).trans (by omega), hcard.trans (by nlinarith), hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast log_height_nat_cast_le_finrank_mul) hs0

theorem number_field_polynomial_height_condition_4.pol_100 {ι : Type} (hs : (finrank ℚ F : ℝ) ≤ s) (t : Finset ι) {f : ι → MvPolynomial τ F}
    (h : ∀ j ∈ t, number_field_polynomial_height_condition_4 C s (f j)) : number_field_polynomial_height_condition_4 (2 * (t.card + 1) ^ 2 * C) s (∑ j ∈ t, f j) := by
  classical
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  have exists_weighted_homogeneous_monic_relation : (∑ j ∈ t, f j).totalDegree ≤ C :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => (h j hj).1)
  have hcs : ∑ j ∈ t, (f j).support.card ≤ t.card * C :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.1).trans (by simp)
  have hcard : (∑ j ∈ t, f j).support.card ≤ t.card * C :=
    (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans hcs)
  have h_mem_829 : ∑ j ∈ t, ((f j).support.card : ℝ) ≤ t.card * C := by exact_mod_cast hcs
  have hH : ∑ j ∈ t, coeffHeight_1 (f j) ≤ t.card * (C * s) :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.2).trans (by simp)
  have exh_100 : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * t.card :=
    mul_le_mul hs (log_nat_le _) (Real.log_natCast_nonneg _) hs0
  have h2 : (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) ≤ (t.card * C) * (s * t.card) :=
    mul_le_mul h_mem_829 exh_100 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
  have hsq : t.card ≤ 2 * (t.card + 1) ^ 2 := by nlinarith
  refine ⟨exists_weighted_homogeneous_monic_relation.trans (Nat.le_mul_of_pos_left _ (by positivity)), hcard.trans ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ hsq
  · have h1 := coeff_height_sum_le t f
    have hn : ((t.card : ℝ) ^ 2 + t.card) * C ≤ (2 * ((t.card : ℝ) + 1) ^ 2) * C :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    push_cast
    nlinarith

theorem number_field_polynomial_height_condition_4.filtered_taylor_mul_var_pow (h : number_field_polynomial_height_condition_4 C s p) (b : τ) (N : ℕ) (hs : 0 ≤ s) : number_field_polynomial_height_condition_4 (C + N) s (X b ^ N * p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  set e : τ →₀ ℕ := Finsupp.single b N
  have hX : (X b ^ N : MvPolynomial τ F) = monomial e 1 := X_pow_eq_monomial
  have hcoeff : ∀ α, (X b ^ N * p).coeff (α + e) = p.coeff α := fun α => by
    rw [hX, coeff_monomial_mul']
    simp
  have hsupp : (X b ^ N * p).support ⊆ p.support.image (· + e) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hX, coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · refine Finset.mem_image.mpr ⟨m - e, MvPolynomial.mem_support_iff.mpr (by simpa using hm), tsub_add_cancel_of_le hle⟩
    · exact absurd rfl hm
  have hinj : Set.InjOn (· + e) (p.support : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have hH : coeffHeight_1 (X b ^ N * p) = coeffHeight_1 p := by
    rw [coeff_height_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun x hx y hy h => hinj hx hy h]
    simp only [hcoeff, coeffHeight_1]
  refine ⟨(totalDegree_mul _ _).trans ?_, (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by omega)),
    hH ▸ h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right C N) hs)⟩
  have := totalDegree_X_pow (R := F) b N
  omega

theorem number_field_polynomial_height_condition_4.bounded_of_pderiv_relations (hs : (finrank ℚ F : ℝ) ≤ s) (h : number_field_polynomial_height_condition_4 C s p) (i : τ) :
    number_field_polynomial_height_condition_4 ((C + 1) ^ 2) s (pderiv i p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set e : τ →₀ ℕ := Finsupp.single i 1 with he
  set S := (MvPolynomial.pderiv i p).support with hS
  have hmem : ∀ m ∈ S, m + e ∈ p.support := fun m hm => by
    rw [hS, MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hinj : Set.InjOn (· + e) (S : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have himage : S.image (· + e) ⊆ p.support := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact hmem m hm
  have hcard : S.card ≤ C :=
    ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card himage)).trans h2
  have h_le_2818 : ∀ m ∈ S, m.degree + 1 ≤ C := fun m hm => by
    have hle : (m + e).degree ≤ C := (le_totalDegree (hmem m hm)).trans h1
    rwa [map_add, he, Finsupp.degree_single] at hle
  have h_loc_5629 : ∀ m ∈ S, logHeight₁ ((MvPolynomial.pderiv i p).coeff m) ≤
      logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C := fun m hm => by
    rw [coeff_pderiv]
    refine (logHeight₁_mul_le _ _).trans (add_le_add le_rfl ?_)
    have hmi : m i + 1 ≤ C := (Nat.add_le_add_right (Finsupp.le_degree i m) 1).trans (h_le_2818 m hm)
    have log_height_nat_cast_le_finrank_mul : logHeight₁ ((m i : F) + 1) ≤ finrank ℚ F * Real.log ((m i + 1 : ℕ) : ℝ) := by
      simpa using log_height_nat_cast_le_finrank_mul_log (F := F) (m i + 1)
    refine log_height_nat_cast_le_finrank_mul.trans (mul_le_mul_of_nonneg_left ((log_nat_le _).trans ?_) hw0)
    exact_mod_cast hmi
  have hshift : ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) ≤ coeffHeight_1 p := by
    rw [← Finset.sum_image (f := fun β => logHeight₁ (p.coeff β)) fun x hx y hy h => hinj hx hy h]
    exact sum_log_height_coeff_le _ _
  have hH : coeffHeight_1 (MvPolynomial.pderiv i p) ≤ C * s + S.card * (finrank ℚ F * C) := by
    calc coeffHeight_1 (MvPolynomial.pderiv i p)
          ≤ ∑ m ∈ S, (logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C) := Finset.sum_le_sum h_loc_5629
      _ = ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) + S.card * (finrank ℚ F * C) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (hshift.trans h3) le_rfl
  have hm : (S.card : ℝ) * (finrank ℚ F * C) ≤ C * (s * C) :=
    mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, hcard.trans (by nlinarith), hH.trans ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    have := h_le_2818 m hm
    change m.degree ≤ (C + 1) ^ 2
    nlinarith
  · push_cast
    nlinarith

omit [NumberField F] in
private theorem diagonal_eq_sum_monomials {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) :
    exists_rational_shift_diagonal p = ∑ α ∈ p.support, monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →ₐ[F] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  conv_lhs => rw [exists_rational_shift_diagonal, hh, p.as_sum]
  rw [map_sum]
  simp only [rename_monomial]

theorem number_field_polynomial_height_condition_4.exists_rational_shift_diagonal {r : ℕ} (hs : (finrank ℚ F : ℝ) ≤ s) {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F}
    (h : number_field_polynomial_height_condition_4 C s p) : number_field_polynomial_height_condition_4 ((C + 1) ^ 2) s (exists_rational_shift_diagonal p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set f : (Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) → MvPolynomial (Fin (r + 1)) F :=
    fun α => monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) with hf
  have hcs : ∑ α ∈ p.support, (f α).support.card ≤ p.support.card :=
    (Finset.sum_le_sum (g := fun _ => 1) fun α _ =>
      (Finset.card_le_card support_monomial_subset).trans (by simp)).trans (by simp)
  have hcard : (number_field_extension_condition_2.exists_rational_shift_diagonal p).support.card ≤ C := by
    rw [diagonal_eq_sum_monomials]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans h2)
  have hsum := coeff_height_sum_le p.support f
  rw [hf, ← diagonal_eq_sum_monomials, ← hf] at hsum
  have h_monic_17 : ∑ α ∈ p.support, coeffHeight_1 (f α) ≤ coeffHeight_1 p :=
    Finset.sum_le_sum fun α _ => coeff_height_monomial_le _ _
  have h_mem_829 : ∑ α ∈ p.support, ((f α).support.card : ℝ) ≤ C := by exact_mod_cast hcs.trans h2
  have exh_100 : (finrank ℚ F : ℝ) * Real.log p.support.card ≤ s * C :=
    mul_le_mul hs ((log_nat_le _).trans (by exact_mod_cast h2)) (Real.log_natCast_nonneg _) hs0
  have hm : (∑ α ∈ p.support, ((f α).support.card : ℝ)) * (finrank ℚ F * Real.log p.support.card) ≤
      C * (s * C) :=
    mul_le_mul h_mem_829 exh_100 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨(total_degree_diagonal_le p).trans (h1.trans (by nlinarith)), hcard.trans (by nlinarith), ?_⟩
  push_cast
  nlinarith

theorem number_field_polynomial_height_condition_4.height_condition_bihomogeneous_component {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F} (h : number_field_polynomial_height_condition_4 C s p)
    (d e : ℕ) : number_field_polynomial_height_condition_4 C s (height_condition_bihomogeneous_component d e p) := by
  have hsub := support_bihomogeneous_component_subset d e p
  refine ⟨(totalDegree_le_of_support_subset hsub).trans h.1, (Finset.card_le_card hsub).trans h.2.1, le_trans ?_ h.2.2⟩
  calc coeffHeight_1 (number_field_extension_condition_2.height_condition_bihomogeneous_component d e p)
        = ∑ α ∈ (number_field_extension_condition_2.height_condition_bihomogeneous_component d e p).support, logHeight₁ (p.coeff α) :=
        Finset.sum_congr rfl fun α hα => by rw [coeff_eq_of_mem_support hα]
    _ ≤ coeffHeight_1 p := sum_log_height_coeff_le _ _

end Corollaries_1.LogCotangent_1.number_field_extension_condition_2
