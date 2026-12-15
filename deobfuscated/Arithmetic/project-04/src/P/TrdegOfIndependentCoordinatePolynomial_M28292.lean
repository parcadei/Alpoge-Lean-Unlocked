import P.SubspaceDegree_M87475

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

namespace intermediate_field_condition_holds_10

def exists_quartic_decomposition {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem quartic_measure_add_le {σ : Type} (p q : MvPolynomial σ ℤ) : exists_quartic_decomposition (p + q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q := by
  classical
  unfold exists_quartic_decomposition
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem monomial_height_le {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : exists_quartic_decomposition (monomial d a) ≤ a.natAbs := by
  classical
  unfold exists_quartic_decomposition
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem quartic_cost_sum_le {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    exists_quartic_decomposition (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [exists_quartic_decomposition]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (quartic_measure_add_le _ _).trans (Nat.add_le_add (monomial_height_le _ _) ih)

theorem polynomial_size_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : exists_quartic_decomposition (rename f P) ≤ exists_quartic_decomposition P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact quartic_cost_sum_le _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem dimension_succ_eq_product (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def exists_common_coordinate_indexing (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (dimension_succ_eq_product M g).symm))

theorem coordinate_index_base_eq_zero (M g : ℕ) (b : Fin (M + 1)) : exists_common_coordinate_indexing M g b (b, 0) = 0 := by
  ext; simp [exists_common_coordinate_indexing]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (exists_common_coordinate_indexing M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (exists_common_coordinate_indexing M g b (i, 0)) (m (some i))

def trdeg_of_independent_coordinate_polynomials (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem height_filtration_transform_le (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    exists_quartic_decomposition (trdeg_of_independent_coordinate_polynomials M g b c P) ≤ exists_quartic_decomposition P :=
  quartic_cost_sum_le _ _ _

theorem support_exponent_sum_le_total_degree_3 {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem degree_paired_monomial (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem total_degree_filtration_transform_le (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (trdeg_of_independent_coordinate_polynomials M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := support_exponent_sum_le_total_degree_3 P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, degree_paired_monomial]
  omega

theorem comap_height_polynomial_homogeneous (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (trdeg_of_independent_coordinate_polynomials M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [degree_paired_monomial]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem aeval_common_coordinate_indexing {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (exists_common_coordinate_indexing M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (trdeg_of_independent_coordinate_polynomials M g b c P) = w c * value_1 t w P := by
  classical
  rw [trdeg_of_independent_coordinate_polynomials, map_sum, value_1]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := support_exponent_sum_le_total_degree_3 P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem polynomial_size_sub_le {σ : Type} (p q : MvPolynomial σ ℤ) : exists_quartic_decomposition (p - q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q := by
  rw [sub_eq_add_neg]
  refine (quartic_measure_add_le _ _).trans (le_of_eq ?_)
  simp [exists_quartic_decomposition, support_neg]

theorem monomial_complexity_le_one {σ : Type} (a c : σ) (k l : ℕ) :
    exists_quartic_decomposition (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using monomial_height_le (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((exists_common_coordinate_indexing M g b).symm k).2.val * ((y b)⁻¹ • y) ((exists_common_coordinate_indexing M g b).symm k).1

theorem lift_coordinate_eq {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (exists_common_coordinate_indexing M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem log_height_le_lift_1 {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => exists_common_coordinate_indexing M g b (i, 0) := by
    funext i; simp [lift_coordinate_eq]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => exists_common_coordinate_indexing M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem value_smul_of_weighted_homogeneous {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    value_1 t (c • w) P = c ^ e * value_1 t w P := by
  classical
  simp only [value_1]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (exists_common_coordinate_indexing M g b (i, l)) ^ 1 * X (exists_common_coordinate_indexing M g b (b, 0)) ^ (l : ℕ) -
    X (exists_common_coordinate_indexing M g b (b, 1)) ^ (l : ℕ) * X (exists_common_coordinate_indexing M g b (i, 0)) ^ 1

theorem bounded_relation_of_bounded_pair (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    Bounded_1 (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (polynomial_size_sub_le _ _).trans ?_
    have h1 := monomial_complexity_le_one (exists_common_coordinate_indexing M g b (i, l)) (exists_common_coordinate_indexing M g b (b, 0)) 1 l
    have h2 := monomial_complexity_le_one (exists_common_coordinate_indexing M g b (b, 1)) (exists_common_coordinate_indexing M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold exists_quartic_decomposition at h1 h2 ⊢; omega) h3

theorem combine_iterate_bounds (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, hlo_168⟩, exists_strip_exp_power⟩ := h
  have local_valuation_transfer_of_variable_family : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (hlo_168 x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (hlo_168 (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have spe_100 : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_monic_17 := hmono.monotone_iterate_of_le_map (local_valuation_transfer_of_variable_family (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := h_monic_17 (by norm_num)
    _ ≤ G' (g + d) := exists_strip_exp_power _

theorem aeval_comap_height_polynomial_lift {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : IsForm_1 g e P) :
    aeval (lift M g b θ y) (trdeg_of_independent_coordinate_polynomials M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * value_1 θ y P) := by
  rw [aeval_common_coordinate_indexing M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => lift_coordinate_eq M g b θ y i l), value_smul_of_weighted_homogeneous P hP.1]
  simp

theorem finite_of_finite_cover {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem period_series_relation {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, IsForm_1 g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, value_1 (θ : F) y (B j) ≠ 0) :
    count_1 (fun j : Fin (r * (M + 1)) =>
        trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        boundary_1 (θ : F) B e y := by
  classical
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hj
  unfold count_1 boundary_1
  refine finite_of_finite_cover _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (value_1 (θ : F) y (B eventually_eq_of_equal_invariants))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v wed_100
    obtain ⟨b', hb'⟩ := wed_100 eventually_eq_of_equal_invariants
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (value_1 (θ : F) y (B eventually_eq_of_equal_invariants)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e eventually_eq_of_equal_invariants ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v wed_100 j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := wed_100 (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [aeval_comap_height_polynomial_lift M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have h_le_5931 : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (exists_common_coordinate_indexing M g b).surjective k
      rw [lift_coordinate_eq]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' h_le_5931 _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * value_1 (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have int_109 : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr int_109)).mp h1
    have hV : ν (value_1 (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * value_1 (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def exists_map_of_aeval_eq_zero_iff (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : Space_1 (M + 1) →L[ℂ] Space_1 (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((exists_common_coordinate_indexing M g b).symm k).2.val) • ContinuousLinearMap.proj ((exists_common_coordinate_indexing M g b).symm k).1

theorem initial_term_apply (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space_1 (M + 1)) (k) :
    exists_map_of_aeval_eq_zero_iff M g b t w k = t ^ ((exists_common_coordinate_indexing M g b).symm k).2.val * w ((exists_common_coordinate_indexing M g b).symm k).1 := by
  simp [exists_map_of_aeval_eq_zero_iff]

def factorial_mem_prime_of_log_norm_bound (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem normalization_factor_pos (g : ℕ) (t : ℂ) : 0 < factorial_mem_prime_of_log_norm_bound g t := by
  unfold factorial_mem_prime_of_log_norm_bound
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem domain_norm_factorization (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space_1 (M + 1)) :
    exists_bounded_radical_certificate (exists_map_of_aeval_eq_zero_iff M g b t w) = factorial_mem_prime_of_log_norm_bound g t * exists_bounded_radical_certificate w := by
  unfold exists_bounded_radical_certificate factorial_mem_prime_of_log_norm_bound
  rw [← (exists_common_coordinate_indexing M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [initial_term_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem initial_term_dot_product (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space_1 (M + 1)) :
    star (exists_map_of_aeval_eq_zero_iff M g b t u) ⬝ᵥ exists_map_of_aeval_eq_zero_iff M g b t V = (factorial_mem_prime_of_log_norm_bound g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold factorial_mem_prime_of_log_norm_bound dotProduct
  rw [← (exists_common_coordinate_indexing M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [initial_term_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem initial_term_pairing (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space_1 (M + 1)) :
    measurable_fiber_integral_sum (exists_map_of_aeval_eq_zero_iff M g b t u) (exists_map_of_aeval_eq_zero_iff M g b t V) = measurable_fiber_integral_sum u V := by
  unfold measurable_fiber_integral_sum
  rw [domain_norm_factorization, domain_norm_factorization, initial_term_dot_product, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (normalization_factor_pos g t)]
  have h := (normalization_factor_pos g t).ne'
  rw [show factorial_mem_prime_of_log_norm_bound g t * exists_bounded_radical_certificate u * (factorial_mem_prime_of_log_norm_bound g t * exists_bounded_radical_certificate V) - (factorial_mem_prime_of_log_norm_bound g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      factorial_mem_prime_of_log_norm_bound g t ^ 2 * (exists_bounded_radical_certificate u * exists_bounded_radical_certificate V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (factorial_mem_prime_of_log_norm_bound g t * exists_bounded_radical_certificate u) ^ 2 = factorial_mem_prime_of_log_norm_bound g t ^ 2 * exists_bounded_radical_certificate u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem deriv_initial_term_at_zero (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → Space_1 (dim M g + 1))
    (f₀ : ℂ → Space_1 (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = exists_map_of_aeval_eq_zero_iff M g b t (f₀ z)) :
    deriv f 0 = exists_map_of_aeval_eq_zero_iff M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => exists_map_of_aeval_eq_zero_iff M g b t (f₀ z)) (exists_map_of_aeval_eq_zero_iff M g b t (deriv f₀ 0)) 0 :=
    (exists_map_of_aeval_eq_zero_iff M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem integral_of_univariate_relation {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have trace_bound_of_entry_bounds : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr trace_bound_of_entry_bounds
  exact hH (hind (by rw [map_zero]; exact h))

theorem embedding_mem_minpoly_roots {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, is_unit_of_matrix_base_change⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← is_unit_of_matrix_base_change, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem polynomial_product_identity {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, IsForm_1 g (a i) (E i)) (hB : ∀ j, IsForm_1 g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional_1 g ![θ]) (h_loc_11949 : has_negligible_height (con_100 (σ θ) E B) g)
    (y : Fin (M + 1) → F) (h_loc_18099 : ∀ i, value_1 θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : EquivariantResidueModel (dim M g)) (commuting_matrix_polynomial_relation : Specialises_1 X.x (lift M g b θ y))
    (hrel : ∀ ρ, Bounded_1 g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    residue_model_polynomial_bound X (fun j : Fin (r * (M + 1)) => trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have noe_100 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → Bounded_1 h ρ →
      Bounded_1 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (exists_common_coordinate_indexing M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    lift_coordinate_eq M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (exists_common_coordinate_indexing M g b (b, 1)) with ht'
  have hx0 : X.x (exists_common_coordinate_indexing M g b (b, 0)) = 1 := by rw [coordinate_index_base_eq_zero]; exact X.one
  have hx : ∀ i l, X.x (exists_common_coordinate_indexing M g b (i, l)) = t' ^ (l : ℕ) * X.x (exists_common_coordinate_indexing M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (noe_100 hg' (bounded_relation_of_bounded_pair M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_arg_3642⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => exists_common_coordinate_indexing M g b (b, 1)) H)
      (noe_100 (by omega) ⟨(totalDegree_rename_le _ _).trans h_loc_24104.1, (polynomial_size_rename_le _ _).trans h_loc_24104.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => exists_common_coordinate_indexing M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_arg_3642)
    rw [aeval_rename] at h
    exact integral_of_univariate_relation t' H h_ne_zero_173 h
  have scaled_root_bound : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine embedding_mem_minpoly_roots t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (exists_common_coordinate_indexing M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (exists_common_coordinate_indexing M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := commuting_matrix_polynomial_relation _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, scaled_root_bound⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = exists_map_of_aeval_eq_zero_iff M g b (σ θ) (fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) ∧
        (fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) ∈ con_100 (σ θ) E B := by
    intro z hz
    obtain ⟨h_loc_8439, h_loc_16788, ⟨j', hj'⟩⟩ := hS z hz
    have h_loc_18213 : ∀ i l, f z (exists_common_coordinate_indexing M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (exists_common_coordinate_indexing M g b (i, 0)) := by
      intro i l
      have h := h_loc_16788 (MvPolynomial.X (exists_common_coordinate_indexing M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (exists_common_coordinate_indexing M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have h_loc_6245 : f z = exists_map_of_aeval_eq_zero_iff M g b (σ θ) (fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (exists_common_coordinate_indexing M g b).surjective k
      rw [initial_term_apply, Equiv.symm_apply_apply, h_loc_18213]
    have com_102 : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (trdeg_of_independent_coordinate_polynomials M g b c P) =
          f z (exists_common_coordinate_indexing M g b (c, 0)) * value_1 (σ θ) (fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) P :=
      fun c P hP => aeval_common_coordinate_indexing M g b c P hP (f z) (σ θ) _ h_loc_18213
    have eva_108 : (fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) ≠ 0 := by
      intro h0; apply h_loc_8439; rw [h_loc_6245, h0, map_zero]
    refine ⟨h_loc_6245, eva_108, ?_, ?_⟩
    · intro i
      have exists_weighted_homogeneous_monic_relation : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : value_1 t' (fun i => X.x (exists_common_coordinate_indexing M g b (i, 0))) (E i) = 0 := by
        have h := hrel (trdeg_of_independent_coordinate_polynomials M g b b (E i))
          (noe_100 (h := g + 1) (by omega)
            ⟨(total_degree_filtration_transform_le M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (height_filtration_transform_le M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [aeval_comap_height_polynomial_lift M g b b θ y (E i) (hE i), h_loc_18099 i]; simp)
        rw [aeval_common_coordinate_indexing M g b b (E i) exists_weighted_homogeneous_monic_relation X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp eva_108
      have h := h_loc_16788 (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (trdeg_of_independent_coordinate_polynomials M g b c (E i))) (a i + 1) ((comap_height_polynomial_homogeneous M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, aeval_common_coordinate_indexing M g b c (E i) exists_weighted_homogeneous_monic_relation X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, com_102 c _ exists_weighted_homogeneous_monic_relation] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [com_102 _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := exists_ad_nilpotent_eigenvector_of_row_pairings 0 (Metric.mem_ball_self one_pos)
  have eq_zero_of_rat_mul_integral : DifferentiableOn ℂ (fun z => fun i => f z (exists_common_coordinate_indexing M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have h_loc_10757 := h_loc_11949 _ eq_zero_of_rat_mul_integral fun z hz => (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).2
  rw [deriv_initial_term_at_zero M g b (σ θ) f _ eq_zero_of_rat_mul_integral fun z hz => (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).1, h0.1, initial_term_pairing]
  exact h_loc_10757.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem auxiliary_index_card_le (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end intermediate_field_condition_holds_10
theorem intermediate_field_condition_holds_10 : intermediate_field_condition_84 := by
  intro _ G G' h_le_8207 h_loc_14065 g M r s E a B e hMr hE hB F _ _ σ θ hθ h_loc_11949 y hy
  obtain ⟨hy0, h_loc_18099, h_mem_824⟩ := hy
  obtain ⟨b, analytic_polynomial_condition_of_special_linear⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := analytic_polynomial_condition_of_special_linear
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_loc_5004 : Data_1 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨intermediate_field_condition_holds_10.auxiliary_index_card_le g M r hMr, fun j => ⟨intermediate_field_condition_holds_10.comap_height_polynomial_homogeneous _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (intermediate_field_condition_holds_10.total_degree_filtration_transform_le _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (intermediate_field_condition_holds_10.height_filtration_transform_le _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_ne_zero_1007 : intermediate_field_condition_holds_10.lift M g b (θ : F) y 0 = 1 := by
    rw [← intermediate_field_condition_holds_10.coordinate_index_base_eq_zero M g b, intermediate_field_condition_holds_10.lift_coordinate_eq]; simp [hb]
  have h_exists_33 : ∃ j, aeval (intermediate_field_condition_holds_10.lift M g b (θ : F) y)
      (intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := h_mem_824
    refine ⟨finProdFinEquiv (eventually_eq_of_equal_invariants, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [intermediate_field_condition_holds_10.aeval_comap_height_polynomial_lift M g b b (θ : F) y (B eventually_eq_of_equal_invariants) (hB eventually_eq_of_equal_invariants)]
    simp [hb, hj0]
  have key := h_loc_14065 ((g + 2) ^ (g + 3)) (intermediate_field_condition_holds_10.dim M g) (r * (M + 1)) _ _ h_loc_5004 F
    (intermediate_field_condition_holds_10.lift M g b (θ : F) y) h_ne_zero_1007 h_exists_33 fun X _ commuting_matrix_polynomial_relation hrel =>
      intermediate_field_condition_holds_10.polynomial_product_identity g _ hg2 E a B e hE hB σ (θ : F) hθ h_loc_11949 y h_loc_18099 b hb X commuting_matrix_polynomial_relation hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := intermediate_field_condition_holds_10.combine_iterate_bounds G G' h_le_8207 g (finrank ℚ F) hd
  have hc := intermediate_field_condition_holds_10.period_series_relation g θ B e hB y b hb h_mem_824
  have h_le_1186 : 0 ≤ count_1 (fun j : Fin (r * (M + 1)) => intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (intermediate_field_condition_holds_10.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (intermediate_field_condition_holds_10.lift M g b (θ : F) y) :=
        intermediate_field_condition_holds_10.log_height_le_lift_1 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end w_arith.Brody_1
